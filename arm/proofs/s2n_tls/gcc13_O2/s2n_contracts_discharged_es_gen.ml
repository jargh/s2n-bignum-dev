(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Discharge of the contract of s2n_client_hello_recv that the statement of  *)
(* s2n_establish_session_gen_spec.ml assumes (package B4 of the ClientHello  *)
(* chain).                                                                   *)
(*                                                                           *)
(* The statement of s2n_establish_session, for a connection that has no      *)
(* ClientHello yet (bit 0 of fl56 clear), assumes about the call of          *)
(* s2n_client_hello_recv, with the predicates W (on the stack pointer of the *)
(* callee), P (on the state at the call), Q (on the result r and the state   *)
(* after the call), QC (on r, the number cc, the contents of the connection  *)
(* after the call, and the number m1, the contents of AWS-LC's region        *)
(* (ka,kl) after the call) and QK (on r and the state: what the three calls  *)
(* after it keep):                                                           *)
(*  1. the contract S2N_CHV2_ES_CHR_CONTRACT for W, P and Q;                 *)
(*  2. s2n_es_kept for P and for Q r: the changes that s2n_establish_session *)
(*  makes around the call (the registers and the 32 bytes of its frame) keep *)
(*  P and Q r;                                                               *)
(*  3. W holds at the stack pointer of the call, the stack pointer of the    *)
(*  function minus 32;                                                       *)
(*  4. QK r is kept by the three calls after the call (S2N_CHV2_ES_KEPT);    *)
(*  5. Q r s and ~bit 31 r give QC r (the contents of the connection) (the   *)
(*  contents of (ka,kl)), QK r s and the atoms S2N_CHV2_ES_ATOMS (the fields *)
(*  of the connection that the callees of s2n_establish_session read, with   *)
(*  the values that the call writes).                                        *)
(*                                                                           *)
(* This file defines W, P, Q, QC and QK from the statement of                *)
(* s2n_client_hello_recv_gen_spec.ml and proves S2N_CHV2_ES_CHR_DISCHARGE:   *)
(* for all values of the variables of that statement that satisfy the        *)
(* hypotheses of the lemma, the five premises hold. The hypotheses are       *)
(* numbers and separation facts about the window of s2n_establish_session,   *)
(* the K/T block of the statement of the callee at its frame, the callback   *)
(* of the early data and the tables of the handshakes in the data segment;   *)
(* the only hypothesis of the theorem is the statement of                    *)
(* s2n_client_hello_recv (assumed here, proved by its own package).          *)
(*                                                                           *)
(* The definitions are generated when the file is loaded, by functions of    *)
(* this file, from the statement of the callee: the statement has about 170  *)
(* variables and 80 antecedent conjuncts, and the generated definitions      *)
(* follow it whatever it says. The antecedent is flattened into leaves. AP   *)
(* has the leaves that do not mention the stack pointer (the data, the       *)
(* tables, the contracts of the library, the allocator) and W csp those that *)
(* do, at csp - 96 (the statement names the lowest address of the 96 bytes   *)
(* of the frame of the function stackpointer). P s is AP and the memory      *)
(* facts of the precondition after the registers. QS s is the postcondition  *)
(* for the result 0 (the registers are dropped, the error disjuncts are      *)
(* false); QKS s has its facts that do not read the connection (the heap,    *)
(* the blocks, AWS-LC's region), QCS cc km those that do, with the reads of  *)
(* the connection as fields of the number cc, and the read of AWS-LC's       *)
(* region (ka,kl) as the number km. Q r s is AP, J (the configuration block  *)
(* and the data segment are kept), the facts that every outcome has and      *)
(* (bit 31 r or QS s); QC r cc km is bit 31 r or QCS cc km; QK r s is the    *)
(* allocator model with the heap and the live blocks after the call, and bit *)
(* 31 r or QKS s.                                                            *)
(*                                                                           *)
(* A read outside the connection whose address is a field of the connection  *)
(* (the algorithm field, at offset 20, of the signature scheme x that the    *)
(* connection stores) is a variable alg, closed existentially in QS, QKS and *)
(* QCS, with the tie  ?i. i < a_count /\ x = a_sch i /\ alg = a_alg i  (x is *)
(* the field of the connection in QS and the field of cn in QCS; QKS drops   *)
(* the tie): the scheme stored is one of the schemes of the preferences and  *)
(* alg is the algorithm field of that scheme, so that the type of the        *)
(* certificate chosen is that of the scheme.                                 *)
(*                                                                           *)
(* The proof has six parts, one for each conjunct of the conclusion. C1:     *)
(* the contract, from the theorem of the callee at the stack pointer csp -   *)
(* 96 (the frame is inside that of the contract, J and the algorithm         *)
(* fields of the schemes of the preferences are carried through the call,    *)
(* the postcondition gives Q; the tie of the algorithm field of the stored   *)
(* scheme comes from the version 34 of the K/T block, the choice of the      *)
(* scheme among those of the preferences, and the fields that the call       *)
(* keeps). C2 and C3: P and Q r are kept by the changes of                   *)
(* s2n_establish_session around the call; the facts about the state s are    *)
(* transported to the state s' by the keep equations of the frame, and the   *)
(* apartness of each region read from the 32 bytes of the frame comes from   *)
(* the window of the function, the facts of the antecedent and the regions   *)
(* of the allocator. C4: W holds at the stack pointer of the call (pieces    *)
(* of the window). C5: QK r is kept by the three calls after the call. C6:   *)
(* Q r s and ~bit 31 r give QC, QK and the atoms (a tree prover on the       *)
(* unfolded success formula, with the contents of the connection chained     *)
(* through the pieces of the postcondition of the callee).                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* a term on one line, cut after n characters (for error messages) *)
let s2n_esgd_short t n = let s = string_of_term t in
  let s = String.concat " " (String.split_on_char '\n' s) in
  let b = Buffer.create 100 in
  let prev = ref ' ' in
  String.iter (fun c -> if c = ' ' && !prev = ' ' then () else (Buffer.add_char
    b c; prev := c)) s;
  let s = Buffer.contents b in
  if String.length s > n then String.sub s 0 n else s;;

(* ------------------------------------------------------------------------- *)
(* The pieces of the statement of s2n_client_hello_recv.                     *)
(*                                                                           *)
(* The statement of the callee is taken apart when the file is loaded: its   *)
(* variables, its antecedent (flattened into leaves: the conjuncts that      *)
(* mention the stack pointer, with their lists expanded, and the others),    *)
(* its precondition after the register facts and its postcondition. The      *)
(* definitions and the statement of the lemma are built from these pieces,   *)
(* so that they follow the statement of the callee.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_stmt =
  S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (s2n_esgd_vars, s2n_esgd_body) = strip_forall s2n_esgd_stmt;;

let (s2n_esgd_ante, s2n_esgd_ens) = dest_imp s2n_esgd_body;;

let (s2n_esgd_pre, s2n_esgd_post, s2n_esgd_frame) =
  match strip_comb s2n_esgd_ens with
    (_,[_;p;q;c]) -> (p,q,c) | _ -> failwith "s2n_esgd_ens";;

let s2n_esgd_spv = `stackpointer:int64`;;

let s2n_esgd_conjs = conjuncts s2n_esgd_ante;;

let S2N_ESGD_IMP_AND = TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;;

let s2n_esgd_flat_conv = REWRITE_CONV [ALLPAIRS; ALL; S2N_ESGD_IMP_AND];;

let s2n_esgd_try_flat c =
  try rand(concl(s2n_esgd_flat_conv c)) with Failure _ -> c;;

(* the leaves of the antecedent: the conjuncts that mention the stack
   pointer are flattened (not the big forall) *)
let s2n_esgd_leaves =
  itlist (fun c acc ->
    if free_in s2n_esgd_spv c && not(is_forall c)
    then (conjuncts(s2n_esgd_try_flat c)) @ acc
    else c :: acc) s2n_esgd_conjs [];;

let s2n_esgd_w_leaves = filter (free_in s2n_esgd_spv) s2n_esgd_leaves;;

let s2n_esgd_ap_leaves = filter (fun c -> not(free_in s2n_esgd_spv c))
                               s2n_esgd_leaves;;

(* ------------------------------------------------------------------------- *)
(* The stack pointer of the contract and the parameters of the definitions.  *)
(*                                                                           *)
(* csp is the stack pointer of the callee at its entry (the contract's       *)
(* stackpointer). The statement of s2n_client_hello_recv names the lowest    *)
(* address of the 96 bytes of the frame of the function stackpointer, so its *)
(* facts about the stack are those of the statement at csp - 96. The         *)
(* parameters of a definition are the variables of the statement that its    *)
(* body mentions, in the order of the statement.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_csp = `csp:int64`;;

let s2n_esgd_sp_chr = `word_sub (csp:int64) (word 96)`;;

(* the parameters of a definition: the variables of the statement that its
   body mentions, in the order of the statement *)
let s2n_esgd_params body =
  filter (fun v -> free_in v body) s2n_esgd_vars;;

let s2n_esgd_fun_ty a b = mk_type("fun",[a;b]);;

(* the W body: the stack facts at the stack pointer csp - 96 *)
let s2n_esgd_wbody =
  list_mk_conj (map (vsubst [s2n_esgd_sp_chr, s2n_esgd_spv])
    s2n_esgd_w_leaves);;

let s2n_esgd_wparams = s2n_esgd_params s2n_esgd_wbody;;

(* the AP body: the stack-independent facts of the antecedent *)
let s2n_esgd_apbody = list_mk_conj s2n_esgd_ap_leaves;;

let s2n_esgd_approps = s2n_esgd_params s2n_esgd_apbody;;

(* the memory facts of the precondition (the first 8 conjuncts are the
   image, the registers) *)
let s2n_esgd_pre_conjs = conjuncts (snd(dest_abs s2n_esgd_pre));;

let s2n_esgd_pre_mem = snd(chop_list 8 s2n_esgd_pre_conjs);;

let s2n_esgd_mbody = list_mk_conj s2n_esgd_pre_mem;;

(* ------------------------------------------------------------------------- *)
(* The success case of the postcondition.                                    *)
(*                                                                           *)
(* The register facts and the result 0 of the callee become true, an error   *)
(* result (-1) makes a disjunct false, and the postcondition of              *)
(* s2n_process_client_hello (sc_post) is unfolded.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_ptm = snd(dest_abs s2n_esgd_post);;

let s2n_esgd_sv = `s:armstate`;;

let s2n_esgd_T = `T`;;

let s2n_esgd_F = `F`;;

let s2n_esgd_reg_names = ["PC";"SP";"X30";"X19";"X20";"X29"];;

let s2n_esgd_is_reg_leaf t =
  is_eq t &&
  (match lhs t with
     Comb(Comb(Const("read",_), Const(r,_)), _) -> mem r s2n_esgd_reg_names
   | _ -> false);;

let s2n_esgd_is_x0 t =
  is_eq t &&
  (match lhs t with
     Comb(Comb(Const("read",_), Const("X0",_)), _) -> true | _ -> false);;

let s2n_esgd_x0_neg_rhs = `word 4294967295:int64`;;

let s2n_esgd_x0_zero_rhs = `word 0:int64`;;

let s2n_esgd_mk_neg_s t = if is_neg t then dest_neg t else mk_neg t;;

let s2n_esgd_mk_conj a b =
  if a = s2n_esgd_F || b = s2n_esgd_F then s2n_esgd_F
  else if a = s2n_esgd_T then b else if b = s2n_esgd_T then a
  else mk_conj(a,b);;

let s2n_esgd_is_sc_post t =
  (match strip_comb t with
     (Const("s2n_prch_sc_post_gcc13_O2",_), _) -> true | _ -> false);;

let rec s2n_esgd_prune t =
  if is_conj t then
    (let ps = map s2n_esgd_prune (conjuncts t) in
     if mem s2n_esgd_F ps then s2n_esgd_F
     else (match filter (fun x -> x <> s2n_esgd_T) ps with
             [] -> s2n_esgd_T | l -> list_mk_conj l))
  else if is_disj t then
    (let ps = map s2n_esgd_prune (disjuncts t) in
     if mem s2n_esgd_T ps then s2n_esgd_T
     else (match filter (fun x -> x <> s2n_esgd_F) ps with
             [] -> s2n_esgd_F | l -> list_mk_disj l))
  else if is_cond t then
    (let (c,(a,b)) = dest_cond t in
     let a' = s2n_esgd_prune a and b' = s2n_esgd_prune b in
     if a' = s2n_esgd_F && b' = s2n_esgd_F then s2n_esgd_F
     else if a' = s2n_esgd_F then s2n_esgd_mk_conj (s2n_esgd_mk_neg_s c) b'
     else if b' = s2n_esgd_F then s2n_esgd_mk_conj c a'
     else if a' = s2n_esgd_T && b' = s2n_esgd_T then s2n_esgd_T
     else mk_cond(c,a',b'))
  else if is_exists t then
    (let (v,b) = dest_exists t in
     let b' = s2n_esgd_prune b in
     if b' = s2n_esgd_F || b' = s2n_esgd_T then b' else mk_exists(v,b'))
  else if s2n_esgd_is_reg_leaf t then s2n_esgd_T
  else if s2n_esgd_is_x0 t then
    (if rhs t = s2n_esgd_x0_neg_rhs then s2n_esgd_F
     else if rhs t = s2n_esgd_x0_zero_rhs then s2n_esgd_T
     else failwith "x0 leaf")
  else if s2n_esgd_is_sc_post t then
    (let th = REWRITE_CONV[s2n_prch_sc_post_gcc13_O2] t in
     s2n_esgd_prune (rand(concl th)))
  else t;;

let s2n_esgd_qs0 = s2n_esgd_prune s2n_esgd_ptm;;

(* ------------------------------------------------------------------------- *)
(* The two halves of the success formula.                                    *)
(*                                                                           *)
(* QKS has the facts that do not read the connection (the heap, the blocks,  *)
(* AWS-LC's region); QCS has the facts that read it, with each read of the   *)
(* connection replaced by a field of the number cn (the contents of the      *)
(* connection, s2n_elp_bytes). A read outside the connection whose address   *)
(* is a field of the connection (the signature scheme that the connection    *)
(* points to) is abstracted by a variable alg, closed existentially, with    *)
(* the tie of alg to that scheme: the scheme is one of the schemes a_sch i   *)
(* of the preferences (i < a_count) and alg is its algorithm field a_alg i.  *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_conn = `conn:int64`;;

let s2n_esgd_cc = `cn:num`;;

(* the memory reads of a term *)
let s2n_esgd_reads t =
  find_terms (fun u -> match u with
      Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),_)),
           st) -> st = s2n_esgd_sv
    | _ -> false) t;;

(* the address of a memory read: read (memory :> bytesN A) s *)
let s2n_esgd_read_addr u =
  match u with
    Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),k)),_)
    -> (match k with
          Comb(Const(("bytes64"|"bytes32"|"bytes16"|"bytes8"),_), a) -> (a,
            None)
        | Comb(Const(("bytes"|"bytelist"),_), p) ->
            let (a,n) = dest_pair p in (a, Some n)
        | _ -> failwith "s2n_esgd_read_addr")
  | _ -> failwith "s2n_esgd_read_addr";;

(* a read of the connection: the address is conn or conn + k *)
let s2n_esgd_conn_off a =
  if a = s2n_esgd_conn then Some 0
  else (match a with
          Comb(Comb(Const("word_add",_), c), Comb(Const("word",_), k))
            when c = s2n_esgd_conn && is_numeral k ->
              Some (Num.int_of_num(dest_numeral k))
        | _ -> None);;

let s2n_esgd_is_conn_read u =
  s2n_esgd_conn_off (fst(s2n_esgd_read_addr u)) <> None;;

let s2n_esgd_has_conn_read t = exists s2n_esgd_is_conn_read (s2n_esgd_reads
  t);;

(* the numeric form of a read of the connection *)
let s2n_esgd_cc_form u =
  let (a,no) = s2n_esgd_read_addr u in
  let k = match s2n_esgd_conn_off a with Some k -> k | None -> failwith "cc" in
  let kt = mk_small_numeral k in
  let size = (match u with
      Comb(Comb(_, Comb(_, Comb(Const(n,_),_))),_) ->
        (match n with "bytes64" -> 8 | "bytes32" -> 4 | "bytes16" -> 2
                    | "bytes8" -> 1 | _ -> 0)
    | _ -> 0) in
  match no with
    Some n -> (* read bytes(A,n) s *)
      list_mk_comb(`s2n_elp_bytes_gcc13_O2`, [s2n_esgd_cc; kt; n])
  | None ->
      let e = list_mk_comb(`s2n_elp_bytes_gcc13_O2`,
                           [s2n_esgd_cc; kt; mk_small_numeral size]) in
      let ty = type_of u in
      mk_comb(inst [hd(snd(dest_type ty)), `:N`] `word:num->N word`, e);;

let s2n_esgd_conj_list l =
  match filter (fun x -> x <> s2n_esgd_T) l with
    [] -> s2n_esgd_T | l' -> list_mk_conj l';;

(* the ties of the abstractions of the reads (see below): a tie is a leaf of
   the formulas, not a node to map *)
let s2n_esgd_ties = ref ([]:term list);;

let s2n_esgd_is_tie t = exists (aconv t) !s2n_esgd_ties;;

(* generic map over the connectives of the success formula *)
let rec s2n_esgd_map_gen leaf wrap t =
  if is_conj t then
    wrap (s2n_esgd_conj_list (map (s2n_esgd_map_gen leaf wrap) (conjuncts t)))
  else if is_disj t then
    (let ps = map (s2n_esgd_map_gen leaf wrap) (disjuncts t) in
     if mem s2n_esgd_T ps then s2n_esgd_T else list_mk_disj ps)
  else if is_cond t then
    (let (c,(a,b)) = dest_cond t in
     let a' = s2n_esgd_map_gen leaf wrap a and b' = s2n_esgd_map_gen leaf wrap
       b in
     if a' = s2n_esgd_T && b' = s2n_esgd_T then s2n_esgd_T
     else wrap (mk_cond(c,a',b')))
  else if is_exists t && not(s2n_esgd_is_tie t) then
    (let (v,b) = dest_exists t in
     let b' = s2n_esgd_map_gen leaf wrap b in
     if b' = s2n_esgd_T then s2n_esgd_T else mk_exists(v,b'))
  else leaf t;;

(* a read outside the connection whose address mentions a read of the
   connection (the field of the signature scheme that the connection
   points to) is abstracted by a variable alg, closed existentially, with
   a tie: the address x is one of the schemes of the preferences and the
   variable is the algorithm field of that scheme,
     ?i. i < a_count /\ x = a_sch i /\ alg = a_alg i.
   The tie is a conjunct of the existential and a leaf of the formulas, as
   the facts about the connection are (in QCS the address is a field of
   cn, in QKS the tie is dropped: it reads the connection). *)
let s2n_esgd_alg_vars = ref ([]:term list);;

let s2n_esgd_alg_reads = ref ([]:(term * term) list);;

let s2n_esgd_leaf_abs t =
  if not(free_in s2n_esgd_sv t) then t
  else
    (let rds = s2n_esgd_reads t in
     let others = setify(filter (fun u -> not(s2n_esgd_is_conn_read u) &&
                    s2n_esgd_has_conn_read (fst(s2n_esgd_read_addr u))) rds) in
     let vs = map (fun (u,i) ->
        mk_var("alg" ^ (if i = 0 then "" else string_of_int i), type_of u))
        (zip others (0 -- (length others - 1))) in
     List.iter (fun (v,u) ->
       if can (assoc v) !s2n_esgd_alg_reads &&
          assoc v !s2n_esgd_alg_reads <> u
       then failwith "s2n_esgd_leaf_abs: one variable for two reads"
       else s2n_esgd_alg_reads := (v,u) :: !s2n_esgd_alg_reads)
       (zip vs others);
     s2n_esgd_alg_vars := union vs !s2n_esgd_alg_vars;
     subst (zip vs others) t);;

(* the tie of the variable v, which stands for the read u of the field at
   offset 20 (the algorithm) of the structure at the address x, a read of
   the connection *)
let s2n_esgd_alg_tie v u =
  List.iter (fun w -> if not(mem w s2n_esgd_vars)
                      then failwith "s2n_esgd_alg_tie: variable")
    [`a_count:num`; `a_sch:num->int64`; `a_alg:num->int32`];
  match s2n_esgd_read_addr u with
    (Comb(Comb(Const("word_add",_), x), Comb(Const("word",_), k)), None)
      when k = `20` && s2n_esgd_has_conn_read x ->
        let i = `i:num` in
        let tie = mk_exists(i, list_mk_conj
          [mk_binop `(<):num->num->bool` i `a_count:num`;
           mk_eq(x, mk_comb(`a_sch:num->int64`, i));
           mk_eq(v, mk_comb(`a_alg:num->int32`, i))]) in
        s2n_esgd_ties := tie :: !s2n_esgd_ties; tie
  | _ -> failwith "s2n_esgd_alg_tie: unexpected read";;

let s2n_esgd_wrap_alg t =
  let vs = filter (fun v -> free_in v t) !s2n_esgd_alg_vars in
  if vs = [] then t
  else (s2n_esgd_alg_vars := subtract !s2n_esgd_alg_vars vs;
        let ties = map (fun v ->
          s2n_esgd_alg_tie v (assoc v !s2n_esgd_alg_reads)) vs in
        list_mk_exists(vs, list_mk_conj (conjuncts t @ ties)));;

(* the success case on the state, with the abstraction *)
let s2n_esgd_qs = s2n_esgd_map_gen s2n_esgd_leaf_abs s2n_esgd_wrap_alg
  s2n_esgd_qs0;;

let s2n_esgd_qs_u =
  rand(concl(REWRITE_CONV[S2N_CHV2_PIECES] s2n_esgd_qs));;

(* the kept part: the memory facts outside the connection *)
let s2n_esgd_leaf_k t =
  if free_in s2n_esgd_sv t && s2n_esgd_has_conn_read t then s2n_esgd_T else t;;

let s2n_esgd_qks = s2n_esgd_map_gen s2n_esgd_leaf_k (fun t -> t)
  s2n_esgd_qs_u;;

(* the connection part: the facts about the connection as a number cn *)
(* the read of AWS-LC's region (ka,kl) is the number km, the contents of the
   region after the call, in QCS: the facts about the key-value state of
   AWS-LC that QCS has (they name the connection) are then tied to the
   region that the postcondition of the statement of s2n_establish_session
   reads, as the facts of QKS are *)
let s2n_esgd_km = `km:num`;;

let s2n_esgd_ka_read = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate)`;;

let s2n_esgd_leaf_c t =
  let t = subst [s2n_esgd_km, s2n_esgd_ka_read] t in
  if not(free_in s2n_esgd_sv t) then t
  else if not(s2n_esgd_has_conn_read t) then s2n_esgd_T
  else
    (let conn_rds = setify (filter s2n_esgd_is_conn_read (s2n_esgd_reads t)) in
     subst (map (fun u -> (s2n_esgd_cc_form u, u)) conn_rds) t);;

let s2n_esgd_qcs = s2n_esgd_map_gen s2n_esgd_leaf_c (fun t -> t)
  s2n_esgd_qs_u;;

(* ------------------------------------------------------------------------- *)
(* The definitions of AP, W, P, QS, QKS and QCS.                             *)
(*                                                                           *)
(* AP: the facts of the antecedent of the callee that do not mention the     *)
(* stack pointer; W: those that do, at csp - 96; P: AP and the memory facts  *)
(* of the precondition; QS, QKS and QCS: the success formula and its two     *)
(* halves.                                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_def name args body =
  let c = mk_var(name, itlist (fun v t -> s2n_esgd_fun_ty (type_of v) t) args
    bool_ty) in
  new_definition (mk_eq(list_mk_comb(c,args), body));;

let s2n_esgd_const_of th = fst(strip_comb(lhs(snd(strip_forall(concl th)))));;

(* the stack-independent facts of the antecedent *)
let S2N_ESGD_AP = s2n_esgd_def "S2N_ESGD_AP" s2n_esgd_approps s2n_esgd_apbody;;

let s2n_esgd_c_ap = s2n_esgd_const_of S2N_ESGD_AP;;

let s2n_esgd_ap_tm = list_mk_comb(s2n_esgd_c_ap, s2n_esgd_approps);;

(* the facts about the stack, at the stack pointer csp - 96 *)
let S2N_ESGD_W = s2n_esgd_def "S2N_ESGD_W" (s2n_esgd_wparams @ [s2n_esgd_csp])
                            s2n_esgd_wbody;;

let s2n_esgd_c_w = s2n_esgd_const_of S2N_ESGD_W;;

let s2n_esgd_w_tm = list_mk_comb(s2n_esgd_c_w, s2n_esgd_wparams);;

(* the precondition: the antecedent and the memory facts *)
let s2n_esgd_pbody = mk_conj(s2n_esgd_ap_tm, s2n_esgd_mbody);;

let s2n_esgd_pparams = s2n_esgd_params s2n_esgd_pbody;;

let S2N_ESGD_P = s2n_esgd_def "S2N_ESGD_P" (s2n_esgd_pparams @ [s2n_esgd_sv])
                            s2n_esgd_pbody;;

let s2n_esgd_c_p = s2n_esgd_const_of S2N_ESGD_P;;

let s2n_esgd_p_tm = list_mk_comb(s2n_esgd_c_p, s2n_esgd_pparams);;

(* the success case of the postcondition, on the state, its kept part, and
   its part about the connection (as a number cc) *)
let S2N_ESGD_QS = s2n_esgd_def "S2N_ESGD_QS" (s2n_esgd_params s2n_esgd_qs @
  [s2n_esgd_sv])
                             s2n_esgd_qs;;

let s2n_esgd_qs_params = s2n_esgd_params s2n_esgd_qs;;

let s2n_esgd_c_qs = s2n_esgd_const_of S2N_ESGD_QS;;

let S2N_ESGD_QKS = s2n_esgd_def "S2N_ESGD_QKS" (s2n_esgd_params s2n_esgd_qks @
  [s2n_esgd_sv])
                              s2n_esgd_qks;;

let s2n_esgd_qks_params = s2n_esgd_params s2n_esgd_qks;;

let s2n_esgd_c_qks = s2n_esgd_const_of S2N_ESGD_QKS;;

let S2N_ESGD_QCS = s2n_esgd_def "S2N_ESGD_QCS" (s2n_esgd_params s2n_esgd_qcs @
  [s2n_esgd_cc; s2n_esgd_km])
                              s2n_esgd_qcs;;

let s2n_esgd_qcs_params = s2n_esgd_params s2n_esgd_qcs;;

let s2n_esgd_c_qcs = s2n_esgd_const_of S2N_ESGD_QCS;;

(* ------------------------------------------------------------------------- *)
(* J, KP, Q, QK and QC.                                                      *)
(*                                                                           *)
(* J: the contents of the configuration block and of the data segment, which *)
(* the call keeps. KP: the facts that every outcome has (the first conjunct  *)
(* of the postcondition, the heap h1 or h3, S2N_CHV2_KEPT). Q r s: AP, J, KP *)
(* and (the result is negative, or QS s). QC r cn: the result is negative,   *)
(* or QCS cn. QK r s: the allocator model with the heap and the live blocks  *)
(* after the call (what the keep lemma for the three later calls needs) and  *)
(* (the result is negative, or QKS s).                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_rv = `rv:int32`;;

let s2n_esgd_bit31 = mk_comb(`bit 31:int32->bool`, s2n_esgd_rv);;

(* the contents of the configuration block and of the data segment, kept *)
let s2n_esgd_j =
  `read (memory :> bytes(xa:int64,xl:num)) s = xv /\
   read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv`;;

(* the facts that every outcome has, from the statement *)
let s2n_esgd_ptm_conjs = conjuncts s2n_esgd_ptm;;

let s2n_esgd_find_ex name tm =
  find_term (fun t -> is_exists t &&
                      fst(dest_var(fst(dest_exists t))) = name) tm;;

let s2n_esgd_kept_leaf =
  find_term (fun t -> is_comb t &&
    (match fst(strip_comb t) with
       Const("S2N_CHV2_KEPT",_) -> true | _ -> false)) s2n_esgd_ptm;;

let s2n_esgd_kp_conjs =
 [el 0 s2n_esgd_ptm_conjs;
  mk_disj(s2n_esgd_find_ex "h3" s2n_esgd_ptm, s2n_esgd_find_ex "h1"
    s2n_esgd_ptm);
  s2n_esgd_kept_leaf];;

let s2n_esgd_qs_tm = list_mk_comb(s2n_esgd_c_qs, s2n_esgd_qs_params @
  [s2n_esgd_sv]);;

let s2n_esgd_qks_tm = list_mk_comb(s2n_esgd_c_qks, s2n_esgd_qks_params @
  [s2n_esgd_sv]);;

let s2n_esgd_qcs_tm = list_mk_comb(s2n_esgd_c_qcs, s2n_esgd_qcs_params @
  [s2n_esgd_cc; s2n_esgd_km]);;

let s2n_esgd_qbody =
  list_mk_conj ([s2n_esgd_ap_tm; s2n_esgd_j] @ s2n_esgd_kp_conjs @
                [mk_disj(s2n_esgd_bit31, s2n_esgd_qs_tm)]);;

let s2n_esgd_qparams = s2n_esgd_params s2n_esgd_qbody;;

let S2N_ESGD_Q = s2n_esgd_def "S2N_ESGD_Q" (s2n_esgd_qparams @ [s2n_esgd_rv;
  s2n_esgd_sv])
                            s2n_esgd_qbody;;

let s2n_esgd_c_q = s2n_esgd_const_of S2N_ESGD_Q;;

let s2n_esgd_q_tm = list_mk_comb(s2n_esgd_c_q, s2n_esgd_qparams);;

(* the facts of the antecedent of the callee that its postcondition keeps and
   that the keep lemma of the frame of the caller needs: the allocator model
   and the heap and the live blocks after the call *)
let s2n_esgd_leaf_named nm =
  find (fun c -> match c with
      Comb(Comb(Const("=",_), Var(n,_)), _) -> n = nm | _ -> false)
    s2n_esgd_ap_leaves;;

let s2n_esgd_am_leaf =
  find (fun c -> match fst(strip_comb c) with
      Const("allocator_model",_) -> true | _ -> false) s2n_esgd_ap_leaves;;

let s2n_esgd_qkbody =
  list_mk_conj [s2n_esgd_am_leaf; s2n_esgd_leaf_named "live2";
                s2n_esgd_leaf_named "heap_repr2";
                mk_disj(s2n_esgd_bit31, s2n_esgd_qks_tm)];;

let s2n_esgd_qkparams = s2n_esgd_params s2n_esgd_qkbody;;

let S2N_ESGD_QK = s2n_esgd_def "S2N_ESGD_QK" (s2n_esgd_qkparams @ [s2n_esgd_rv;
  s2n_esgd_sv])
                             s2n_esgd_qkbody;;

let s2n_esgd_c_qk = s2n_esgd_const_of S2N_ESGD_QK;;

let s2n_esgd_qk_tm = list_mk_comb(s2n_esgd_c_qk, s2n_esgd_qkparams);;

let s2n_esgd_qcbody = mk_disj(s2n_esgd_bit31, s2n_esgd_qcs_tm);;

let s2n_esgd_qcparams = s2n_esgd_params s2n_esgd_qcbody;;

let S2N_ESGD_QC = s2n_esgd_def "S2N_ESGD_QC" (s2n_esgd_qcparams @ [s2n_esgd_rv;
  s2n_esgd_cc; s2n_esgd_km])
                             s2n_esgd_qcbody;;

let s2n_esgd_c_qc = s2n_esgd_const_of S2N_ESGD_QC;;

let s2n_esgd_qc_tm = list_mk_comb(s2n_esgd_c_qc, s2n_esgd_qcparams);;

(* ------------------------------------------------------------------------- *)
(* The statement of the lemma.                                               *)
(*                                                                           *)
(* The premises of s2n_establish_session_gen_spec.ml about the call, for the *)
(* predicates W, P, Q, QC and QK of this file, the window N = 65856 of the   *)
(* contract and the stack pointer esp of the function (W is applied at esp - *)
(* 32, the stack pointer of the call). They are the six parts C1 to C6 of    *)
(* the proof, which the last theorem of the file puts together.              *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_es_stmt =
  S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (s2n_esgd_es_vars, s2n_esgd_es_body) = strip_forall s2n_esgd_es_stmt;;

let (s2n_esgd_es_ante, _) = dest_imp s2n_esgd_es_body;;

let s2n_esgd_es_conjs = conjuncts s2n_esgd_es_ante;;

let s2n_esgd_const_in name c =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) c;;

let s2n_esgd_es_p1 = find (s2n_esgd_const_in "S2N_CHV2_ES_CHR_CONTRACT")
  s2n_esgd_es_conjs;;

let s2n_esgd_es_p2 = find (s2n_esgd_const_in "S2N_CHV2_ES_KEPT")
  s2n_esgd_es_conjs;;

let s2n_esgd_es_p3 = find (s2n_esgd_const_in "S2N_CHV2_ES_ATOMS")
  s2n_esgd_es_conjs;;

let s2n_esgd_es_p1c = snd(dest_imp s2n_esgd_es_p1);;

let s2n_esgd_esp = `esp:int64`;;

let s2n_esgd_nes = `NES:num`;;

let s2n_esgd_subst_es =
  vsubst [s2n_esgd_w_tm, `W:int64->bool`;
          s2n_esgd_p_tm, `P:armstate->bool`;
          s2n_esgd_q_tm, `Q:int32->armstate->bool`;
          s2n_esgd_qc_tm, `QC:int32->num->num->bool`;
          s2n_esgd_qk_tm, `QK:int32->armstate->bool`;
          `65856`, `N:num`;
          s2n_esgd_esp, `stackpointer:int64`;
          `sec:int64`, `secure:int64`;
          `config:int64`, `cfg:int64`];;

let s2n_esgd_concl =
  list_mk_conj (map s2n_esgd_subst_es [s2n_esgd_es_p1c; s2n_esgd_es_p2;
    s2n_esgd_es_p3]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the lemma.                                              *)
(*                                                                           *)
(* The numbers and the separation facts of the statement of                  *)
(* s2n_establish_session about its window of NES bytes below esp, the        *)
(* regions of the library and of the allocator, the K/T block of the         *)
(* statement of the callee at the frame of the function, the callback of the *)
(* early data and the tables of the handshakes.                              *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["libs2n_size"; "libs2n_data"; "libs2n_data_size"; "libs2n_tls_size";
   "s2n_connection_size"; "s2n_config__early_data_cb";
   "data_tls13_handshakes"; "data_handshakes"];;

let s2n_esgd_win_regs =
  `[word pc:int64,libs2n_size; word(pc + libs2n_data):int64,libs2n_data_size;
    ea:int64,el; tlsb:int64,libs2n_tls_size;
    conn:int64,s2n_connection_size;
    word_sub (esp:int64) (word NES),NES]`;;

(* the big conjunct of the K/T block at the stack pointer of the lemma *)
let s2n_esgd_kt_leaf = find is_forall s2n_esgd_w_leaves;;

let s2n_esgd_kt_inst =
  vsubst [`word_sub (word_sub (esp:int64) (word 32)) (word 96)`, s2n_esgd_spv]
         s2n_esgd_kt_leaf;;

let s2n_esgd_hyps =
 [`aligned 16 (esp:int64)`;
  `65888 <= NES /\ NES <= val (esp:int64)`;
  `sk + 1296 <= 65824`;
  `ALL (S2N_CHV2_ES_APART (esp:int64) NES)
     [word 0:int64,4096; word pc:int64,libs2n_size;
      word(pc + libs2n_data):int64,libs2n_data_size;
      tlsb:int64,libs2n_tls_size; ea:int64,el;
      conn:int64,s2n_connection_size; xa:int64,xl]`;
  mk_comb(`ALL (nonoverlapping (ka:int64,kl:num))`, s2n_esgd_win_regs);
  mk_comb(`ALL (nonoverlapping (sec:int64,8))`, s2n_esgd_win_regs);
  list_mk_comb(`ALLPAIRS
    nonoverlapping:(int64#num)list->(int64#num)list->bool`,
               [s2n_esgd_win_regs; `regions:(int64#num)list`]);
  `nonoverlapping (xa:int64,xl:num) (word pc:int64,libs2n_size)`;
  `psk = word 0:int64`;
  s2n_esgd_kt_inst;
  `~(config:int64 = word 0) /\ ~(cb:int64 = word 0)
   ==> s2n_early_data_cb_contract_gcc13_O2 cb 256 pc tga tlsb ea el ev conn`;
  `s2n_elp_bytes_gcc13_O2 dv (data_tls13_handshakes - libs2n_data) 32768 =
   num_of_wordlist tls13_handshakes_gcc13_O2 /\
   s2n_elp_bytes_gcc13_O2 dv (data_handshakes - libs2n_data) 32768 = hs12`;
  `word(s2n_elp_bytes_gcc13_O2 xv
        (val(word_sub (config:int64) xa) + s2n_config__early_data_cb) 8) =
   (cb:int64)`];;

let s2n_esgd_lvars =
  let body = list_mk_conj (s2n_esgd_hyps @ [s2n_esgd_concl]) in
  filter (fun v -> free_in v body)
         (s2n_esgd_vars @ [`cb:int64`; `hs12:num`; s2n_esgd_esp;
           s2n_esgd_nes]);;

let S2N_ESGD_DISCHARGE_STMT =
  list_mk_forall(s2n_esgd_lvars,
    mk_imp(list_mk_conj s2n_esgd_hyps, s2n_esgd_concl));;

(* ----------------------------------------------------------------------- *)
(* Arithmetic: the bytes of a number, of a number after writes             *)
(* (s2n_prch_splice_gcc13_O2), and the words of their values.              *)
(* ----------------------------------------------------------------------- *)

(* the l bytes of a number reduced to its low bytes *)
let S2N_ESGD_MOD_DIV = prove
 (`!y n k m. k + m <= n
     ==> ((y MOD 2 EXP (8 * n)) DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m) =
         (y DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (8 * n) (8 * k + 8 * m) = 8 * k + 8 * m` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_ESGD_ELP_ELP = prove
 (`!x a n k m. k + m <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x a n) k m =
         s2n_elp_bytes_gcc13_O2 x (a + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_ESGD_MOD_DIV] THEN
  REWRITE_TAC[DIV_DIV; LEFT_ADD_DISTRIB; EXP_ADD]);;

(* the bytes of a sum a + 2^(8s) * w from the byte s on are those of w *)
let S2N_ESGD_HIGH1 = prove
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

let S2N_ESGD_HIGH2 = prove
 (`!a b r s l k m. a < 2 EXP (8 * s) /\ b < 2 EXP (8 * l) /\ s + l <= k
     ==> s2n_elp_bytes_gcc13_O2 (a + 2 EXP (8 * s) * (b + 2 EXP (8 * l) * r))
           k m =
         s2n_elp_bytes_gcc13_O2 r (k - s - l) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b + 2 EXP (8 * l) * r`; `s:num`; `k:num`; `m:num`]
         S2N_ESGD_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`b:num`; `r:num`; `l:num`; `k - s:num`; `m:num`]
         S2N_ESGD_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* the low bytes of a sum a + 2^(8s) * w, with a = a number mod 2^(8s) *)
let S2N_ESGD_LOW1 = prove
 (`!c k0 s w k m. k + m <= s
     ==> s2n_elp_bytes_gcc13_O2
           ((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) MOD
    2 EXP (8 * s) = s2n_elp_bytes_gcc13_O2 c k0 s`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_MULT_ADD] THEN
    REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) +
                 2 EXP (8 * s) * w`; `s:num`; `k:num`; `m:num`]
         S2N_ESGD_MOD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[GSYM s2n_elp_bytes_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC S2N_ESGD_ELP_ELP THEN
  ASM_REWRITE_TAC[]);;

(* the four steps for the splice of a list of writes *)
let S2N_ESGD_SPLICE_NIL = prove
 (`!c k0 n k m. k + m <= n - k0
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c k0 n []) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2] THEN
  REWRITE_TAC[GSYM s2n_elp_bytes_gcc13_O2] THEN
  MATCH_MP_TAC S2N_ESGD_ELP_ELP THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_SPLICE_LOW = prove
 (`!c k0 n kw l v rest k m. k + m <= kw - k0
     ==> s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MATCH_MP_TAC S2N_ESGD_LOW1 THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_SPLICE_HIGH = prove
 (`!c k0 n kw l v rest k m. (kw - k0) + l <= k
     ==> s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) k m =
         s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c (kw + l) n rest) (k - (kw - k0) - l) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MATCH_MP_TAC S2N_ESGD_HIGH2 THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH]);;

let S2N_ESGD_SPLICE_HIT = prove
 (`!c k0 n kw l v rest.
     s2n_elp_bytes_gcc13_O2
       (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) (kw - k0) l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (kw - k0))`;
    `v MOD 2 EXP (8 * l) + 2 EXP (8 * l) *
     s2n_prch_splice_gcc13_O2 c (kw + l) n rest`;
    `kw - k0:num`; `kw - k0:num`; `l:num`] S2N_ESGD_HIGH1) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH; LE_REFL; SUB_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN REWRITE_TAC[MOD_MOD_REFL]);;

let s2n_esgd_inum t = Num.int_of_num(dest_numeral t);;

(* conversions on the arguments of the right side of an equation whose right *)
(* side is s2n_elp_bytes x k m                                               *)
let s2n_esgd_on_k c = RAND_CONV(RATOR_CONV(RAND_CONV c));;

let s2n_esgd_on_x c = RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV c)));;

let s2n_esgd_on_splice_k0 c = RATOR_CONV(RATOR_CONV(RAND_CONV c));;

(* the value of s2n_elp_bytes x k m for a numeral k and m, where x is a      *)
(* number s2n_elp_bytes y a n or the splice of writes: a theorem             *)
(* s2n_elp_bytes x k m = ..., in terms of the original number                *)
let rec s2n_esgd_elp_conv tm =
  let continue th =
    let r = rand(concl th) in
    (try TRANS th (s2n_esgd_elp_conv r) with Failure _ -> th) in
  let discharge th = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
  match strip_comb tm with
    (Const("s2n_elp_bytes_gcc13_O2",_), [x;kt;mt]) ->
      let k = s2n_esgd_inum kt and m = s2n_esgd_inum mt in
      (match strip_comb x with
         (Const("s2n_elp_bytes_gcc13_O2",_), [y;at;nt]) ->
           let th = discharge(SPECL [y;at;nt;kt;mt] S2N_ESGD_ELP_ELP) in
           continue(CONV_RULE(s2n_esgd_on_k NUM_REDUCE_CONV) th)
       | (Const("s2n_prch_splice_gcc13_O2",_), [c;k0t;nt;ws]) ->
           let k0 = s2n_esgd_inum k0t and n = s2n_esgd_inum nt in
           (match ws with
              Const("NIL",_) ->
                let th = discharge(SPECL [c;k0t;nt;kt;mt] S2N_ESGD_SPLICE_NIL)
                in
                continue(CONV_RULE(s2n_esgd_on_k NUM_REDUCE_CONV) th)
            | Comb(Comb(Const("CONS",_), w), rest) ->
                let (kwt, lv) = dest_pair w in
                let (lt, vt) = dest_pair lv in
                let kw = s2n_esgd_inum kwt and l = s2n_esgd_inum lt in
                let args = [c;k0t;nt;kwt;lt;vt;rest;kt;mt] in
                if k + m <= kw - k0 then
                  let th = discharge(SPECL args S2N_ESGD_SPLICE_LOW) in
                  continue(CONV_RULE(s2n_esgd_on_k NUM_REDUCE_CONV) th)
                else if (kw - k0) + l <= k then
                  let th = discharge(SPECL args S2N_ESGD_SPLICE_HIGH) in
                  let th = CONV_RULE(s2n_esgd_on_k NUM_REDUCE_CONV) th in
                  let th = CONV_RULE(s2n_esgd_on_x
                    (s2n_esgd_on_splice_k0 NUM_REDUCE_CONV)) th in
                  continue th
                else if k = kw - k0 && m = l then
                  let th = SPECL [c;k0t;nt;kwt;lt;vt;rest] S2N_ESGD_SPLICE_HIT
                  in
                  CONV_RULE(LAND_CONV(RATOR_CONV(RAND_CONV
                    NUM_REDUCE_CONV))) th
                else failwith "s2n_esgd_elp_conv: the field overlaps a write"
            | _ -> failwith "s2n_esgd_elp_conv: list")
       | _ -> failwith "s2n_esgd_elp_conv: no step")
  | _ -> failwith "s2n_esgd_elp_conv";;

(* ------------------------------------------------------------------------- *)
(* The window of s2n_establish_session.                                      *)
(*                                                                           *)
(* A region apart from the window of NES bytes below esp is apart from every *)
(* piece of it (the frames of the callee and of its callees); the pieces of  *)
(* the stack, in terms of esp.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_SUBWIN = prove
 (`!(e:int64) c k NES. k <= c /\ c <= NES /\ NES <= val e
     ==> contained (word_sub e (word c),k) (word_sub e (word NES),NES)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `NES < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `e:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word_sub e (word c)) (word_sub e (word NES)):int64 =
                word(NES - c)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(NES - c):int64) = NES - c` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* the pieces of the stack of the callee, in terms of the stack pointer of
   the function: csp = esp - 32, the stack pointer of the statement csp - 96 *)
let S2N_ESGD_N1 = prove
 (`word_sub (word_sub (word_sub (e:int64) (word 32)) (word 96)) (word 65760) =
   word_sub e (word 65888)`, CONV_TAC WORD_RULE);;

let S2N_ESGD_N2 = prove
 (`word_sub (word_sub (e:int64) (word 32)) (word 96) = word_sub e (word 128)`,
  CONV_TAC WORD_RULE);;

let S2N_ESGD_N3 = prove
 (`word_add (word_sub (word_sub (e:int64) (word 32)) (word 96)) (word 64) =
   word_sub e (word 64)`, CONV_TAC WORD_RULE);;

let S2N_ESGD_N4 = prove
 (`word_add (word_sub (word_sub (word_sub (e:int64) (word 32)) (word 96))
              (word (sk + 1296))) (word 64) = word_sub e (word (sk + 1360))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ESGD_NOV_SYM = prove
 (`!x y:int64#num. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

(* a region apart from the window of the function is apart from a piece
   of it *)
let S2N_ESGD_SUB_NOV = prove
 (`!(e:int64) c k NES x.
     k <= c /\ c <= NES /\ NES <= val e /\
     nonoverlapping x (word_sub e (word NES),NES)
     ==> nonoverlapping (word_sub e (word c),k) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (e:int64) (word NES),NES)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ESGD_SUBWIN THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_SUB_NOV_ALL = prove
 (`!(e:int64) c k NES l.
     k <= c /\ c <= NES /\ NES <= val e /\
     ALL (nonoverlapping (word_sub e (word NES),NES)) l
     ==> ALL (nonoverlapping (word_sub e (word c),k)) l`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (word_sub (e:int64) (word NES),NES)) l` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_ESGD_SUB_NOV THEN EXISTS_TAC `NES:num` THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_VAL_SUB = prove
 (`!(e:int64) c. c <= val e ==> val(word_sub e (word c)) = val e - c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64]
    THEN
  SUBGOAL_THEN `c < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `e:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_ESGD_ZERO1 = prove
 (`!y. nonoverlapping (word 0:int64,4096) y ==> nonoverlapping (word 0:int64,1)
   y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64; WORD_SUB_REFL; VAL_WORD_0] THEN
    ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let s2n_esgd_head_name t =
  match fst(strip_comb t) with Const(n,_) -> n | _ -> "";;

(* ------------------------------------------------------------------------- *)
(* C4: W holds at the stack pointer of the call (esp - 32): the facts of the *)
(* statement of the callee about the stack, for the pieces of the window.    *)
(*                                                                           *)
(* ------------------------------------------------------------------------- *)

(* expand the ALL and ALLPAIRS lists among the assumptions *)
let S2N_ESGD_EXPAND_LISTS =
  W(fun (asl,w) ->
    let alls = filter (fun (_,th) ->
      let n = s2n_esgd_head_name (concl th) in n = "ALL" || n = "ALLPAIRS") asl
        in
    MAP_EVERY (fun (_,th) ->
      let th' = REWRITE_RULE[ALL; ALLPAIRS; S2N_CHV2_ES_APART] th in
      MAP_EVERY ASSUME_TAC (CONJUNCTS th')) alls);;

let S2N_ESGD_C4_ARITH =
  SUBGOAL_THEN `128 <= val (esp:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_ESGD_VAL_SUB] THEN
  MP_TAC(ISPEC `esp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC;;

let S2N_ESGD_C4_NOV =
  MATCH_MP_TAC S2N_ESGD_SUB_NOV THEN EXISTS_TAC `NES:num` THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_ESGD_ZERO1) ;
         ASM_ARITH_TAC;
         MATCH_MP_TAC S2N_ESGD_ZERO1 THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_C4_LEAF =
  W(fun (asl,w) ->
    let n = s2n_esgd_head_name w in
    if n = "aligned" then ALIGNED_WORD_TAC
    else if n = "<=" then S2N_ESGD_C4_ARITH
    else if n = "ALL" then
      MATCH_MP_TAC S2N_ESGD_SUB_NOV_ALL THEN EXISTS_TAC `NES:num` THEN
      REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC]
    else if n = "nonoverlapping" then S2N_ESGD_C4_NOV
    else if is_imp w then
      DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN S2N_ESGD_C4_NOV
    else if is_forall w then FIRST_ASSUM ACCEPT_TAC
    else ALL_TAC);;

(* the six parts of the conclusion, each with the hypotheses *)
let s2n_esgd_parts = conjuncts s2n_esgd_concl;;

let s2n_esgd_part_stmt c =
  list_mk_forall(s2n_esgd_lvars, mk_imp(list_mk_conj s2n_esgd_hyps, c));;

let S2N_ESGD_C4_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[S2N_ESGD_W; S2N_ESGD_N1; S2N_ESGD_N2; S2N_ESGD_N3; S2N_ESGD_N4]
    THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ESGD_N1; S2N_ESGD_N2; S2N_ESGD_N3;
                              S2N_ESGD_N4]) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  REPEAT CONJ_TAC THEN S2N_ESGD_C4_LEAF;;

let S2N_ESGD_C4 = prove(s2n_esgd_part_stmt (el 3 s2n_esgd_parts),
  S2N_ESGD_C4_TAC);;

(* ------------------------------------------------------------------------- *)
(* The postcondition of the theorem of s2n_client_hello_recv, at the stack   *)
(* pointer csp - 96, gives the registers and Q of the result in w0.          *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_norm96 = WORD_RULE `word_add (word_sub (x:int64) (word 96)) (word
  96) = x`;;

let s2n_esgd_inst_post =
  let t = vsubst [s2n_esgd_sp_chr, s2n_esgd_spv; `ra:int64`,
    `returnaddress:int64`]
                 s2n_esgd_ptm in
  rhs(concl(DEPTH_CONV(REWR_CONV s2n_esgd_norm96) t));;

let s2n_esgd_pc_concl =
  list_mk_conj [`read PC s = (ra:int64)`; `read SP s = (csp:int64)`;
                `read X19 s = (x19_init:int64)`; `read X20 s =
                  (x20_init:int64)`;
                `read X29 s = (x29_init:int64)`;
                mk_comb(mk_comb(s2n_esgd_q_tm, `read W0 s:int32`),
                  s2n_esgd_sv)];;

(* the fact of the precondition about the algorithm fields of the schemes of
   the preferences, and the K/T block of the antecedent at csp - 96 (they
   give the tie of the algorithm of the stored scheme) *)
let s2n_esgd_f_leaf = find (free_in `a_alg:num->int32`) s2n_esgd_pre_mem;;

let s2n_esgd_kt_c1 = vsubst [s2n_esgd_sp_chr, s2n_esgd_spv] s2n_esgd_kt_leaf;;

let s2n_esgd_pc_hyp = list_mk_conj [s2n_esgd_ap_tm; s2n_esgd_j;
  s2n_esgd_f_leaf; s2n_esgd_kt_c1; s2n_esgd_inst_post];;

let s2n_esgd_pc_vars =
  sort (fun a b -> fst(dest_var a) <= fst(dest_var b))
       (frees(mk_imp(s2n_esgd_pc_hyp, s2n_esgd_pc_concl)));;

let s2n_esgd_postconv_stmt =
  list_mk_forall(s2n_esgd_pc_vars, mk_imp(s2n_esgd_pc_hyp,
    s2n_esgd_pc_concl));;

let S2N_ESGD_W0_NEG = prove
 (`!s:armstate. read X0 s = word 4294967295 ==> bit 31 (read W0 s:int32)`,
  GEN_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scheme that the call stores: the tie of the abstraction.              *)
(*                                                                           *)
(* The success formula abstracts the read of the algorithm field of the      *)
(* scheme stored in the connection by a variable alg and ties it to that     *)
(* scheme (see the generation of QS): the scheme stored is one of the        *)
(* schemes of the preferences, a_sch i with i < a_count, and alg is a_alg i. *)
(* For a version above 32 the scheme stored is the first valid scheme that   *)
(* the peer offers, or the fallback, which is NULL or one of the schemes;    *)
(* it is not NULL in the success case. The field that the call leaves at     *)
(* the scheme is a_alg i because the schemes of the preferences keep their   *)
(* contents (S2N_ESGD_F_REL), and the actual version after the call is 34   *)
(* (the K/T block of the antecedent).                                        *)
(* ------------------------------------------------------------------------- *)

(* helpers that find the assumptions of a goal (used by the K/T facts here   *)
(* and by the facts of the part C6) *)
let s2n_esgd_find_asm asl c = snd(find (fun (_,th) -> concl th = c) asl);;

(* a conjunction of assumptions, with the structure of the term *)
let rec s2n_esgd_conj_of asl t =
  if is_conj t then
    (let (l,r) = dest_conj t in
     CONJ (s2n_esgd_conj_of asl l) (s2n_esgd_conj_of asl r))
  else
    (try s2n_esgd_find_asm asl t with Failure _ ->
       (Printf.printf "NOT FOUND: %s\n%!" (s2n_esgd_short t 300); failwith
         "conj_of"));;

(* detach an implication whose antecedent is a conjunction of assumptions *)
let s2n_esgd_detach asl th =
  let (a,_) = dest_imp(concl th) in
  MP th (s2n_esgd_conj_of asl a);;

let S2N_ESGD_FALLBACK_MEM = prove
 (`!ok sp sch (n:num).
     s2n_sig_fallback_gcc13_O2 ok sp sch n = word 0 \/
     ?i. i < n /\ s2n_sig_fallback_gcc13_O2 ok sp sch n = (sch:num->int64) i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_sig_fallback_gcc13_O2];
    REWRITE_TAC[s2n_sig_fallback_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
     (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC]);;

(* the stored scheme (not NULL) of a version above 32 is one of the schemes *)
let S2N_ESGD_STORED_SCHEME = prove
 (`!pc (v:byte) (auth:int32) (mode:int32) (ptype:int32) count
    (sch:num->int64) (iana:num->int16) (ok:num->bool) (ss:int16 list)
    (x:int64).
     32 < val v /\ ~(x = word 0) /\
     s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana ok ss x
     ==> ?i. i < count /\ x = sch i`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana
       ok ss x` THEN
  REWRITE_TAC[s2n_prch_sa_stored_gcc13_O2] THEN
  SUBGOAL_THEN `~(val(v:byte) <= 32)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `?i. i < count /\ ok i /\ MEM ((iana:num->int16) i) ss` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`ok:num->bool`;
      `\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
           sch i = word(pc + data_s2n_ecdsa_sha1)`;
      `sch:num->int64`; `count:num`] S2N_ESGD_FALLBACK_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASM_MESON_TAC[th])
      (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]]);;

(* the tie: for the version 34, the stored scheme (not NULL) is a scheme of *)
(* the preferences, and a function rd of the schemes that gives their       *)
(* algorithm fields agrees with a_alg on the schemes (rd is the read of the *)
(* field at the state after the call)                                       *)
let S2N_ESGD_TIE = prove
 (`!pc (v:byte) (auth:int32) (mode:int32) (ptype:int32) count
    (sch:num->int64) (iana:num->int16) (ok:num->bool) (ss:int16 list)
    (x:int64) (config:int64) (override:int64) (cpolicy:int64) (prefs:int64)
    (rd:int64->int32) (alg:num->int32).
     val v = 34 /\
     s2n_prch_sa_err_gcc13_O2 pc v mode ptype config override cpolicy prefs
       count iana ok ss = NONE /\
     s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana ok ss x /\
     ~(x = word 0) /\
     (~(override = word 0 /\ cpolicy = word 0)
      ==> ~(prefs = word 0)
          ==> !i. i < count ==> ~(sch i = word 0) ==> rd (sch i) = alg i)
     ==> ?i. i < count /\ x = sch i /\ rd x = alg i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0) /\
                ~((prefs:int64) = word 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_prch_sa_err_gcc13_O2 pc v mode ptype config override
       cpolicy prefs count iana ok ss = NONE` THEN
    REWRITE_TAC[s2n_prch_sa_err_gcc13_O2] THEN
    SUBGOAL_THEN `~(val(v:byte) <= 32)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(MP (MP th (ASSUME `~((override:int64) = word 0 /\
                                (cpolicy:int64) = word 0)`))
              (ASSUME `~((prefs:int64) = word 0)`))) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `v:byte`; `auth:int32`; `mode:int32`; `ptype:int32`;
    `count:num`; `sch:num->int64`; `iana:num->int16`; `ok:num->bool`;
    `ss:int16 list`; `x:int64`] S2N_ESGD_STORED_SCHEME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[]);;

(* The K/T block of the antecedent at the stack pointer csp - 96 gives the   *)
(* actual version 34 after the call: its premises are the facts of the       *)
(* success formula for the variables chosen by the postcondition. The        *)
(* lemma has the same variables, in the order of the chain of the block,     *)
(* with the premises as one conjunction.                                     *)
let s2n_esgd_av34_data =
  let spec_all th = let (vs,_) = strip_forall (concl th) in (vs, SPECL vs th)
    in
  let prem = ref [] and vars = ref [] in
  let step th =
    let (vs,th1) = spec_all th in
    let (a,_) = dest_imp (concl th1) in
    prem := !prem @ [a]; vars := !vars @ vs;
    UNDISCH th1 in
  let c1 = step (ASSUME s2n_esgd_kt_c1) in
  let c2 = step (last (CONJUNCTS c1)) in
  let c3 = step (last (CONJUNCTS c2)) in
  let c4 = step (last (CONJUNCTS c3)) in
  let c5 = step (last (CONJUNCTS c4)) in
  let c6 = step (last (CONJUNCTS c5)) in
  let av = find (fun th -> concl th = `val (av0:byte) = 34`) (CONJUNCTS c6) in
  let pc = list_mk_conj !prem in
  let rec extract n th =
    if n = 1 then [th] else CONJUNCT1 th :: extract (n - 1) (CONJUNCT2 th) in
  let ths = extract (length !prem) (ASSUME pc) in
  let th = itlist2 (fun _ pth acc -> PROVE_HYP pth acc) !prem ths av in
  (!vars, pc, GENL !vars (DISCH s2n_esgd_kt_c1 (DISCH pc th)));;

let (s2n_esgd_av34_vars, s2n_esgd_av34_prem, S2N_ESGD_AV34) =
  s2n_esgd_av34_data;;

(* the facts of the postcondition give the version 34 *)
let s2n_esgd_av34_fact asl =
  let kt = s2n_esgd_find_asm asl s2n_esgd_kt_c1 in
  s2n_esgd_detach asl (MP (SPECL s2n_esgd_av34_vars S2N_ESGD_AV34) kt);;

(* the tie for the stored scheme, as an assumption: from the version 34,     *)
(* the choice without error (sa_err = NONE), the stored scheme (sa_stored),  *)
(* which is not NULL, and the fact about the algorithm fields of the schemes *)
let s2n_esgd_tie_rd =
  `\p:int64. read (memory :> bytes32 (word_add p (word 20))) (s:armstate)`;;

let S2N_ESGD_TIE_TAC =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let av = s2n_esgd_av34_fact asl in
    let err = find (fun th -> match concl th with
        Comb(Comb(Const("=",_), l), Const("NONE",_)) ->
          s2n_esgd_head_name l = "s2n_prch_sa_err_gcc13_O2"
      | _ -> false) (map (PURE_REWRITE_RULE[NOT_CLAUSES]) ths) in
    let stored = find (fun th ->
      s2n_esgd_head_name (concl th) = "s2n_prch_sa_stored_gcc13_O2") ths in
    let (_,eargs) = strip_comb (lhs (concl err)) in
    let (_,sargs) = strip_comb (concl stored) in
    let x = el 10 sargs in
    let nz = find (fun th -> concl th = mk_neg(mk_eq(x,`word 0:int64`))) ths in
    let f = find (fun th -> concl th = s2n_esgd_f_leaf) ths in
    let inst = BETA_RULE(SPECL
      [el 0 eargs; el 1 eargs; el 2 sargs; el 2 eargs; el 3 eargs; el 8 eargs;
       el 6 sargs; el 9 eargs; el 10 eargs; el 11 eargs; x; el 4 eargs;
       el 5 eargs; el 6 eargs; el 7 eargs; s2n_esgd_tie_rd;
       `a_alg:num->int32`] S2N_ESGD_TIE) in
    ASSUME_TAC(MP inst (CONJ av (CONJ err (CONJ stored (CONJ nz f))))));;

(* ------------------------------------------------------------------------- *)
(* Tactics for the case analysis of the postcondition.                       *)
(* ------------------------------------------------------------------------- *)

(* the witness of an existential goal, found by matching its first conjunct  *)
(* that mentions the variable against the assumptions                        *)
let S2N_ESGD_WITNESS_TAC =
  W(fun (asl,w) ->
    let (vs,body) = strip_exists w in
    let v = hd vs in
    let conjs = filter (fun c -> free_in v c && not(is_exists c) &&
                                 not(is_cond c)) (conjuncts body) in
    let lcl = subtract (frees body) vs in
    let cands c =
      mapfilter (fun (_,th) ->
        let (_,tm_inst,_) = term_match lcl c (concl th) in
        try rev_assoc v tm_inst with Failure _ -> v) asl in
    let ok wit =
      forall (fun c ->
        let c' = vsubst [wit,v] c in
        exists (fun (_,th) ->
          can (term_match (union (subtract lcl [v]) (frees wit)) c') (concl
            th))
               asl) conjs in
    let wit = find ok (setify (cands (hd conjs))) in
    EXISTS_TAC wit);;

(* split a conditional assumption on its condition *)
let S2N_ESGD_SPLIT_COND =
  W(fun (asl,w) ->
    let (_,cth) = find (fun (_,th) -> is_cond(concl th)) asl in
    let (c,_) = dest_cond (concl cth) in
    ASM_CASES_TAC c THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = concl cth
        then STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME c] th) else NO_TAC);
      FIRST_X_ASSUM(fun th ->
        if concl th = concl cth
        then STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg c)] th)
        else NO_TAC)]);;

(* unfold the sc_post assumption *)
let S2N_ESGD_UNFOLD_SC =
  FIRST_X_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("s2n_prch_sc_post_gcc13_O2",_) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[s2n_prch_sc_post_gcc13_O2] th)
    | _ -> NO_TAC);;

let S2N_ESGD_CASES =
  REPEAT (FIRST [S2N_ESGD_SPLIT_COND; S2N_ESGD_UNFOLD_SC]);;

(* a contradiction between an assumption and its negation *)
let S2N_ESGD_CONTRA =
  FIRST_ASSUM(fun nth -> if is_neg(concl nth) then
    FIRST_ASSUM(fun th -> if concl th = rand(concl nth)
                          then CONTR_TAC(MP (NOT_ELIM nth) th) else NO_TAC)
    else NO_TAC);;

(* the success formula from the assumptions *)
let S2N_ESGD_QS_PROVE =
  REWRITE_TAC[S2N_ESGD_QS] THEN
  REPEAT (FIRST
   [W(fun (asl,w) -> if is_exists w then S2N_ESGD_WITNESS_TAC else NO_TAC);
    W(fun (asl,w) -> if is_conj w then CONJ_TAC else NO_TAC);
    W(fun (asl,w) -> if is_cond w then
        COND_CASES_TAC THEN
        FIRST [ACCEPT_TAC TRUTH; S2N_ESGD_CONTRA; ALL_TAC]
      else NO_TAC)]) THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[])]);;

let S2N_ESGD_LEAF =
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[]);
    W(fun (asl,w) ->
      if is_exists w then
        S2N_ESGD_WITNESS_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    (* the heap, in the two forms *)
    DISJ1_TAC THEN S2N_ESGD_WITNESS_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN S2N_ESGD_WITNESS_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    (* a failure or the success *)
    DISJ1_TAC THEN MATCH_MP_TAC S2N_ESGD_W0_NEG THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN TRY S2N_ESGD_TIE_TAC THEN S2N_ESGD_QS_PROVE];;

let S2N_ESGD_POSTCONV_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ESGD_Q] THEN STRIP_TAC THEN
  S2N_ESGD_CASES THEN REPEAT S2N_ESGD_LEAF;;

let S2N_ESGD_POSTCONV = prove(s2n_esgd_postconv_stmt, S2N_ESGD_POSTCONV_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem of the callee at the stack pointer csp - 96.                  *)
(*                                                                           *)
(* Its instance (the variables of the statement, with returnaddress ra and   *)
(* the stack pointer csp - 96), the pieces of its precondition,              *)
(* postcondition and frame.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_inst_args =
  map (fun v -> let n = fst(dest_var v) in
         if n = "stackpointer" then s2n_esgd_sp_chr
         else if n = "returnaddress" then `ra:int64`
         else v) s2n_esgd_vars;;

let s2n_esgd_inst_th =
  CONV_RULE(DEPTH_CONV(REWR_CONV s2n_esgd_norm96))
   (SPECL s2n_esgd_inst_args
     S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let (s2n_esgd_i_ante, s2n_esgd_i_ens) = dest_imp(concl s2n_esgd_inst_th);;

let (s2n_esgd_i_pre, s2n_esgd_i_post, s2n_esgd_i_frame) =
  match strip_comb s2n_esgd_i_ens with
    (_,[_;p;q;c]) -> (p,q,c) | _ -> failwith "s2n_esgd_i_ens";;

let S2N_ESGD_CONTAINED_SEC8 = prove
 (`!a:int64 k n. n <= k ==> contained (a,n) (a,k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64; WORD_SUB_REFL; VAL_WORD_0] THEN
  ASM_ARITH_TAC);;

let S2N_ESGD_NOV_SEC_XA = prove
 (`!regions align heap_repr live alloc free (h:H) s (sec:int64) (xa:int64)
    (xl:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     (~(sec = word 0) ==> MEM (sec,s2n_crypto_parameters_size) (live h)) /\
     ~(sec = word 0) /\
     ALL (nonoverlapping (xa,xl)) regions
     ==> nonoverlapping (sec,8) (xa,xl)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MEM (sec:int64,s2n_crypto_parameters_size) (live (h:H))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(sec:int64,s2n_crypto_parameters_size)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN EXISTS_TAC
    `regions:(int64#num)list` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `EX (contained (sec:int64,s2n_crypto_parameters_size)) regions`
    THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  EXISTS_TAC `sec:int64` THEN EXISTS_TAC `s2n_crypto_parameters_size:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ESGD_CONTAINED_SEC8 THEN
  ARITH_TAC);;

let S2N_ESGD_ARITH3 = prove
 (`!u m1 m2 m3 n.
     0 < n /\ m1 + m2 + m3 < 2 EXP 64 /\ u < 2 EXP 64 /\
     n <= u /\ u + m1 <= 2 EXP 64 /\
     n <= (u + m1) MOD 2 EXP 64 /\
     (u + m1) MOD 2 EXP 64 + m2 <= 2 EXP 64 /\
     n <= (u + (m1 + m2)) MOD 2 EXP 64 /\
     (u + (m1 + m2)) MOD 2 EXP 64 + m3 <= 2 EXP 64
     ==> u + (m1 + m2 + m3) <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u + m1 < 2 EXP 64` ASSUME_TAC THENL
   [ASM_CASES_TAC `u + m1 = 2 EXP 64` THENL
     [UNDISCH_TAC `n <= (u + m1) MOD 2 EXP 64` THEN
      ASM_REWRITE_TAC[MOD_REFL; EXP_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `(u + m1) MOD 2 EXP 64 = u + m1` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `u + (m1 + m2) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_CASES_TAC `u + (m1 + m2) = 2 EXP 64` THENL
     [UNDISCH_TAC `n <= (u + (m1 + m2)) MOD 2 EXP 64` THEN
      ASM_REWRITE_TAC[MOD_REFL; EXP_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `(u + (m1 + m2)) MOD 2 EXP 64 = u + (m1 + m2)` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_ESGD_VAL_ADD_SUB = prove
 (`!(b:int64) (a:int64) m. m < 2 EXP 64
     ==> val(word_sub (word_add b (word m)) a) =
         (val(word_sub b a) + m) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (b:int64) (word m)) (a:int64) =
                         word_add (word_sub b a) (word m)`] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let S2N_ESGD_WIN3 = prove
 (`!(b:int64) m1 m2 m3 (a:int64) n.
     0 < m1 /\ 0 < m2 /\ 0 < m3 /\ m1 + m2 + m3 < 2 EXP 64 /\
     nonoverlapping (b,m1) (a,n) /\
     nonoverlapping (word_add b (word m1),m2) (a,n) /\
     nonoverlapping (word_add b (word (m1 + m2)),m3) (a,n)
     ==> nonoverlapping (b,m1 + m2 + m3) (a,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_QFREE; DIMINDEX_64]) THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `0 < n`; ASSUME `0 < m1`;
                              ASSUME `0 < m2`; ASSUME `0 < m3`]) THEN
  MP_TAC(SPECL [`b:int64`; `a:int64`; `m1:num`] S2N_ESGD_VAL_ADD_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`b:int64`; `a:int64`; `m1 + m2:num`] S2N_ESGD_VAL_ADD_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `word_sub b a:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`val(word_sub b a:int64)`; `m1:num`; `m2:num`; `m3:num`;
                `n:num`] S2N_ESGD_ARITH3) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas for the discharge.                                         *)
(* ------------------------------------------------------------------------- *)

(* a theorem about states whose precondition has a pure consequence: if the  *)
(* consequence fails the precondition is unsatisfiable *)
let S2N_ESGD_ENSURES_PURE = prove
 (`!(step:A->A->bool) (pre:A->bool) (post:A->bool)
        (frame:A->A->bool) (pure:bool).
        (!s. pre s ==> pure) /\ (pure ==> ensures step pre post frame)
        ==> ensures step pre post frame`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `pure:bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

(* the keep tactic for a frame: the goal is !s s'. FR s s' ==> read c s' =
   read c s, where c is a register, or a range of memory apart from the
   regions that the frame names                                           *)
let S2N_ESGD_KEEP_FRAME_TAC : tactic =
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
    (match cs with
       Comb(Comb(Const("MAP",_),_),regions) ->
         (* the regions of the allocator *)
         (match c with
            Comb(Comb(Const(":>",_),Const("memory",_)),
                 Comb(Const("bytes",_),p)) ->
              let (a,k) = dest_pair p in
              (MATCH_MP_TAC(ISPECL [a;k;regions;s;s']
                (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
               CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                               FIRST_ASSUM ACCEPT_TAC])
            | _ ->
              (MATCH_MP_TAC(ISPECL [c;regions;s;s']
                (CONJUNCT1 MAYCHANGE_REGIONS_PRESERVES)) THEN
               CONJ_TAC THENL [ORTHOGONAL_COMPONENTS_TAC;
                               FIRST_ASSUM ACCEPT_TAC])) (asl,w)
     | _ ->
       let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT
         in
       let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
         REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC)
           in
       ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w)) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

(* ------------------------------------------------------------------------- *)
(* J is kept by the frame of the theorem of the callee.                      *)
(*                                                                           *)
(* The pieces of the stack window of the callee, and the keep lemma for the  *)
(* frame of its theorem: a range that is apart from every region of that     *)
(* frame is read the same after the call (S2N_ESGD_FRAME_KEEP; the contents  *)
(* of the configuration block and of the data segment, J, are kept this      *)
(* way).                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_WN1 = prove
 (`word_add (word_sub (x:int64) (word 65760)) (word 65760) = x`,
  CONV_TAC WORD_RULE);;

let S2N_ESGD_WN2 = prove
 (`word_add (word_sub (x:int64) (word 65760)) (word 65824) =
   word_add x (word 64)`, CONV_TAC WORD_RULE);;

let S2N_ESGD_WIN3_STACK = prove
 (`!(sp:int64) (x:int64#num).
     nonoverlapping (word_sub sp (word 65760),65760) x /\
     nonoverlapping (sp,64) x /\
     nonoverlapping (word_add sp (word 64),32) x
     ==> nonoverlapping (word_sub sp (word 65760),65856) x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word 65760)`; `65760`; `64`; `32`;
                `p1:int64`; `p2:num`] S2N_ESGD_WIN3) THEN
  REWRITE_TAC[S2N_ESGD_WN1; ARITH_RULE `65760 + 64 = 65824`; S2N_ESGD_WN2] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[ARITH_RULE `65760 + 64 + 32 = 65856`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the keep lemma for the frame of the theorem of the callee *)
let s2n_esgd_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_esgd_nov_tm = `nonoverlapping:(int64#num)->(int64#num)->bool`;;

let s2n_esgd_keep_stmt =
  let frame = vsubst [s2n_esgd_sp_chr, s2n_esgd_spv] s2n_esgd_frame in
  let regs = s2n_esgd_frame_regions frame in
  let a = `a:int64` and n = `n:num` in
  let nov = list_mk_conj
    (map (fun (w,m) ->
      mk_comb(mk_comb(s2n_esgd_nov_tm,mk_pair(a,n)),mk_pair(w,m)))
         regs @
     [`ALL (nonoverlapping (a:int64,n:num)) (regions:(int64#num)list)`]) in
  let s = `s:armstate` and s' = `s':armstate` in
  let body = mk_forall(s, mk_forall(s', mk_imp(list_mk_comb(frame,[s;s']),
    `read (memory :> bytes(a:int64,n:num)) s' =
     read (memory :> bytes(a,n)) s`))) in
  list_mk_forall([a;n], mk_imp(nov, body));;

let S2N_ESGD_FRAME_KEEP =
  prove(s2n_esgd_keep_stmt,
        REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_ESGD_KEEP_FRAME_TAC);;

(* the first step: the frame of the theorem of the callee is inside the frame
   of the goal *)
let s2n_esgd_ws1 = prove
 (`word_sub (word_sub (csp:int64) (word 96)) (word 65760) =
   word_sub csp (word 65856)`, CONV_TAC WORD_RULE);;

let s2n_esgd_i_frame' = rhs(concl(REWRITE_CONV[s2n_esgd_ws1]
  s2n_esgd_i_frame));;

(* ------------------------------------------------------------------------- *)
(* The frame of the callee's theorem inside the frame of the contract.       *)
(*                                                                           *)
(* The idempotence of a frame (C ,, C = C) for frames whose memory           *)
(* components are not plain byte ranges, as the frame tactics of the         *)
(* allocator interface need it to show that the frame of the contract        *)
(* subsumes that of the theorem (a copy of the rule of the allocator files,  *)
(* for frames with regions of the allocator).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_FRAME_SPLIT_CONV =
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

let S2N_ESGD_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ESGD_FRAME_SPLIT_CONV tm in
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

(* ------------------------------------------------------------------------- *)
(* Lemmas of the parts about reads: the bytes of a word of the connection,   *)
(* lists of regions and the live blocks of the allocator.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_VAL_BYTES = prove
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

let S2N_ESGD_ALL_LIST_OF_SEQ = prove
 (`!(P:A->bool) f n. ALL P (list_of_seq f n) <=> (!i. i < n ==> P (f i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN
  ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = n` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]]]);;

let S2N_ESGD_LIVE_REGIONS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s b.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM b (live h)
     ==> EX (contained b) regions`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun am ->
    if (match fst(strip_comb(concl am)) with Const("allocator_model",_) -> true
      | _ -> false) then
      MP_TAC(SPECL [`h:H`; `s:armstate`]
                   (el 0 (CONJUNCTS(REWRITE_RULE[allocator_model] am))))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The schemes of the preferences keep their contents through the call.      *)
(*                                                                           *)
(* The success formula ties the field at offset 20 of the stored scheme to   *)
(* the field a_alg i that the precondition reads at the scheme a_sch i. The  *)
(* call keeps the regions that it only reads through pointers (the regions   *)
(* of S2N_CHV2_READSET, which S2N_CHV2_FOREIGN describes): a region of the   *)
(* image or of the first page is apart from the frame of the call, and a     *)
(* region in a live block of the application is kept by the postcondition    *)
(* (S2N_CHV2_KEPT, but for the 8 bytes at sec, which the region avoids).     *)
(* ------------------------------------------------------------------------- *)

(* the contents of a region inside a kept region are kept *)
let S2N_ESGD_SUB_KEEP = prove
 (`!(a:int64) m (b:int64) n (s:armstate) (s':armstate).
     n < 2 EXP 64 /\ contained (a,m) (b,n) /\
     read (memory :> bytes(b,n)) s' = read (memory :> bytes(b,n)) s
     ==> read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `b:int64`; `m:num`; `n:num`]
    (INST_TYPE [`:64`,`:N`] CONTAINED_BYTES_AS_SUBCOMPONENT)) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num,num)component` ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let S2N_ESGD_VAL_SUB8 = prove
 (`!d:int64. 8 <= val d ==> val(word_sub d (word 8)) = val d - 8`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word 8:int64) = 8` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* a region of the block (sec,k) that avoids its first 8 bytes is in the     *)
(* rest of the block                                                         *)
let S2N_ESGD_CONT_SEC8 = prove
 (`!(a:int64) n (sec:int64) k.
     contained (a,n) (sec,k) /\ nonoverlapping (a,n) (sec,8) /\
     k < 2 EXP 64
     ==> contained (a,n) (word_add sec (word 8),k - 8)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[CONTAINED_TRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[CONTAINED_QFREE; NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN `0 < n` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `0 < 8`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (a:int64) (word_add sec (word 8)) =
                word_sub (word_sub a sec) (word 8)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(SPEC `word_sub (a:int64) sec` S2N_ESGD_VAL_SUB8) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

(* the bytes of the block (sec,k) after its first 8: S2N_CHV2_KEPT at the    *)
(* state s' and the contents cont of the block at the state s                *)
let S2N_ESGD_SEC_KEEP = prove
 (`!(sec:int64) k (cont:int64#num->num) (s:armstate) (s':armstate).
     read (memory :> bytes(sec,k)) s = cont (sec,k) /\
     read (memory :> bytes(word_add sec (word 8),k - 8)) s' =
     cont (sec,k) DIV 2 EXP 64
     ==> read (memory :> bytes(word_add sec (word 8),k - 8)) s' =
         read (memory :> bytes(word_add sec (word 8),k - 8)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sec:int64`; `k:num`; `8`; `read memory (s:armstate)`]
    (INST_TYPE [`:64`,`:N`] READ_BYTES_DIV)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* a live block is not larger than the address space *)
let S2N_ESGD_BLOCK_BOUND = prove
 (`!(regions:(int64#num)list) (b:int64#num).
     EX (contained b) regions /\ ALL (\(a,n). val a + n < 2 EXP 64) regions
     ==> SND b < 2 EXP 64`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN
  SPEC_TAC(`regions:(int64#num)list`,`regions:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL; SND] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    UNDISCH_TAC `contained (p:int64,n) (a:int64,m)` THEN
    REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
    SUBGOAL_THEN `0 < n` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `m < 2 EXP 64` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let s2n_esgd_head_is nm th =
  match fst(strip_comb(concl th)) with Const(n,_) -> n = nm | _ -> false;;

(* a region that the call only reads through pointers is read the same after *)
(* the call: the image, the first page and the data segment are kept, and so *)
(* are the live blocks of the application but for the 8 bytes at sec         *)
let S2N_ESGD_FOREIGN_KEEP = prove
 (`!pc (blocks:(int64#num)list) (sec:int64)
    (cont:int64#num->num) (lh:(int64#num)list) (ra:int64) (rn:num)
    (s:armstate) (s':armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk) lh /\
     (!b. MEM b blocks ==> MEM b lh /\ SND b < 2 EXP 64) /\
     S2N_CHV2_KEPT blocks cont sec s' /\
     S2N_CHV2_FOREIGN pc blocks sec (ra,rn) /\
     read (memory :> bytes(word 0,4096)) s' =
     read (memory :> bytes(word 0,4096)) s /\
     read (memory :> bytes(word pc,libs2n_size)) s' =
     read (memory :> bytes(word pc,libs2n_size)) s /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s' =
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s
     ==> read (memory :> bytes(ra,rn)) s' = read (memory :> bytes(ra,rn)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if s2n_esgd_head_is "S2N_CHV2_FOREIGN" th
    then REPEAT_TCL STRIP_THM_THEN ASSUME_TAC
           (REWRITE_RULE[S2N_CHV2_FOREIGN; EX] th) else NO_TAC) THENL
   [MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `word 0:int64` THEN EXISTS_TAC `4096` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `word pc:int64` THEN EXISTS_TAC `libs2n_size:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `word(pc + libs2n_data):int64` THEN
    EXISTS_TAC `libs2n_data_size:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if s2n_esgd_head_is "EX" th
    then MP_TAC(REWRITE_RULE[GSYM EX_MEM; EXISTS_PAIR_THM] th)
    else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `bp:int64` (X_CHOOSE_THEN `bk:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM (bp:int64,bk:num) lh /\ bk < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(bp:int64,bk:num)` o
      check (fun th -> is_forall(concl th) &&
         type_of(fst(dest_forall(concl th))) = `:int64#num`)) THEN
    ASM_REWRITE_TAC[SND]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(bp:int64,bk:num)) s = cont (bp,bk)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> s2n_esgd_head_is "ALL" th)) THEN
    DISCH_THEN(MP_TAC o SPEC `(bp:int64,bk:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[S2N_CHV2_KEPT] o
    check (s2n_esgd_head_is "S2N_CHV2_KEPT")) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `bp:int64 = sec` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `bk:num` o
      check (fun th -> is_forall (concl th) &&
        (let (v,_) = dest_forall (concl th) in type_of v = `:num`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes(word_add sec (word 8),bk - 8))
                    (s':armstate) =
                  read (memory :> bytes(word_add sec (word 8),bk - 8))
                    (s:armstate)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`sec:int64`; `bk:num`; `cont:int64#num->num`;
                    `s:armstate`; `s':armstate`] S2N_ESGD_SEC_KEEP) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `word_add (sec:int64) (word 8)` THEN
    EXISTS_TAC `bk - 8` THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_ESGD_CONT_SEC8 THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> s2n_esgd_head_is "ALL" th &&
        can (find_term (fun t -> t = `s':armstate`)) (concl th))) THEN
    DISCH_THEN(MP_TAC o SPEC `(bp:int64,bk:num)`) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `bp:int64` THEN EXISTS_TAC `bk:num` THEN
    ASM_REWRITE_TAC[]]);;

(* the regions of the schemes of the preferences are foreign regions *)
let S2N_ESGD_SCH_FOREIGN = prove
 (`!pc (blocks:(int64#num)list) (sec:int64) (mp:(int64#num)list)
    (pol:int64) (psk:int64) (ocs:int64) (gp:int64) (ids:int64) (cnt:byte)
    (override:int64) (cpolicy:int64) (a_prefs:int64) (a_sarr:int64)
    (a_sch:num->int64) (a_curve:num->int64) (a_count:num) (dc:num->int64)
    (a_ch:num->int64) (a_hd:num->int64).
     ALL (S2N_CHV2_FOREIGN pc blocks sec)
       (S2N_CHV2_READSET override cpolicy pol a_prefs a_count a_sarr a_sch
          a_curve dc a_ch a_hd psk ocs mp gp cnt ids) /\
     ~(override = word 0 /\ cpolicy = word 0) /\ ~(a_prefs = word 0)
     ==> !i. i < a_count ==> ~(a_sch i = word 0)
             ==> S2N_CHV2_FOREIGN pc blocks sec (a_sch i,56)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (s2n_esgd_head_is "ALL")) THEN
  ASM_REWRITE_TAC[S2N_CHV2_READSET; ALL_APPEND; ALL;
                  S2N_ESGD_ALL_LIST_OF_SEQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th1 = MP (SPEC `i:num` th) (ASSUME `i < a_count`) in
    ACCEPT_TAC (REWRITE_RULE[S2N_CHV2_BLK;
                  ASSUME `~((a_sch:num->int64) i = word 0)`] th1)));;

let S2N_ESGD_CONT20 = prove
 (`!p:int64. contained (word_add p (word 20),4) (p,56)`,
  GEN_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (p:int64) (word 20)) p = word 20`;
              VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESGD_B32_KEEP = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_ESGD_VAL_BYTES] THEN ASM_REWRITE_TAC[]);;

(* the algorithm fields of the schemes of the preferences, as the            *)
(* precondition has them at the state s, are the same at the state s'        *)
let S2N_ESGD_F_REL = prove
 (`!pc (blocks:(int64#num)list) (sec:int64)
    (cont:int64#num->num) (lh:(int64#num)list) (mp:(int64#num)list)
    (pol:int64) (psk:int64) (ocs:int64) (gp:int64) (ids:int64) (cnt:byte)
    (override:int64) (cpolicy:int64) (a_prefs:int64) (a_sarr:int64)
    (a_sch:num->int64) (a_curve:num->int64) (a_count:num) (dc:num->int64)
    (a_ch:num->int64) (a_hd:num->int64) (a_alg:num->int32)
    (s:armstate) (s':armstate).
     ALL (S2N_CHV2_FOREIGN pc blocks sec)
       (S2N_CHV2_READSET override cpolicy pol a_prefs a_count a_sarr a_sch
          a_curve dc a_ch a_hd psk ocs mp gp cnt ids) /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) lh /\
     (!b. MEM b blocks ==> MEM b lh /\ SND b < 2 EXP 64) /\
     S2N_CHV2_KEPT blocks cont sec s' /\
     read (memory :> bytes(word 0,4096)) s' =
     read (memory :> bytes(word 0,4096)) s /\
     read (memory :> bytes(word pc,libs2n_size)) s' =
     read (memory :> bytes(word pc,libs2n_size)) s /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s' =
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s /\
     (~(override = word 0 /\ cpolicy = word 0)
      ==> ~(a_prefs = word 0)
          ==> !i. i < a_count ==> ~(a_sch i = word 0)
                  ==> read (memory :> bytes32 (word_add (a_sch i) (word 20)))
                        s = a_alg i)
     ==> (~(override = word 0 /\ cpolicy = word 0)
          ==> ~(a_prefs = word 0)
              ==> !i. i < a_count ==> ~(a_sch i = word 0)
                      ==> read (memory :> bytes32 (word_add (a_sch i)
                            (word 20))) s' = a_alg i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add ((a_sch:num->int64) i)
                  (word 20))) (s':armstate) =
                read (memory :> bytes32 (word_add (a_sch i) (word 20)))
                  (s:armstate)` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_B32_KEEP THEN
    MATCH_MP_TAC S2N_ESGD_SUB_KEEP THEN
    EXISTS_TAC `(a_sch:num->int64) i` THEN EXISTS_TAC `56` THEN
    REWRITE_TAC[S2N_ESGD_CONT20] THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
                  `cont:int64#num->num`; `lh:(int64#num)list`;
                  `(a_sch:num->int64) i`; `56`; `s:armstate`; `s':armstate`]
      S2N_ESGD_FOREIGN_KEEP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(SPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
        `mp:(int64#num)list`; `pol:int64`; `psk:int64`; `ocs:int64`;
        `gp:int64`; `ids:int64`; `cnt:byte`; `override:int64`;
        `cpolicy:int64`; `a_prefs:int64`; `a_sarr:int64`;
        `a_sch:num->int64`; `a_curve:num->int64`; `a_count:num`;
        `dc:num->int64`; `a_ch:num->int64`; `a_hd:num->int64`]
        S2N_ESGD_SCH_FOREIGN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_neg(fst(dest_imp(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]);;

(* a theorem about a computation keeps a fact about the final state that     *)
(* follows from the initial state, the final state of the postcondition and  *)
(* the frame: the postcondition gets the fact as a conjunct                  *)
let S2N_ESGD_ENSURES_POST_REL = prove
 (`!(step:A->A->bool) (P:A->bool) (Q:A->bool) (G:A->bool) (C:A->A->bool).
     (!s s'. P s /\ Q s' /\ C s s' ==> G s') /\ ensures step P Q C
     ==> ensures step P (\s. Q s /\ G s) C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`step:A->A->bool`; `\s':A. Q s' /\ (C:A->A->bool) s s'`;
                 `\s':A. (Q s' /\ G s') /\ (C:A->A->bool) s s'`]
    EVENTUALLY_MONO) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s':A` THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:A`; `s':A`]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* C1: the steps.                                                            *)
(*                                                                           *)
(* J carried through the call, the precondition of the contract gives that   *)
(* of the theorem (the unfolded AP and the stack facts), and the             *)
(* postcondition of the theorem gives the registers and Q of the result.     *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_s = `s:armstate` and s2n_esgd_s' = `s':armstate`;;

let s2n_esgd_keptj_tm =
  mk_forall(s2n_esgd_s, mk_forall(s2n_esgd_s',
    mk_imp(mk_conj(s2n_esgd_j, list_mk_comb(s2n_esgd_i_frame,
                                           [s2n_esgd_s; s2n_esgd_s'])),
           vsubst [s2n_esgd_s', s2n_esgd_s] s2n_esgd_j)));;

let S2N_ESGD_NOVA =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(ACCEPT_TAC o ONCE_REWRITE_RULE[NONOVERLAPPING_SYM])];;

let S2N_ESGD_FRAME_NOV_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         MATCH_MP_TAC S2N_ESGD_WIN3_STACK THEN REPEAT CONJ_TAC THEN
         S2N_ESGD_NOVA;
         S2N_ESGD_NOVA;
         FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_KEEP_ONE a n =
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                          mk_comb(mk_comb(
                            `(:>):(armstate,int64->byte)component->
                             (int64->byte,num)component->
                             (armstate,num)component`,
                            `memory:(armstate,int64->byte)component`),
                                  mk_comb(`bytes:int64#num->
                          (int64->byte,num)component`, mk_pair(a,n)))),
                   `s':armstate`),
          mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                          mk_comb(mk_comb(
                            `(:>):(armstate,int64->byte)component->
                             (int64->byte,num)component->
                             (armstate,num)component`,
                            `memory:(armstate,int64->byte)component`),
                                  mk_comb(`bytes:int64#num->
                          (int64->byte,num)component`, mk_pair(a,n)))),
                   `s:armstate`)))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [a;n] S2N_ESGD_FRAME_KEEP) THEN
    ANTS_TAC THENL [S2N_ESGD_FRAME_NOV_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(SPECL [`s:armstate`;`s':armstate`] th)
      THEN
                         FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC];;

let S2N_ESGD_KEPT_J_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  S2N_ESGD_KEEP_ONE `xa:int64` `xl:num` THEN
  S2N_ESGD_KEEP_ONE `word(pc + libs2n_data):int64` `libs2n_data_size:num` THEN
  ASM_REWRITE_TAC[];;

(* expand the lists that are explicit among the assumptions *)
let S2N_ESGD_EXPAND_EXPLICIT =
  W(fun (asl,w) ->
    let is_expl t =
      match strip_comb t with
        (Const("ALL",_),[_;l]) -> can dest_list l
      | (Const("ALLPAIRS",_),[_;l;_]) -> can dest_list l
      | _ -> false in
    let alls = filter (fun (_,th) -> is_expl (concl th)) asl in
    MAP_EVERY (fun (_,th) ->
      let th' = REWRITE_RULE[ALL; ALLPAIRS; S2N_CHV2_ES_APART] th in
      MAP_EVERY ASSUME_TAC (CONJUNCTS th')) alls);;

let (s2n_esgd_isv, s2n_esgd_ipre_b) = dest_abs s2n_esgd_i_pre;;

let (_, s2n_esgd_ipost_b) = dest_abs s2n_esgd_i_post;;

let s2n_esgd_j_s = vsubst [s2n_esgd_isv, `s:armstate`] s2n_esgd_j;;

let s2n_esgd_pre_j = mk_abs(s2n_esgd_isv, mk_conj(s2n_esgd_ipre_b,
  s2n_esgd_j_s));;

let s2n_esgd_post_j = mk_abs(s2n_esgd_isv, mk_conj(s2n_esgd_ipost_b,
  s2n_esgd_j_s));;

let s2n_esgd_jabs = mk_abs(s2n_esgd_isv, s2n_esgd_j_s);;

(* ------------------------------------------------------------------------- *)
(* The algorithm fields of the schemes at the state after the call.          *)
(*                                                                           *)
(* The tie of the abstraction of the field of the stored scheme needs that   *)
(* the schemes of the preferences keep their algorithm fields through the   *)
(* call (a fact of the precondition at the entry state s, F). The relation   *)
(* of the entry state s, the state s' after the call and the frame of the    *)
(* theorem gives F at s' (S2N_ESGD_F_REL): the image, the first page and the *)
(* data segment are kept by the frame (the three keep equations), and the    *)
(* live blocks of the application by the postcondition (S2N_CHV2_KEPT).      *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_f_abs = mk_abs(s2n_esgd_isv, s2n_esgd_f_leaf);;

let s2n_esgd_post_jf = mk_abs(s2n_esgd_isv,
  mk_conj(mk_conj(s2n_esgd_ipost_b, s2n_esgd_j_s), s2n_esgd_f_leaf));;

let s2n_esgd_post_rel =
  BETA_RULE(ISPECL [`arm:armstate->armstate->bool`; s2n_esgd_pre_j;
    s2n_esgd_post_j; s2n_esgd_f_abs; s2n_esgd_i_frame]
    S2N_ESGD_ENSURES_POST_REL);;

(* !s s'. (pre s /\ J s) /\ (post s' /\ J s') /\ frame s s' ==> F s' *)
let s2n_esgd_frel_tm = lhand(lhand(concl s2n_esgd_post_rel));;

(* the arguments of S2N_ESGD_F_REL, from the leaf of the antecedent with the *)
(* foreign regions and the arguments of its read set, and from the leaf of   *)
(* the precondition with the contents of the live blocks                     *)
let s2n_esgd_var nm = find (fun v -> fst(dest_var v) = nm) s2n_esgd_vars;;

let s2n_esgd_live_leaf =
  find (fun c -> match strip_comb c with
      (Const("ALL",_),[f;_]) ->
        is_abs f && fst(dest_var(bndvar f)) = "blk"
    | _ -> false) s2n_esgd_pre_mem;;

let s2n_esgd_foreign_leaf =
  find (fun c -> match strip_comb c with
      (Const("ALL",_),[f;_]) -> s2n_esgd_head_name f = "S2N_CHV2_FOREIGN"
    | _ -> false) s2n_esgd_ap_leaves;;

let s2n_esgd_frel_args =
  let args = snd(strip_comb s2n_esgd_foreign_leaf) in
  let fa = snd(strip_comb(el 0 args)) and ra = snd(strip_comb(el 1 args)) in
  let r k = el k ra in
  [el 0 fa; el 1 fa; el 2 fa; s2n_esgd_var "cont"; rand s2n_esgd_live_leaf;
   r 13; r 2; r 11; r 12; r 14; r 16; r 15; r 0; r 1; r 3; r 5; r 6; r 7;
   r 4; r 8; r 9; r 10; s2n_esgd_var "a_alg"];;

(* the live blocks of the application are live blocks, of a size below the  *)
(* address space                                                             *)
let S2N_ESGD_BLOCK_FACTS =
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> MEM b (live (h:H)) /\ SND b < 2 EXP 64` ASSUME_TAC THENL
   [X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM (b:int64#num) (live (h:H))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        let th1 = MP (SPEC `b:int64#num` th)
                     (ASSUME `MEM (b:int64#num) (blocks:(int64#num)list)`) in
        ACCEPT_TAC(CONJUNCT1 th1));
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_ESGD_BLOCK_BOUND THEN
      EXISTS_TAC `regions:(int64#num)list` THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`;
                      `alloc:H->num->int64#H`; `free:H->int64->H`;
                      `h:H`; `s:armstate`; `b:int64#num`]
                     S2N_ESGD_LIVE_REGIONS) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN DISCH_THEN ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

(* the instance of S2N_ESGD_F_REL at the states s and s' *)
let S2N_ESGD_F_REL_APPLY =
  MP_TAC(SPECL (s2n_esgd_frel_args @ [`s:armstate`; `s':armstate`])
               S2N_ESGD_F_REL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC;;

(* the relation: the facts of the states s and s' and of the frame give F at *)
(* s' *)
let S2N_ESGD_F_REL_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  S2N_ESGD_KEEP_ONE `word 0:int64` `4096` THEN
  S2N_ESGD_KEEP_ONE `word pc:int64` `libs2n_size:num` THEN
  S2N_ESGD_KEEP_ONE `word(pc + libs2n_data):int64`
    `libs2n_data_size:num` THEN
  S2N_ESGD_BLOCK_FACTS THEN S2N_ESGD_F_REL_APPLY;;

let S2N_ESGD_AP_TAC =
  REWRITE_TAC[S2N_ESGD_AP] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESGD_PRE_IMP =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN REWRITE_TAC[S2N_ESGD_P] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESGD_POST_IMP =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    ASSUME_TAC) THEN
  MP_TAC(SPECL s2n_esgd_pc_vars S2N_ESGD_POSTCONV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC ORELSE S2N_ESGD_AP_TAC;
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESGD_C1_FINISH =
  FIRST_ASSUM(fun kept_th ->
    if concl kept_th <> s2n_esgd_keptj_tm then NO_TAC else
    FIRST_ASSUM(fun inst_th ->
      if concl inst_th <> s2n_esgd_i_ens then NO_TAC else
      FIRST_ASSUM(fun rel_th ->
        if concl rel_th <> s2n_esgd_frel_tm then NO_TAC else
        let lem = BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
          s2n_esgd_i_pre; s2n_esgd_i_post; s2n_esgd_i_frame; s2n_esgd_jabs]
          ENSURES_FRAME_INVARIANT) in
        let thJ = MP lem (CONJ kept_th inst_th) in
        let thJF = MP s2n_esgd_post_rel (CONJ rel_th thJ) in
        ASSUME_TAC(REWRITE_RULE[s2n_esgd_ws1] thJF)))) THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_esgd_i_frame' THEN
  CONJ_TAC THENL
   [W(fun (asl,w) ->
      ALLOC_SUBSUMED_TAC (S2N_ESGD_FRAME_IDEMPOT_RULE (rand w)));
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  EXISTS_TAC s2n_esgd_pre_j THEN EXISTS_TAC s2n_esgd_post_jf THEN
  CONJ_TAC THENL
   [S2N_ESGD_PRE_IMP;
    CONJ_TAC THENL [S2N_ESGD_POST_IMP; FIRST_ASSUM ACCEPT_TAC]];;

(* ------------------------------------------------------------------------- *)
(* C1: the contract.                                                         *)
(*                                                                           *)
(* The theorem of the callee at csp - 96 is applied to the state of the      *)
(* contract (its antecedent comes from the unfolded AP and W). The frame of  *)
(* the theorem is inside that of the contract (the regions of the window     *)
(* below csp, the connection, the 8 bytes at sec, the TLS block, AWS-LC's    *)
(* region and the regions of the allocator), the registers x19, x20 and x29  *)
(* and the stack pointer are preserved, and J is carried through the call by *)
(* the keep lemma of the frame; the postcondition gives Q of the result      *)
(* (S2N_ESGD_POSTCONV).                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_nov = `nonoverlapping (sec:int64,8) (xa:int64,xl:num)`;;

let s2n_esgd_nov_pg = `nonoverlapping (sec:int64,8) (word 0:int64,4096)`;;

let s2n_esgd_pure = list_mk_conj [s2n_esgd_ap_tm; s2n_esgd_nov;
  s2n_esgd_nov_pg];;

let S2N_ESGD_UNFOLD_ASM c def =
  FIRST_ASSUM(fun th ->
    if fst(strip_comb(concl th)) = c
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[def] th))
    else NO_TAC);;

let S2N_ESGD_C1_PURE_TAC =
  MATCH_MP_TAC S2N_ESGD_ENSURES_PURE THEN EXISTS_TAC s2n_esgd_pure THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN REWRITE_TAC[S2N_ESGD_P] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`;
                      `alloc:H->num->int64#H`; `free:H->int64->H`;
                      `h:H`; `s:armstate`; `sec:int64`; `xa:int64`;
                      `xl:num`]
                     S2N_ESGD_NOV_SEC_XA) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`;
                      `alloc:H->num->int64#H`; `free:H->int64->H`;
                      `h:H`; `s:armstate`; `sec:int64`; `word 0:int64`;
                      `4096`]
                     S2N_ESGD_NOV_SEC_XA) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN
    S2N_ESGD_UNFOLD_ASM s2n_esgd_c_w S2N_ESGD_W];;

let S2N_ESGD_ANTE_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         CONV_TAC s2n_esgd_flat_conv THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_C1_PREFIX =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  REWRITE_TAC[S2N_CHV2_ES_CHR_CONTRACT;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MAP_EVERY X_GEN_TAC [`ra:int64`; `csp:int64`] THEN STRIP_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_ESGD_C1_PURE_TAC THEN
  MP_TAC s2n_esgd_inst_th THEN ANTS_TAC THENL [S2N_ESGD_ANTE_TAC; ALL_TAC];;

let S2N_ESGD_C1_TAC =
  S2N_ESGD_C1_PREFIX THEN
  S2N_ESGD_EXPAND_EXPLICIT THEN DISCH_TAC THEN
  SUBGOAL_THEN s2n_esgd_keptj_tm ASSUME_TAC THENL
   [S2N_ESGD_KEPT_J_TAC; ALL_TAC] THEN
  SUBGOAL_THEN s2n_esgd_frel_tm ASSUME_TAC THENL
   [S2N_ESGD_F_REL_TAC; ALL_TAC] THEN
  S2N_ESGD_C1_FINISH;;

let S2N_ESGD_C1 = prove(s2n_esgd_part_stmt (el 0 s2n_esgd_parts),
  S2N_ESGD_C1_TAC);;

(* ------------------------------------------------------------------------- *)
(* C6: Q r s and ~bit 31 r give QC r cc, QK r s and the atoms.               *)
(*                                                                           *)
(* The success formula is proved by a tree prover from the unfolded facts of *)
(* Q r s; the witnesses of its existentials are found by matching their      *)
(* first conjunct against the assumptions. The reads of the connection       *)
(* become fields of the number cc, the contents of the connection after the  *)
(* call, which the postcondition of the callee relates to the contents at    *)
(* its entry through its pieces (S2N_CHV2_PIECES: what the parse, the        *)
(* extensions and the choice of the cipher suite write). The K/T block of    *)
(* the antecedent gives the actual version 34 and the NUL byte of the        *)
(* application protocol; the tables of the handshakes and the pointers of    *)
(* the configuration are read from the data segment.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_CHOOSE_ALL =
  REPEAT (W(fun (asl,w) ->
    let used = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl
                      (frees w) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_exists c then
        let (v,_) = dest_exists c in
        let rec fresh n =
          let v' = mk_var(n, type_of v) in
          if mem v' used then fresh (n ^ "0") else v' in
        let v' = fresh (fst(dest_var v) ^ "0") in
        X_CHOOSE_THEN v' (fun bth -> MAP_EVERY ASSUME_TAC (CONJUNCTS bth)) th
      else if is_conj c then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The facts of the K/T block for the chosen variables.                      *)
(*                                                                           *)
(* The existential variables of the assumptions are chosen into the context  *)
(* (x becomes x0); the K/T block of the antecedent is instantiated with them *)
(* and its conclusions about the state after the call (the actual version    *)
(* 34, the NUL byte of the application protocol, the pointers) are detached. *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_chosen v = mk_var(fst(dest_var v) ^ "0", type_of v);;

(* instantiate a universal statement with the chosen variables *)
let s2n_esgd_spec_chosen th =
  let vs = fst(strip_forall(concl th)) in
  SPECL (map s2n_esgd_chosen vs) th;;

let s2n_esgd_kt_facts asl =
  let kt = s2n_esgd_find_asm asl s2n_esgd_kt_inst in
  let th2 = s2n_esgd_detach asl (s2n_esgd_spec_chosen kt) in
  let cs2 = CONJUNCTS th2 in
  let th3 = s2n_esgd_detach asl (s2n_esgd_spec_chosen (last cs2)) in
  let th4 = s2n_esgd_detach asl (s2n_esgd_spec_chosen th3) in
  let cs4 = CONJUNCTS th4 in
  let th5 = s2n_esgd_detach asl (last cs4) in
  let th6 = s2n_esgd_detach asl (s2n_esgd_spec_chosen th5) in
  let cs6 = CONJUNCTS th6 in
  let th7 = s2n_esgd_detach asl (s2n_esgd_spec_chosen (last cs6)) in
  (butlast cs2) @ (butlast cs4) @ (butlast cs6) @ CONJUNCTS th7;;

let S2N_ESGD_ELP_XLATE = prove
 (`!(a:int64) n (s:armstate) k l. k + l <= n
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(a,n)) s) k l =
         read (memory :> bytes(word_add a (word k),l)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) l = l` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_ESGD_CC_PIECE = prove
 (`!cc k0 m x k n.
     s2n_elp_bytes_gcc13_O2 cc k0 m = x /\ k0 <= k /\ k + n <= k0 + m
     ==> s2n_elp_bytes_gcc13_O2 cc k n =
         s2n_elp_bytes_gcc13_O2 x (k - k0) n`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`cc:num`; `k0:num`; `m:num`; `k - k0:num`; `n:num`]
         S2N_ESGD_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `k0 + (k - k0) = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reads of a word of the connection as fields of its contents (a number).   *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_field_lemma ty nm m =
  prove(parse_term(Printf.sprintf
   "!(a:int64) n k (s:armstate). k + %d <= n
      ==> read (memory :> %s(word_add a (word k))) s =
          (word(s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(a,n)) s) k \
            %d):%s)"
     m nm m ty),
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
    REWRITE_TAC[S2N_ESGD_VAL_BYTES] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`a:int64`; `n:num`; `s:armstate`; `k:num`;
                  parse_term (string_of_int m)] S2N_ESGD_ELP_XLATE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)]);;

let S2N_ESGD_F8 = s2n_esgd_field_lemma "byte" "bytes8" 1;;

let S2N_ESGD_F16 = s2n_esgd_field_lemma "int16" "bytes16" 2;;

let S2N_ESGD_F32 = s2n_esgd_field_lemma "int32" "bytes32" 4;;

let S2N_ESGD_F64 = s2n_esgd_field_lemma "int64" "bytes64" 8;;

let s2n_esgd_cc_term = `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;;

let S2N_ESGD_PIECES_TAC =
  FIRST_ASSUM(fun th -> match fst(strip_comb(concl th)) with
      Const("S2N_CHV2_PIECES",_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[S2N_CHV2_PIECES] th))
    | _ -> NO_TAC);;

let s2n_esgd_psk0 = `~(psk:int64 = word 0) <=> F`;;

(* ------------------------------------------------------------------------- *)
(* The reads of the connection as fields of cc.                              *)
(*                                                                           *)
(* A fact about the state that reads the connection at conn + k is rewritten *)
(* as a fact about the number cc, the contents of the connection after the   *)
(* call: the read is the field of cc at k (the equations s2n_elp_bytes cc k  *)
(* l = read (conn + k, l) s and the field lemmas F8 to F64).                 *)
(* ------------------------------------------------------------------------- *)

(* the equation u = (the field of cc) for a read u of the connection *)
let s2n_esgd_cc_eq u =
  let (a,no) = s2n_esgd_read_addr u in
  match s2n_esgd_conn_off a with
    None -> failwith "s2n_esgd_cc_eq: not the connection"
  | Some k ->
     let kt = mk_small_numeral k in
     (match no with
        Some n ->
          let inst = SPECL [`conn:int64`; `4280`; `s:armstate`; kt; n]
                           S2N_ESGD_ELP_XLATE in
          let inst = MP inst (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl inst)))) in
          SYM (REWRITE_RULE[WORD_ADD_0] inst)
      | None ->
          let kind = (match u with
              Comb(Comb(_, Comb(_, Comb(Const(n,_),_))),_) -> n
            | _ -> failwith "kind") in
          let fl = (match kind with
              "bytes64" -> S2N_ESGD_F64 | "bytes32" -> S2N_ESGD_F32
            | "bytes16" -> S2N_ESGD_F16 | "bytes8" -> S2N_ESGD_F8
            | _ -> failwith "s2n_esgd_cc_eq: kind") in
          let inst = SPECL [`conn:int64`; `4280`; kt; `s:armstate`] fl in
          let inst = MP inst (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl inst)))) in
          REWRITE_RULE[WORD_ADD_0] inst);;

(* the reads of the connection in a term, but for the contents themselves *)
let s2n_esgd_conn_reads t =
  setify(filter (fun u -> s2n_esgd_is_conn_read u && u <> s2n_esgd_cc_term)
                (s2n_esgd_reads t));;

(* a theorem with its reads of the connection as fields of cc *)
let s2n_esgd_to_cc th =
  match s2n_esgd_conn_reads (concl th) with
    [] -> failwith "s2n_esgd_to_cc: no read"
  | rds -> REWRITE_RULE (map s2n_esgd_cc_eq rds) th;;

let S2N_ESGD_CONN_CC_TAC2 =
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      match (try Some (s2n_esgd_to_cc th) with Failure _ -> None) with
        Some th' -> ASSUME_TAC th'
      | None -> ALL_TAC) asl);;

let S2N_ESGD_PSK0_TAC =
  SUBGOAL_THEN s2n_esgd_psk0 ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `psk:int64 = word 0`]; ALL_TAC];;

let S2N_ESGD_ALG_LEAF_TAC =
  FIRST_ASSUM(fun th ->
    if is_cond(concl th) then
      let th' = REWRITE_RULE[ASSUME s2n_esgd_psk0] th in
      let (v,_) = dest_exists(concl th') in
      let v' = mk_var("alg0", type_of v) in
      X_CHOOSE_THEN v' (fun bth -> MAP_FIRST ACCEPT_TAC (CONJUNCTS bth)) th'
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The chain of the contents of the connection.                              *)
(*                                                                           *)
(* A field of cc outside the pieces of the postcondition is evaluated        *)
(* through the chain of equations of the success formula: the contents after *)
(* the extensions ccp (the pieces), the contents before the callbacks ccx    *)
(* (the reach relation, with the keeps of the K/T block), the splices that   *)
(* give ccx from cci and cci from c0, and the contents c0 after the parse.   *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_find_c asl t =
  snd(find (fun (_,th) -> concl th = t) asl);;

(* the cc-form piece facts elp cc k0 m = x among the assumptions *)
let s2n_esgd_cc_pieces asl =
  mapfilter (fun (_,th) ->
    let (lh,_) = dest_eq (concl th) in
    match strip_comb lh with
      (Const("s2n_elp_bytes_gcc13_O2",_), [cc; k0t; mt])
        when cc = s2n_esgd_cc_term && is_numeral k0t ->
          (th, k0t, mt)
    | _ -> failwith "no") asl;;

(* |- elp cc k l = elp ccp0 .. : evaluation through the pieces *)
let s2n_esgd_eval_cc asl k l =
  let kt = mk_small_numeral k and lt = mk_small_numeral l in
  let (pth,k0t,mt) = find (fun (_,k0t,mt) ->
      let k0 = s2n_esgd_inum k0t and m = s2n_esgd_inum mt in
      k0 <= k && k + l <= k0 + m) (s2n_esgd_cc_pieces asl) in
  let x = rand(concl pth) in
  let inst = SPECL [s2n_esgd_cc_term; k0t; mt; x; kt; lt] S2N_ESGD_CC_PIECE in
  let ant = lhand(concl inst) in
  let arith = EQT_ELIM(NUM_REDUCE_CONV(rand ant)) in
  let th1 = MP inst (CONJ pth arith) in
  let th1 = CONV_RULE(s2n_esgd_on_k NUM_REDUCE_CONV) th1 in
  let c10 = (try Some(s2n_esgd_find_c asl `s2n_elp_bytes_gcc13_O2 ccp0 4 900 =
    c10`) with Failure _ -> None) in
  let c20 = (try Some(s2n_esgd_find_c asl `s2n_elp_bytes_gcc13_O2 ccp0 912 3368
    = c20`) with Failure _ -> None) in
  let eqs = (match c10 with Some t -> [SYM t] | None -> []) @
            (match c20 with Some t -> [SYM t] | None -> []) in
  let th2 = CONV_RULE(RAND_CONV(REWRITE_CONV eqs)) th1 in
  let eth = s2n_esgd_elp_conv (rand(concl th2)) in
  TRANS th2 eth;;

let S2N_ESGD_KT_TAC =
  W(fun (asl,_) -> MAP_EVERY ASSUME_TAC (s2n_esgd_kt_facts asl));;

let S2N_ESGD_ELP_RANGE = prove
 (`!a b k0 l k n.
     s2n_elp_bytes_gcc13_O2 a k0 l = s2n_elp_bytes_gcc13_O2 b k0 l /\
     k0 <= k /\ k + n <= k0 + l
     ==> s2n_elp_bytes_gcc13_O2 a k n = s2n_elp_bytes_gcc13_O2 b k n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k0 + (k - k0) = k` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 a k0 l) (k - k0) n =
    s2n_elp_bytes_gcc13_O2 a k n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `k0:num`; `l:num`; `k - k0:num`; `n:num`]
           S2N_ESGD_ELP_ELP) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 b k0 l) (k - k0) n =
    s2n_elp_bytes_gcc13_O2 b k n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:num`; `k0:num`; `l:num`; `k - k0:num`; `n:num`]
           S2N_ESGD_ELP_ELP) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let s2n_esgd_elp_c = `s2n_elp_bytes_gcc13_O2`;;

let s2n_esgd_elp_ap th kt nt =
  (* from  |- x = y  to  |- elp x k n = elp y k n *)
  AP_THM (AP_THM (AP_TERM s2n_esgd_elp_c th) kt) nt;;

(* the pieces of the list of keeps: elp ccp0 p l = elp ccx0 p l *)
let s2n_esgd_keeps_pieces asl =
  let kth = snd(find (fun (_,th) -> match fst(strip_comb(concl th)) with
      Const("s2n_erg_keeps_gcc13_O2",_) -> true | _ -> false) asl) in
  CONJUNCTS(REWRITE_RULE[s2n_erg_keeps_gcc13_O2; S2N_CHV2_KEEPS_LIST; ALL]
    kth);;

(* |- elp ccp0 k l = elp ccx0 k l from the keeps *)
let s2n_esgd_keeps_fact asl k l =
  let kt = mk_small_numeral k and lt = mk_small_numeral l in
  let ps = s2n_esgd_keeps_pieces asl in
  let (pth,p,m) = tryfind (fun th ->
      let (lh,_) = dest_eq (concl th) in
      let (_,[_;pt;mt]) = strip_comb lh in
      let p = s2n_esgd_inum pt and m = s2n_esgd_inum mt in
      if p <= k && k + l <= p + m then (th,pt,mt) else failwith "no") ps in
  let (lh,rh) = dest_eq (concl pth) in
  let inst = SPECL [rand(rator(rator lh)); rand(rator(rator rh)); p; m; kt; lt]
                   S2N_ESGD_ELP_RANGE in
  let inst = SPECL [] inst in
  let ant = lhand(concl inst) in
  let a1 = pth in
  let (_, arith) = dest_conj ant in
  MP inst (CONJ a1 (EQT_ELIM(NUM_REDUCE_CONV arith)));;

(* |- elp ccx0 k l = elp cci0 k l from the splice of the extensions *)
let s2n_esgd_ccx_fact asl k l =
  let kt = mk_small_numeral k and lt = mk_small_numeral l in
  let a71 = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_), Var("ccx0",_)), _) -> true | _ -> false) asl) in
  let th = s2n_esgd_elp_ap a71 kt lt in
  TRANS th (s2n_esgd_elp_conv (rand(concl th)));;

(* |- elp cci0 k l = elp c00 k l by cases on the version of the connection *)
let s2n_esgd_cci_fact asl k l =
  let kt = mk_small_numeral k and lt = mk_small_numeral l in
  let a72 = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_), Var("cci0",_)),
        Comb(Comb(Comb(Const("COND",_),_),_),_)) -> true
    | _ -> false) asl) in
  let (_,r72) = dest_eq (concl a72) in
  let (c,_) = dest_cond r72 in
  let eq_t = REWRITE_RULE[ASSUME c] a72 in
  let th_t = s2n_esgd_elp_ap eq_t kt lt in
  let eq_f = REWRITE_RULE[ASSUME (mk_neg c)] a72 in
  let th_f = s2n_esgd_elp_ap eq_f kt lt in
  let th_f = TRANS th_f (s2n_esgd_elp_conv (rand(concl th_f))) in
  DISJ_CASES (SPEC c EXCLUDED_MIDDLE) th_t th_f;;

let s2n_esgd_chain asl k l =
  let th1 = s2n_esgd_eval_cc asl k l in
  let th2 = s2n_esgd_keeps_fact asl k l in
  let th3 = s2n_esgd_ccx_fact asl k l in
  let th4 = s2n_esgd_cci_fact asl k l in
  TRANS th1 (TRANS th2 (TRANS th3 th4));;

(* ------------------------------------------------------------------------- *)
(* The atoms of s2n_establish_session.                                       *)
(*                                                                           *)
(* The witnesses of the existentials of S2N_CHV2_ES_ATOMS (the fields of the *)
(* connection that the callees of s2n_establish_session read) and the facts  *)
(* about them, from the chain of the contents, the K/T block and the success *)
(* formula.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_ATOM_WIT_TAC =
  W(fun (asl,w) ->
    let (vs,body) = strip_exists w in
    let v = hd vs in
    let nm = fst(dest_var v) in
    let wit =
      (match nm with
         "maxed" -> `word 0:int32` | "pv" -> `word 0:byte`
       | "cs" -> `word 0:int64` | "pdata" -> `word 0:int64`
       | "psz" -> `word 0:int32` | "pal" -> `[]:(byte)list`
       | _ -> lhs (find (fun c -> is_eq c && rand c = v) (conjuncts body))) in
    EXISTS_TAC wit);;

let S2N_ESGD_ATOM_FACTS_TAC =
  W(fun (asl,_) ->
    let c8 = s2n_esgd_chain asl 8 8 and c176 = s2n_esgd_chain asl 176 8
    and c1592 = s2n_esgd_chain asl 1592 8 in
    let e163 = s2n_esgd_eval_cc asl 163 1
    and e2384 = s2n_esgd_eval_cc asl 2384 256 in
    let fnd t = s2n_esgd_find_c asl t in
    let k8 = REWRITE_RULE[GSYM c8]
      (fnd `word (s2n_elp_bytes_gcc13_O2 c00 8 8) = (config:int64)`) in
    let k176 = REWRITE_RULE[GSYM c176]
      (fnd `word (s2n_elp_bytes_gcc13_O2 c00 176 8) = (sec:int64)`) in
    let k1592 = REWRITE_RULE[GSYM c1592; ASSUME `psk:int64 = word 0`]
      (fnd `word (s2n_elp_bytes_gcc13_O2 c00 1592 8) = (psk:int64)`) in
    let a56 = REWRITE_RULE[GSYM e163]
      (fnd `word (s2n_elp_bytes_gcc13_O2 ccp0 163 1) = (av00:byte)`) in
    let k24 = fnd `val (av00:byte) = 34` in
    let a163 = TRANS a56 (TRANS (SYM (ISPEC `av00:byte` WORD_VAL))
                 (AP_TERM `word:num->byte` k24)) in
    let k23 = REWRITE_RULE[GSYM e2384]
      (fnd `exists i. i < 256 /\ (s2n_elp_bytes_gcc13_O2 ccp0 2384 256 DIV 2
        EXP (8 * i)) MOD 256 = 0`) in
    MAP_EVERY ASSUME_TAC [k8; k176; k1592; a163; k23]);;

(* ------------------------------------------------------------------------- *)
(* The data of the image, the configuration and the cipher suite.            *)
(*                                                                           *)
(* Facts for the atoms about the configuration and the chosen cipher suite:  *)
(* the code and the data segment of the image are apart; the callback        *)
(* pointer of the configuration is read from the configuration block         *)
(* (S2N_ESGD_CFG_READ); the tables of the handshakes are read from the data  *)
(* segment (S2N_ESGD_TBL1, S2N_ESGD_TBL2); the four bytes at offset 96 of    *)
(* the cipher suite structure (its PRF) lie in the structure                 *)
(* (S2N_ESGD_SCS96).                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_IMG_DATA = prove
 (`!pc. nonoverlapping (word pc:int64,846976) (word(pc +
   1016080):int64,205832)`,
  GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN `word_sub (word pc:int64) (word(pc + 1016080)) =
                word_neg (word 1016080)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESGD_SCS96 = prove
 (`!(c:int64) (r1:int64) (r2:num). contained (c,104) (r1,r2)
     ==> contained (word_add c (word 96),4) (r1,r2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
  EXISTS_TAC `c:int64` THEN EXISTS_TAC `104` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (c:int64) (word 96)) c = word 96`;
              VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESGD_XL_BOUND = prove
 (`!(xa:int64) xl (config:int64) (pcw:int64).
     contained (config,552) (xa,xl) /\ nonoverlapping (xa,xl) (pcw,846976)
     ==> 552 <= xl /\ xl < 2 EXP 64`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`2 EXP dimindex(:64)`; `val(config:int64)`; `val(xa:int64)`;
                  `552`; `xl:num`] CONTAINED_MODULO_IMP_LE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `contained (config:int64,552) (xa:int64,xl)` THEN
        REWRITE_TAC[contained];
        REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[];
    MP_TAC(ISPECL [`xa:int64`; `pcw:int64`; `xl:num`; `846976`]
           NONOVERLAPPING_QFREE) THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(SPECL [`2 EXP dimindex(:64)`; `val(config:int64)`; `val(xa:int64)`;
                  `552`; `xl:num`] CONTAINED_MODULO_IMP_LE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `contained (config:int64,552) (xa:int64,xl)` THEN
        REWRITE_TAC[contained];
        REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `0 < xl` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_ARITH_TAC]);;

let S2N_ESGD_CFG_READ = prove
 (`!(xa:int64) xl (config:int64) (s:armstate) xv (c:int64) (pcw:int64).
     contained (config,552) (xa,xl) /\
     nonoverlapping (xa,xl) (pcw,846976) /\
     read (memory :> bytes(xa,xl)) s = xv /\
     word(s2n_elp_bytes_gcc13_O2 xv (val(word_sub config xa) + 440) 8) = c
     ==> read (memory :> bytes64(word_add config (word 440))) s = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`xa:int64`; `xl:num`; `config:int64`; `pcw:int64`]
         S2N_ESGD_XL_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(word_sub (config:int64) xa) + 552 <= xl` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`config:int64`; `xa:int64`; `552`; `xl:num`]
                  CONTAINED_QFREE) THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_add xa (word (val (word_sub (config:int64) xa) + 440)) =
                word_add config (word 440)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int64`; `xl:num`; `val(word_sub (config:int64) xa) + 440`;
                `s:armstate`] S2N_ESGD_F64) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let s2n_esgd_tbl_lemma a =
  let b = a - 1016080 in
  prove(parse_term(Printf.sprintf
   "!pc (s:armstate) dv N.
      read (memory :> bytes(word(pc + 1016080),205832)) s = dv /\\
      s2n_elp_bytes_gcc13_O2 dv (%d - 1016080) 32768 = N
      ==> read (memory :> bytes(word(pc + %d),32768)) s = N" a a),
   REPEAT STRIP_TAC THEN
   RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_SUB_CONV)) THEN
   MP_TAC(SPECL [`word(pc + 1016080):int64`; `205832`; `s:armstate`;
                 parse_term(string_of_int b); `32768`] S2N_ESGD_ELP_XLATE) THEN
   ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN (parse_term(Printf.sprintf
     "word_add (word(pc + 1016080):int64) (word %d) = word(pc + %d)" b a))
     SUBST1_TAC THENL
    [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
   ASM_REWRITE_TAC[]);;

let S2N_ESGD_TBL1 = s2n_esgd_tbl_lemma 1074704;;

let S2N_ESGD_TBL2 = s2n_esgd_tbl_lemma 1107472;;

let s2n_esgd_scs_facts asl =
  let fnd t = s2n_esgd_find_c asl t in
  let k24 = fnd `val (av00:byte) = 34` in
  let hav30 =
    (let h = ASSUME `av00:byte = word 30` in
     let v30 = (REWRITE_CONV[VAL_WORD; DIMINDEX_8] THENC NUM_REDUCE_CONV)
                 `val (word 30:byte)` in
     let e = TRANS (SYM k24) (TRANS (AP_TERM `val:byte->num` h) v30) in
     let f = EQ_MP (NUM_REDUCE_CONV (concl e)) e in
     NOT_INTRO(DISCH `av00:byte = word 30` f)) in
  let a7 = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_), l), _) ->
        l = `read (memory :> bytes64 (sec:int64)) (s:armstate)`
    | _ -> false) asl) in
  let a8 = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_), l), _) -> l = rand(concl a7)
    | _ -> false) asl) in
  let th = TRANS a7 a8 in
  let scs_eq = CONV_RULE(RAND_CONV(REWRITE_CONV[s2n_sca_eff_gcc13_O2; hav30]))
    th in
  let a115 = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("==>",_), a), _) ->
        a = `~(conn:int64 = word 0) /\ ~(sec:int64 = word 0)` &&
        can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "S2N_CHV2_STATICD")) (concl th)
    | _ -> false) asl) in
  let nconn = fnd `~(conn:int64 = word 0)` and nsec = fnd `~(sec:int64 = word
    0)` in
  let th1 = MP a115 (CONJ nconn nsec) in
  let allc = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("<",_), Var("j0",_)), _) -> true | _ -> false) asl) in
  let fa = find (fun th -> is_forall(concl th)) (CONJUNCTS th1) in
  let th2 = MP (SPEC `j0:num` fa) allc in
  let sd = find (fun th -> match concl th with
      Comb(Comb(Const("S2N_CHV2_STATICD",_), _), p) ->
        (try dest_pair p = (rhs(concl scs_eq), `104`) with Failure _ -> false)
    | _ -> false) (CONJUNCTS th2) in
  let cont = REWRITE_RULE[S2N_CHV2_STATICD] sd in
  let (cc1,r) = dest_comb (concl cont) in
  let (_,cpair) = dest_comb cc1 in
  let (cptr,_) = dest_pair cpair in
  let (rr1,rr2) = dest_pair r in
  let th3 = MP (SPECL [cptr; rr1; rr2] S2N_ESGD_SCS96) cont in
  let th4 = REWRITE_RULE[GSYM scs_eq] th3 in
  (hav30, scs_eq, th4);;

let S2N_ESGD_SCS_TAC =
  W(fun (asl,_) -> let (h,e,c) = s2n_esgd_scs_facts asl in
                   MAP_EVERY ASSUME_TAC [h; c; SPEC `pc:num`
                     S2N_ESGD_IMG_DATA]);;

let S2N_ESGD_NOV_DIRECT =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_NOV_LEAF =
  FIRST [S2N_ESGD_NOV_DIRECT;
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word(pc + 1016080):int64,205832)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_NOV_DIRECT];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(xa:int64,xl:num)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_NOV_DIRECT]];;

let S2N_ESGD_ATOM_LEAF =
  FIRST
   [ACCEPT_TAC TRUTH;
    REFL_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun hn -> FIRST_ASSUM(fun a2 -> CONTR_TAC(MP (NOT_ELIM hn)
      a2)));
    MATCH_MP_TAC S2N_ESGD_CFG_READ THEN
    MAP_EVERY EXISTS_TAC [`xa:int64`; `xl:num`; `xv:num`; `word pc:int64`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ESGD_TBL1 THEN EXISTS_TAC `dv:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ESGD_TBL2 THEN EXISTS_TAC `dv:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL; S2N_CHV2_ES_APART] THEN REPEAT CONJ_TAC THEN
    S2N_ESGD_NOV_LEAF;
    S2N_ESGD_CONTRA];;

(* ------------------------------------------------------------------------- *)
(* C6: the three parts.                                                      *)
(*                                                                           *)
(* QC (the connection part), QK (the allocator facts from AP and the part    *)
(* outside the connection) and the atoms, from the success formula of Q r s; *)
(* the tactic of the part puts them together.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_ALG_TAC2 =
  FIRST_ASSUM(fun th ->
    if is_cond(concl th)
    then ACCEPT_TAC(REWRITE_RULE[ASSUME s2n_esgd_psk0] th) else NO_TAC);;

let S2N_ESGD_C6_START =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  MAP_EVERY X_GEN_TAC [`r:int32`; `s:armstate`] THEN
  REWRITE_TAC[S2N_ESGD_Q] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && fst(dest_disj(concl th)) = `bit 31 (r:int32)`
    then DISJ_CASES_TAC th else NO_TAC) THENL
   [S2N_ESGD_CONTRA; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("S2N_ESGD_QS",_) -> ASSUME_TAC(REWRITE_RULE[S2N_ESGD_QS] th)
    | _ -> NO_TAC) THEN
  S2N_ESGD_CHOOSE_ALL;;

let S2N_ESGD_C6_QC =
  REWRITE_TAC[S2N_ESGD_QC] THEN DISJ2_TAC THEN REWRITE_TAC[S2N_ESGD_QCS] THEN
  S2N_ESGD_PIECES_TAC THEN S2N_ESGD_CONN_CC_TAC2 THEN S2N_ESGD_PSK0_TAC THEN
  S2N_ESGD_QS_PROVE THEN S2N_ESGD_ALG_TAC2;;

let S2N_ESGD_AP_LEAF =
  S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESGD_C6_QK =
  REWRITE_TAC[S2N_ESGD_QK] THEN
  REPEAT CONJ_TAC THENL
   [S2N_ESGD_AP_LEAF; S2N_ESGD_AP_LEAF; S2N_ESGD_AP_LEAF;
    DISJ2_TAC THEN REWRITE_TAC[S2N_ESGD_QKS] THEN S2N_ESGD_PSK0_TAC THEN
    S2N_ESGD_QS_PROVE THEN S2N_ESGD_ALG_LEAF_TAC];;

let S2N_ESGD_C6_ATOMS =
  REWRITE_TAC[S2N_CHV2_ES_ATOMS] THEN
  S2N_ESGD_PIECES_TAC THEN S2N_ESGD_CONN_CC_TAC2 THEN S2N_ESGD_KT_TAC THEN
  S2N_ESGD_ATOM_FACTS_TAC THEN REPEAT S2N_ESGD_ATOM_WIT_TAC THEN
  S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN S2N_ESGD_EXPAND_LISTS THEN
  S2N_ESGD_SCS_TAC THEN REPEAT CONJ_TAC THEN S2N_ESGD_ATOM_LEAF;;

let S2N_ESGD_C6_TAC =
  S2N_ESGD_C6_START THEN
  CONJ_TAC THENL
   [S2N_ESGD_C6_QC;
    CONJ_TAC THENL [S2N_ESGD_C6_QK; S2N_ESGD_C6_ATOMS]];;

let S2N_ESGD_C6 = prove(s2n_esgd_part_stmt (el 5 s2n_esgd_parts),
  S2N_ESGD_C6_TAC);;

(* ------------------------------------------------------------------------- *)
(* Keep lemmas for the frames of s2n_establish_session around the call.      *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_fe =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [SP; X19; X20; X29; X30] ,,
  MAYCHANGE [memory :> bytes(word_sub (sp:int64) (word 32),32)]`;;

let s2n_esgd_fk =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [SP; X18; X19; X20; X29; X30] ,,
  MAYCHANGE [memory :> bytes(word_sub (sp:int64) (word 320),320);
             memory :> bytes(conn:int64,s2n_connection_size);
             memory :> bytes(tlsb:int64,libs2n_tls_size)]`;;

let S2N_ESGD_KEEP_TEMPLATES =
 [ "bytes64", (`8`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`);
   "bytes32", (`4`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`);
   "bytes16", (`2`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`);
   "bytes8", (`1`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`);
   "bytes", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`);
   "bytelist", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n))
        s`) ];;

let s2n_esgd_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_ESGD_KEEP_TEMPLATES in
  let regs = s2n_esgd_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj
    (map (fun (w,m) ->
      mk_comb(mk_comb(s2n_esgd_nov_tm,mk_pair(a,n)),mk_pair(w,m)))
         regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_ESGD_KEEP_FRAME_TAC);;

let s2n_esgd_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_esgd_mk_keep_lemma frame k)
    S2N_ESGD_KEEP_TEMPLATES;;

let S2N_ESGD_KE = s2n_esgd_mk_keep_lemmas s2n_esgd_fe;;

let S2N_ESGD_KK = s2n_esgd_mk_keep_lemmas s2n_esgd_fk;;

(* ------------------------------------------------------------------------- *)
(* The heap after the call.                                                  *)
(*                                                                           *)
(* The representation of the heap is kept when the bytes of the regions of   *)
(* the allocator are kept (a clause of the allocator model); a live block    *)
(* lies in a region (S2N_ESGD_LIVE_REGIONS, above).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_HEAP_KEEP = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     (!x:int64. EX (contained (x,1)) regions
                ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s)
     ==> heap_repr h s'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun am ->
    if (match fst(strip_comb(concl am)) with Const("allocator_model",_) -> true
      | _ -> false) then
      MP_TAC(SPECL [`h:H`; `s:armstate`; `s':armstate`]
                   (el 1 (CONJUNCTS(REWRITE_RULE[allocator_model] am))))
    else NO_TAC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_ESGD_NOV_SUB = prove
 (`!(e:int64) c NES x.
     c <= NES /\ NES <= val e /\ nonoverlapping x (word_sub e (word NES),NES)
     ==> nonoverlapping x (word_sub e (word c),c)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
  MATCH_MP_TAC S2N_ESGD_SUB_NOV THEN EXISTS_TAC `NES:num` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* C5: QK r is kept by the three calls after the call (S2N_CHV2_ES_KEPT).    *)
(*                                                                           *)
(* The calls and the function change the registers, the 320 bytes below the  *)
(* stack pointer, the connection and the TLS block. The facts of QK about    *)
(* memory outside these regions are carried by the keep lemmas of that frame *)
(* (S2N_ESGD_KK), the heap and the live blocks by the clause of the          *)
(* allocator model about the representation of the heap, whose regions are   *)
(* apart from the frame.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_c5_stmt = s2n_esgd_part_stmt (el 4 s2n_esgd_parts);;

(* ------------------------------------------------------------------------- *)
(* C5: the steps.                                                            *)
(*                                                                           *)
(* The goal is split (the three allocator facts of QK are the assumptions,   *)
(* the part QKS is shown by cases on the result), the facts of QKS are       *)
(* unfolded, and each is carried from s to s' by the keep equations of the   *)
(* frame of the three calls, the region of each fact being apart from the    *)
(* frame by the regions of the allocator or the facts of the statement.      *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_C5_START =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  X_GEN_TAC `r:int32` THEN REWRITE_TAC[S2N_CHV2_ES_KEPT] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_ESGD_QK] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_ESGD_C5_SPLIT =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ASM_CASES_TAC `bit 31 (r:int32)` THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_disj(concl th) && fst(dest_disj(concl th)) = `bit 31 (r:int32)`
        then STRIP_ASSUME_TAC th else NO_TAC) THENL
       [S2N_ESGD_CONTRA; ALL_TAC]]];;

let S2N_ESGD_C5_UNFOLD =
  FIRST_X_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("S2N_ESGD_QKS",_) -> ASSUME_TAC(REWRITE_RULE[S2N_ESGD_QKS] th)
    | _ -> NO_TAC) THEN
  S2N_ESGD_CHOOSE_ALL THEN
  REWRITE_TAC[S2N_ESGD_QKS];;

(* a region contained in a region of the allocator is apart from the frame *)
let S2N_ESGD_FK_NOV_REG =
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];;

let s2n_esgd_kk kind args =
  INST [`esp:int64`,`sp:int64`] (SPECL args (assoc kind S2N_ESGD_KK));;

(* read C s' = read C s from the keep lemma, the apartness tactic nv, and   *)
(* the frame hypothesis                                                     *)
let S2N_ESGD_FK_KEEP kind args nv =
  MP_TAC(s2n_esgd_kk kind args) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN nv; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun fh ->
    ACCEPT_TAC(MP (SPECL [`s:armstate`; `s':armstate`] th) fh)));;

let S2N_ESGD_ARI =
  FIRST [ARITH_TAC; MP_TAC(ASSUME `65888 <= NES`) THEN ARITH_TAC];;

let S2N_ESGD_FK_REGIONS =
  SUBGOAL_THEN `ALL (nonoverlapping (word_sub (esp:int64) (word 320),320))
                    (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_SUB_NOV_ALL THEN EXISTS_TAC `NES:num` THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_ARI];
    ALL_TAC];;

let S2N_ESGD_FK_NOV_WIN =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_ESGD_NOV_SUB THEN EXISTS_TAC `NES:num` THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_ARI;
                ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM
                  ACCEPT_TAC]];;

let S2N_ESGD_CONT_TRANS = prove
 (`!(x:int64#num) y z. contained x y /\ contained y z ==> contained x z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

let S2N_ESGD_EX_CONT_SUB = prove
 (`!(x:int64#num) (y:int64#num) l.
     EX (contained y) l /\ contained x y ==> EX (contained x) l`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_ESGD_CONT_TRANS THEN
    EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the 8 bytes of the crypto parameters at sec are the first of the block *)
let S2N_ESGD_SEC8 = prove
 (`!(sec:int64) k. 8 <= k
     ==> contained (word_add sec (word 8),k - 8) (sec,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (sec:int64) (word 8)) sec = word
    8`;
              VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let s2n_esgd_is_eq_var nm th =
  match concl th with
    Comb(Comb(Const("=",_), Var(n,_)), _) -> n = nm | _ -> false;;

let s2n_esgd_am_args asl =
  let am = snd(find (fun (_,th) -> match fst(strip_comb(concl th)) with
      Const("allocator_model",_) -> true | _ -> false) asl) in
  snd(strip_comb(concl am));;

let s2n_esgd_keep_fact asl kind args nv =
  let lem = s2n_esgd_kk kind args in
  let (ant,_) = dest_imp (concl lem) in
  let ath = TAC_PROOF((asl,ant), REPEAT CONJ_TAC THEN nv) in
  let th = MP lem ath in
  let th2 = SPECL [`s:armstate`; `s':armstate`] th in
  let fh = snd(find (fun (_,t) -> can (MP th2) t) asl) in
  MP th2 fh;;

let S2N_ESGD_BYTES8_KEEP = prove
 (`!(x:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(x,1)) s' = read (memory :> bytes(x,1)) s
     ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_ESGD_VAL_BYTES] THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_HEAP_KEEP2 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     (!a n. EX (contained (a:int64,n)) regions
            ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s)
     ==> heap_repr h s'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`; `s':armstate`] S2N_ESGD_HEAP_KEEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_ESGD_BYTES8_KEEP THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:int64`; `1`]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_ESGD_KEPT_KEEP = prove
 (`!blocks cont sec (s:armstate) (s':armstate) regions.
     S2N_CHV2_KEPT blocks cont sec s /\
     (!b. MEM b blocks ==> EX (contained b) regions) /\
     (!a n. EX (contained (a:int64,n)) regions
            ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s)
     ==> S2N_CHV2_KEPT blocks cont sec s'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let (kth, rest) = CONJ_PAIR th in
    let (cth, dth) = CONJ_PAIR rest in
    let kth' = REWRITE_RULE[S2N_CHV2_KEPT; GSYM ALL_MEM] kth in
    let (a1, a2) = CONJ_PAIR kth' in
    REWRITE_TAC[S2N_CHV2_KEPT; GSYM ALL_MEM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(fun mem ->
        let ex = MP (SPEC `b:int64#num` cth) mem in
        let dth_b = REWRITE_RULE[PAIR]
          (ISPECL [`FST (b:int64#num)`; `SND (b:int64#num)`] dth) in
        let keepb = MP dth_b ex in
        FIRST_ASSUM(fun nfst ->
          ACCEPT_TAC(TRANS keepb (MP (MP (SPEC `b:int64#num` a1) mem) nfst))));
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun mem2 ->
        let ex2 = MP (SPEC `(sec:int64,k:num)` cth) mem2 in
        let h2 = MP (SPEC `k:num` a2) mem2 in
        ASM_CASES_TAC `8 <= k` THENL
         [ACCEPT_TAC(TRANS
            (MP (ISPECL [`word_add (sec:int64) (word 8)`; `k - 8:num`] dth)
                (MP (ISPECL [`(word_add (sec:int64) (word 8),k - 8)`;
                  `(sec:int64,k:num)`;
                             `regions:(int64#num)list`] S2N_ESGD_EX_CONT_SUB)
                    (CONJ ex2 (MP (SPECL [`sec:int64`; `k:num`] S2N_ESGD_SEC8)
                                  (ASSUME `8 <= k`)))))
            h2);
          SUBGOAL_THEN `k - 8 = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
            THEN
          REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
          MP_TAC h2 THEN
          SUBGOAL_THEN `k - 8 = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
            THEN
          REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
          DISCH_THEN ACCEPT_TAC])]));;

let S2N_ESGD_TRANS_EQS =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let keeps = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_), Comb(Comb(Const("read",_),c),s2)),
             Comb(Comb(Const("read",_),c2),s1)) ->
          c = c2 && s2 = `s':armstate` && s1 = `s:armstate`
      | _ -> false) ths in
    MAP_EVERY (fun kth ->
      let r = rhs(concl kth) in
      MAP_EVERY (fun th -> match concl th with
          Comb(Comb(Const("=",_), l), v) when l = r -> ASSUME_TAC (TRANS kth
            th)
        | _ -> ALL_TAC) ths) keeps);;

let S2N_ESGD_C5_REGKEEP =
  SUBGOAL_THEN `!ra:int64 rn. EX (contained (ra,rn)) (regions:(int64#num)list)
                  ==> read (memory :> bytes(ra,rn)) (s':armstate) =
                      read (memory :> bytes(ra,rn)) (s:armstate)` ASSUME_TAC
                        THENL
   [MAP_EVERY X_GEN_TAC [`ra:int64`; `rn:num`] THEN DISCH_TAC THEN
    S2N_ESGD_FK_KEEP "bytes" [`rn:num`; `ra:int64`] S2N_ESGD_FK_NOV_REG;
    ALL_TAC];;

let S2N_ESGD_LIVE2_MEM = prove
 (`!(live:H->(int64#num)list) p h b.
     MEM b (alloc_ib_live live p h) ==> MEM b (live h)`,
  REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN SIMP_TAC[]);;

(* C5, from the point after the splitting of the goal *)
let S2N_ESGD_C5_TAC2 =
  S2N_ESGD_C5_UNFOLD THEN
  S2N_ESGD_FK_REGIONS THEN
  S2N_ESGD_C5_REGKEEP THEN
  SUBGOAL_THEN `read (memory :> bytes(ka:int64,kl:num)) (s':armstate) =
                read (memory :> bytes(ka,kl)) (s:armstate)` ASSUME_TAC THENL
   [S2N_ESGD_FK_KEEP "bytes" [`kl:num`; `ka:int64`] S2N_ESGD_FK_NOV_WIN;
     ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (sec:int64)) (s':armstate) =
                read (memory :> bytes64 sec) (s:armstate)` ASSUME_TAC THENL
   [S2N_ESGD_FK_KEEP "bytes64" [`sec:int64`] S2N_ESGD_FK_NOV_WIN; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if s2n_esgd_is_eq_var "heap_repr2" th
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if s2n_esgd_is_eq_var "live2" th
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("alloc_ib_repr",_) when
        rand(concl th) = `s:armstate` ->
        STRIP_ASSUME_TAC(REWRITE_RULE[alloc_ib_repr] th)
    | _ -> NO_TAC) THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> MEM b ((live:H->(int64#num)list) (h10:H))` ASSUME_TAC
                    THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_ESGD_LIVE2_MEM THEN
    EXISTS_TAC `p:int64` THEN
    FIRST_ASSUM(fun th -> match concl th with
        Comb(Const("!",_), Abs(_,Comb(Comb(Const("==>",_),
          Comb(Comb(Const("MEM",_),_),Var("blocks",_))), _))) ->
          ACCEPT_TAC(MP (SPEC `b:int64#num` th)
                        (ASSUME `MEM (b:int64#num) (blocks:(int64#num)list)`))
      | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b ((live:H->(int64#num)list) (h10:H))
                  ==> EX (contained b) (regions:(int64#num)list)` ASSUME_TAC
                    THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h10:H`;
                   `s:armstate`; `b:int64#num`] S2N_ESGD_LIVE_REGIONS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_ESGD_C5_TAC3 =
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h10:H) (s':armstate)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h10:H`;
                   `s:armstate`; `s':armstate`] S2N_ESGD_HEAP_KEEP2) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> EX (contained b) (regions:(int64#num)list)` ASSUME_TAC
                    THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> concl th = `!b:int64#num. MEM b
        ((live:H->(int64#num)list) (h10:H))
                  ==> EX (contained b) (regions:(int64#num)list)`)) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> concl th = `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> MEM b ((live:H->(int64#num)list) (h10:H))`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_ESGD_C5_TAC4 =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let kth = find (fun th -> match fst(strip_comb(concl th)) with
        Const("S2N_CHV2_KEPT",_) -> true | _ -> false) ths in
    let kargs = snd(strip_comb(concl kth)) in
    let regions = hd(s2n_esgd_am_args asl) in
    let th = SPECL (kargs @ [`s':armstate`; regions]) S2N_ESGD_KEPT_KEEP in
    let (ant,conseq) = dest_imp(concl th) in
    SUBGOAL_THEN conseq ASSUME_TAC THENL
     [MP_TAC th THEN ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC]) THEN
  (* the block of the message *)
  W(fun (asl,_) ->
    let ths = map snd asl in
    let a2 = find (fun th -> match concl th with
        Comb(Comb(Const("MEM",_), Comb(Comb(Const(",",_), Var("p",_)), _)), _)
          -> true
      | _ -> false) ths in
    let pl = rand(rator(concl a2)) in
    let (p,len) = dest_pair pl in
    let a0 = find (fun th -> match concl th with
        Comb(Const("!",_), Abs(_, Comb(Comb(Const("==>",_),
          Comb(Comb(Const("MEM",_),_), Comb(Var("live",_),_))), _))) ->
          can (find_term (fun t -> is_const t && fst(dest_const t) = "EX"))
            (concl th)
      | _ -> false) ths in
    let ex = MP (SPEC pl a0) a2 in
    ASSUME_TAC ex THEN
    W(fun (asl',_) ->
      ASSUME_TAC (s2n_esgd_keep_fact asl' "bytelist" [len; p]
        S2N_ESGD_FK_NOV_REG))) THEN
  S2N_ESGD_TRANS_EQS;;

let S2N_ESGD_C5_TACFULL =
  S2N_ESGD_C5_START THEN S2N_ESGD_C5_SPLIT THEN S2N_ESGD_C5_TAC2 THEN
  S2N_ESGD_C5_TAC3 THEN S2N_ESGD_C5_TAC4 THEN
  REWRITE_TAC[alloc_ib_repr] THEN S2N_ESGD_PSK0_TAC THEN
  S2N_ESGD_QS_PROVE THEN S2N_ESGD_ALG_TAC2;;

let S2N_ESGD_C5 = prove(s2n_esgd_c5_stmt, S2N_ESGD_C5_TACFULL);;

(* ------------------------------------------------------------------------- *)
(* Generic transport of the facts about the state s to the state s'.         *)
(* ------------------------------------------------------------------------- *)

(* a region apart from a region is apart from its offsets *)
let S2N_ESGD_OFF_NOV = prove
 (`!(b:int64) k w n (y:int64#num).
     nonoverlapping y (b,n) /\ k + w <= n /\ n < 2 EXP 64
     ==> nonoverlapping (word_add b (word k),w) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (b:int64) (word k)) b = word k`;
              VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let s2n_esgd_kfam_inst fam kind args =
  INST [`esp:int64`,`sp:int64`] (SPECL args (assoc kind fam));;

(* the read terms of the state s with closed addresses in a term *)
let s2n_esgd_closed_reads t =
  let fvt = frees t in
  setify(filter (fun u -> forall (fun v -> mem v fvt) (frees u))
           (s2n_esgd_reads t));;

(* the kind and arguments of the keep lemma for a read term *)
let s2n_esgd_read_kind u =
  match u with
    Comb(Comb(_, Comb(Comb(_,_), Comb(Const(k,_), a))), _)
      when mem k ["bytes64";"bytes32";"bytes16";"bytes8"] -> (k, [a])
  | Comb(Comb(_, Comb(Comb(_,_), Comb(Const(("bytes"|"bytelist") as k,_), p))),
    _)
    -> let (a,n) = dest_pair p in (k, [n; a])
  | _ -> failwith "s2n_esgd_read_kind";;

(* the equation read C s' = read C s from the keep family and an apartness   *)
(* tactic, in a context                                                      *)
let s2n_esgd_keep_eq fam nv asl u =
  let (kind,args) = s2n_esgd_read_kind u in
  let lem = s2n_esgd_kfam_inst fam kind args in
  let (ant,_) = dest_imp (concl lem) in
  let ath = TAC_PROOF((asl,ant), REPEAT CONJ_TAC THEN nv) in
  let th = MP lem ath in
  let th2 = SPECL [`s:armstate`; `s':armstate`] th in
  let fh = snd(find (fun (_,t) -> can (MP th2) t) asl) in
  MP th2 fh;;

(* a fact about the state s, as the fact about the state s' *)
let s2n_esgd_transport fam nv asl th =
  let rds = s2n_esgd_closed_reads (concl th) in
  if rds = [] then failwith "s2n_esgd_transport: no reads" else
  let eqs = map (s2n_esgd_keep_eq fam nv asl) rds in
  REWRITE_RULE (map SYM eqs) th;;

(* ------------------------------------------------------------------------- *)
(* Apartness from the 32 bytes of the frame.                                 *)
(*                                                                           *)
(* A region read by Q is apart from the 32 bytes below esp when it is a      *)
(* piece of a structure that is apart from the window (the hulls of the      *)
(* structures), or a region of the allocator.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_BASE_NOV = prove
 (`!(b:int64) w n (y:int64#num).
     nonoverlapping y (b,n) /\ w <= n /\ n < 2 EXP 64
     ==> nonoverlapping (b,w) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `0`; `w:num`; `n:num`; `y:int64#num`]
    S2N_ESGD_OFF_NOV) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN ASM_REWRITE_TAC[]);;

(* apartness from the window of a read region in the hulls of the statement *)
let S2N_ESGD_WIN_NOV =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_ESGD_OFF_NOV THEN EXISTS_TAC `4280` THEN
         REPEAT CONJ_TAC THENL
          [FIRST [FIRST_ASSUM ACCEPT_TAC;
                  ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM
                    ACCEPT_TAC];
           ARITH_TAC; ARITH_TAC];
         MATCH_MP_TAC S2N_ESGD_BASE_NOV THEN EXISTS_TAC `4280` THEN
         REPEAT CONJ_TAC THENL
          [FIRST [FIRST_ASSUM ACCEPT_TAC;
                  ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM
                    ACCEPT_TAC];
           ARITH_TAC; ARITH_TAC]];;

let S2N_ESGD_FE_NOV =
  MATCH_MP_TAC S2N_ESGD_NOV_SUB THEN EXISTS_TAC `NES:num` THEN
  REPEAT CONJ_TAC THENL
   [S2N_ESGD_ARI; FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_WIN_NOV];;

(* ------------------------------------------------------------------------- *)
(* C3: Q r is kept by the frame of s2n_establish_session around the call.    *)
(*                                                                           *)
(* The frame has the registers and the 32 bytes below esp (s2n_es_kept). The *)
(* facts of Q r are transported from the state s to the state s': the read   *)
(* terms with closed addresses are rewritten by the keep equations of the    *)
(* frame, and the apartness of the regions from the window comes from the    *)
(* facts of the statement and from the regions of the allocator.             *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_c3_stmt = s2n_esgd_part_stmt (el 2 s2n_esgd_parts);;

let S2N_ESGD_C3_START =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  X_GEN_TAC `r:int32` THEN REWRITE_TAC[s2n_es_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_ESGD_Q] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_ESGD_HEAP2_KEEP = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free p len
    (heap_repr2:H->armstate->bool) h s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr2 = alloc_ib_repr heap_repr live p len /\
     heap_repr2 h s /\
     (!a n. EX (contained (a:int64,n)) regions
            ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s)
     ==> heap_repr2 h s'`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(heap_repr2:H->armstate->bool) h s` THEN
  ASM_REWRITE_TAC[alloc_ib_repr] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`; `s':armstate`] S2N_ESGD_HEAP_KEEP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_ESGD_FE_REGIONS =
  SUBGOAL_THEN `ALL (nonoverlapping (word_sub (esp:int64) (word 32),32))
                    (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_SUB_NOV_ALL THEN EXISTS_TAC `NES:num` THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_ARI];
    ALL_TAC];;

(* a region contained in a region of the allocator is apart from the frame *)
let S2N_ESGD_FE_NOV_REG =
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_FE_NOV2 = FIRST [S2N_ESGD_FE_NOV_REG; S2N_ESGD_FE_NOV];;

let S2N_ESGD_C3_REGKEEP =
  SUBGOAL_THEN `!ra:int64 rn. EX (contained (ra,rn)) (regions:(int64#num)list)
                  ==> read (memory :> bytes(ra,rn)) (s':armstate) =
                      read (memory :> bytes(ra,rn)) (s:armstate)` ASSUME_TAC
                        THENL
   [MAP_EVERY X_GEN_TAC [`ra:int64`; `rn:num`] THEN DISCH_TAC THEN
    MP_TAC(s2n_esgd_kfam_inst S2N_ESGD_KE "bytes" [`rn:num`; `ra:int64`]) THEN
    ANTS_TAC THENL [S2N_ESGD_FE_NOV_REG; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun fh ->
      ACCEPT_TAC(MP (SPECL [`s:armstate`; `s':armstate`] th) fh)));
    ALL_TAC];;

let s2n_esgd_s_of_s' t = subst [`s:armstate`,`s':armstate`] t;;

(* read C s' = v from read C s = v *)
let S2N_ESGD_FE_CLOSE =
  W(fun (asl,w) ->
    let u' = lhs w in
    let u = s2n_esgd_s_of_s' u' in
    let keep = s2n_esgd_keep_eq S2N_ESGD_KE S2N_ESGD_FE_NOV2 asl u in
    FIRST_ASSUM(fun th -> ACCEPT_TAC(TRANS keep th)));;

let s2n_esgd_find_heap_asm asl nm =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Var(n,_),_),st) -> n = nm && st = `s:armstate`
    | _ -> false) asl);;

let S2N_ESGD_C3_HEAPDISJ =
  FIRST_ASSUM(fun th ->
    if is_disj(concl th) && is_exists(fst(dest_disj(concl th))) &&
       can (find_term (fun t -> t = `heap_repr2:H->armstate->bool`)) (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC) THENL
   [W(fun (asl,_) ->
      let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
      let hv = rand(rator(concl hth)) in
      let args = s2n_esgd_am_args asl in
      DISJ1_TAC THEN EXISTS_TAC hv THEN CONJ_TAC THENL
       [MP_TAC(ISPECL (args @ [hv; `s:armstate`; `s':armstate`])
         S2N_ESGD_HEAP_KEEP2) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_THEN ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]);
    W(fun (asl,_) ->
      let hth = s2n_esgd_find_heap_asm asl "heap_repr2" in
      let hv = rand(rator(concl hth)) in
      let args = s2n_esgd_am_args asl in
      let eqth = find (fun th -> s2n_esgd_is_eq_var "heap_repr2" th) (map snd
        asl) in
      let pl = rand(concl eqth) in
      let (_,pargs) = strip_comb pl in
      let (p,len) = (el 2 pargs, el 3 pargs) in
      DISJ2_TAC THEN EXISTS_TAC hv THEN CONJ_TAC THENL
       [MP_TAC(ISPECL (args @ [p; len; `heap_repr2:H->armstate->bool`; hv;
         `s:armstate`; `s':armstate`])
                      S2N_ESGD_HEAP2_KEEP) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_THEN ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC])];;

let S2N_ESGD_C3_BLOCKS =
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> EX (contained b) (regions:(int64#num)list)` ASSUME_TAC
                    THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_disj(concl th) && is_exists(fst(dest_disj(concl th))) &&
         can (find_term (fun t -> t = `heap_repr2:H->armstate->bool`)) (concl
           th)
      then STRIP_ASSUME_TAC th else NO_TAC) THENL
     [W(fun (asl,_) ->
        let args = s2n_esgd_am_args asl in
        let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
        let hv = rand(rator(concl hth)) in
        let blk = snd(find (fun (_,t) -> match concl t with
            Comb(Const("!",_), Abs(_, Comb(Comb(Const("==>",_),
              Comb(Comb(Const("MEM",_),_),Var("blocks",_))),
              Comb(Comb(Const("MEM",_),_),Comb(_,h))))) -> h = hv
          | _ -> false) asl) in
        let mem = ASSUME `MEM (b:int64#num) (blocks:(int64#num)list)` in
        let memlive = MP (SPEC `b:int64#num` blk) mem in
        ACCEPT_TAC(MP (ISPECL (args @ [hv; `s:armstate`; `b:int64#num`])
          S2N_ESGD_LIVE_REGIONS)
                      (CONJ (snd(find (fun (_,t) -> match fst(strip_comb(concl
                        t)) with
                                Const("allocator_model",_) -> true | _ ->
                                  false) asl))
                         (CONJ hth memlive))));
      W(fun (asl,_) ->
        let args = s2n_esgd_am_args asl in
        let hth = s2n_esgd_find_heap_asm asl "heap_repr2" in
        let hv = rand(rator(concl hth)) in
        let ths = map snd asl in
        let eqh = find (fun th -> s2n_esgd_is_eq_var "heap_repr2" th) ths in
        let eql = find (fun th -> s2n_esgd_is_eq_var "live2" th) ths in
        let h1th = CONJUNCT1(REWRITE_RULE[eqh; alloc_ib_repr] hth) in
        let blk = find (fun t -> match concl t with
            Comb(Const("!",_), Abs(_, Comb(Comb(Const("==>",_),
              Comb(Comb(Const("MEM",_),_),Var("blocks",_))),
              Comb(Comb(Const("MEM",_),_),Comb(Var("live2",_),h))))) -> h = hv
          | _ -> false) ths in
        let blk' = REWRITE_RULE[eql] blk in
        let mem = ASSUME `MEM (b:int64#num) (blocks:(int64#num)list)` in
        let m2 = MP (SPEC `b:int64#num` blk') mem in
        let live = List.nth args 3 in
        let p = el 2 (snd(strip_comb(rand(concl eqh)))) in
        let memlive = MP (ISPECL [live; p; hv; `b:int64#num`]
          S2N_ESGD_LIVE2_MEM) m2 in
        ACCEPT_TAC(MP (ISPECL (args @ [hv; `s:armstate`; `b:int64#num`])
          S2N_ESGD_LIVE_REGIONS)
                      (CONJ (snd(find (fun (_,t) -> match fst(strip_comb(concl
                        t)) with
                                Const("allocator_model",_) -> true | _ ->
                                  false) asl))
                         (CONJ h1th memlive))))];
    ALL_TAC];;

let S2N_ESGD_C3_KEPT =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let kth = find (fun th -> match fst(strip_comb(concl th)) with
        Const("S2N_CHV2_KEPT",_) -> true | _ -> false) ths in
    let kargs = snd(strip_comb(concl kth)) in
    let regions = hd(s2n_esgd_am_args asl) in
    let th = SPECL (kargs @ [`s':armstate`; regions]) S2N_ESGD_KEPT_KEEP in
    MP_TAC th THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC);;

let S2N_ESGD_TRANSPORT_ALL fam nv =
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      if free_in `s:armstate` (concl th) && not(is_forall(concl th)) then
        (match (try Some (s2n_esgd_transport fam nv asl th) with Failure _ ->
          None) with
           Some th' -> ASSUME_TAC th' | None -> ALL_TAC)
      else ALL_TAC) asl);;

let S2N_ESGD_C3_D_START =
  ASM_CASES_TAC `bit 31 (r:int32)` THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_disj(concl th) && fst(dest_disj(concl th)) = `bit 31 (r:int32)`
      then STRIP_ASSUME_TAC th else NO_TAC) THENL
     [S2N_ESGD_CONTRA; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      match fst(strip_comb(concl th)) with
        Const("S2N_ESGD_QS",_) -> ASSUME_TAC(REWRITE_RULE[S2N_ESGD_QS] th)
      | _ -> NO_TAC) THEN
    S2N_ESGD_CHOOSE_ALL THEN REWRITE_TAC[S2N_ESGD_QS] THEN
    S2N_ESGD_PIECES_TAC THEN REWRITE_TAC[S2N_CHV2_PIECES]];;

let S2N_ESGD_C3_KEPT_ASM =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let kth = find (fun th -> match fst(strip_comb(concl th)) with
        Const("S2N_CHV2_KEPT",_) -> true | _ -> false) ths in
    let kargs = snd(strip_comb(concl kth)) in
    let regions = hd(s2n_esgd_am_args asl) in
    let th = SPECL (kargs @ [`s':armstate`; regions]) S2N_ESGD_KEPT_KEEP in
    let (_,conseq) = dest_imp (concl th) in
    SUBGOAL_THEN conseq ASSUME_TAC THENL
     [MP_TAC th THEN ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC]);;

let S2N_ESGD_C3_D_HEAP =
  W(fun (asl,_) ->
    let args = s2n_esgd_am_args asl in
    let ths = map snd asl in
    let hth = s2n_esgd_find_heap_asm asl "heap_repr2" in
    let hv = rand(rator(concl hth)) in
    let eqh = find (fun th -> s2n_esgd_is_eq_var "heap_repr2" th) ths in
    let (_,pargs) = strip_comb(rand(concl eqh)) in
    let (p,len) = (el 2 pargs, el 3 pargs) in
    let am = find (fun t -> match fst(strip_comb(concl t)) with
                      Const("allocator_model",_) -> true | _ -> false) ths in
    let conj = REWRITE_RULE[eqh; alloc_ib_repr] hth in
    let h1th = CONJUNCT1 conj and memth = CONJUNCT2 conj in
    let ex = MP (ISPECL (args @ [hv; `s:armstate`; (mk_pair(p,len))])
      S2N_ESGD_LIVE_REGIONS)
                (CONJ am (CONJ h1th memth)) in
    ASSUME_TAC ex THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr2:H->armstate->bool`, hv),
      `s':armstate`))
      ASSUME_TAC THENL
     [MP_TAC(ISPECL (args @ [p; len; `heap_repr2:H->armstate->bool`; hv;
       `s:armstate`; `s':armstate`])
                    S2N_ESGD_HEAP2_KEEP) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC]);;

let S2N_ESGD_C3_KP1 =
  W(fun (asl,w) ->
    FIRST_ASSUM(fun th ->
      if is_exists(concl th) &&
         can (find_term (fun t -> t = `ka:int64`)) (concl th) &&
         can (find_term (fun t -> t = `s:armstate`)) (concl th)
      then ACCEPT_TAC(s2n_esgd_transport S2N_ESGD_KE S2N_ESGD_FE_NOV2 asl th)
      else NO_TAC));;

let S2N_ESGD_C3_D =
  S2N_ESGD_C3_D_START THEN S2N_ESGD_C3_BLOCKS THEN S2N_ESGD_C3_D_HEAP THEN
  S2N_ESGD_C3_KEPT_ASM THEN
  S2N_ESGD_TRANSPORT_ALL S2N_ESGD_KE S2N_ESGD_FE_NOV2 THEN
  S2N_ESGD_PSK0_TAC THEN S2N_ESGD_QS_PROVE THEN S2N_ESGD_ALG_TAC2;;

let S2N_ESGD_C3_TACFULL =
  S2N_ESGD_C3_START THEN
  S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN S2N_ESGD_EXPAND_LISTS THEN
  S2N_ESGD_FE_REGIONS THEN S2N_ESGD_C3_REGKEEP THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_ESGD_FE_CLOSE; S2N_ESGD_FE_CLOSE;
    S2N_ESGD_C3_KP1;
    S2N_ESGD_C3_HEAPDISJ;
    S2N_ESGD_C3_BLOCKS THEN S2N_ESGD_C3_KEPT;
    S2N_ESGD_C3_D];;

let S2N_ESGD_C3 = prove(s2n_esgd_c3_stmt, S2N_ESGD_C3_TACFULL);;

(* ------------------------------------------------------------------------- *)
(* C2: P is kept by the same frame.                                          *)
(*                                                                           *)
(* As C3, for the memory facts of the precondition of the callee (about 95   *)
(* facts, with the regions that the callee reads through pointers: the       *)
(* configuration, the policy and its tables, the extension lists, the        *)
(* domain-name map, the live blocks, the stored first ClientHello, the data  *)
(* of the cipher suites). The apartness of each region from the window is    *)
(* collected from the evidence of the antecedent (S2N_CHV2_STATICD, STATIC   *)
(* and FOREIGN with their READSET).                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_c2_stmt = s2n_esgd_part_stmt (el 1 s2n_esgd_parts);;

let S2N_ESGD_C2_START =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESGD_EXPAND_LISTS THEN
  REWRITE_TAC[s2n_es_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_ESGD_P] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* C2: the apartness of the regions that the precondition reads.             *)
(*                                                                           *)
(* A field of a structure is apart from the window when the structure is;    *)
(* the static data of the image and of the policy (S2N_CHV2_STATICD and      *)
(* STATIC), the foreign structures (FOREIGN with READSET) and the addresses  *)
(* in the data segment are apart from it.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_OFF_NOV2 = prove
 (`!(b:int64) k w n (y:int64#num).
     nonoverlapping (b,n) y /\ k + w <= n /\ n < 2 EXP 64
     ==> nonoverlapping (word_add b (word k),w) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGD_OFF_NOV THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_BASE_NOV2 = prove
 (`!(b:int64) w n (y:int64#num).
     nonoverlapping (b,n) y /\ w <= n /\ n < 2 EXP 64
     ==> nonoverlapping (b,w) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGD_BASE_NOV THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_STATICD_NOV = prove
 (`!pc (r:int64#num) (y:int64#num).
     S2N_CHV2_STATICD pc r /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size) y
     ==> nonoverlapping r y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_STATICD] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

let S2N_ESGD_STATIC_NOV = prove
 (`!pc (r:int64#num) (y:int64#num).
     S2N_CHV2_STATIC pc r /\
     nonoverlapping (word pc:int64,libs2n_size) y /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size) y
     ==> nonoverlapping r y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_STATIC; EX] THEN STRIP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word pc:int64,libs2n_size)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_ESGD_FOREIGN_NOV = prove
 (`!pc blocks sec (r:int64#num) (y:int64#num).
     S2N_CHV2_FOREIGN pc blocks sec r /\
     nonoverlapping (word 0:int64,4096) y /\
     nonoverlapping (word pc:int64,libs2n_size) y /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size) y /\
     (!b. MEM b blocks ==> nonoverlapping b y)
     ==> nonoverlapping r y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN; EX] THEN STRIP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word pc:int64,libs2n_size)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the evidence: facts about regions apart from the window                  *)
let s2n_esgd_win_tm = `(word_sub (esp:int64) (word NES),NES)`;;

let s2n_esgd_findc asl t = snd(find (fun (_,th) -> concl th = t) asl);;

let s2n_esgd_mk_nov a b =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`, a), b);;

(* the region of a window apartness fact, found in the context *)
let s2n_esgd_win_fact asl region =
  s2n_esgd_findc asl (s2n_esgd_mk_nov region s2n_esgd_win_tm);;

let S2N_ESGD_C2_BLOCKS =
  SUBGOAL_THEN `!b:int64#num. MEM b (blocks:(int64#num)list)
                  ==> nonoverlapping b (word_sub (esp:int64) (word NES),NES)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                     `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                     `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                     `s:armstate`; `b:int64#num`] S2N_ESGD_LIVE_REGIONS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(fun th -> match concl th with
              Comb(Const("!",_), Abs(_, Comb(Comb(Const("==>",_),
                Comb(Comb(Const("MEM",_),_),Var("blocks",_))),
                  Comb(Comb(Const("/\\",_),_),_)))) ->
                ACCEPT_TAC(CONJUNCT1(MP (SPEC `b:int64#num` th)
                   (ASSUME `MEM (b:int64#num) (blocks:(int64#num)list)`)))
            | _ -> NO_TAC)];
        DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let S2N_ESGD_ALL_COND = prove
 (`!(P:A->bool) c l. ALL P (if c then [] else l) <=> (~c ==> ALL P l)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[ALL]);;

let s2n_esgd_zero_pair r = (r = `(word 0:int64,0)`);;

let rec s2n_esgd_safe_of asl avoid th =
  let c = concl th in
  if is_conj c then
    List.concat (map (s2n_esgd_safe_of asl avoid) (CONJUNCTS th))
  else if is_forall c then
    let (v,_) = dest_forall c in
    let v' = variant (avoid @ frees c) v in
    let th' = SPEC v' th in
    map (GEN v') (s2n_esgd_safe_of asl (v'::avoid) th')
  else if is_imp c then
    let g = lhand c in
    map (DISCH g) (s2n_esgd_safe_of asl avoid (MP th (ASSUME g)))
  else
    (match strip_comb c with
       (Const("S2N_CHV2_STATICD",_), [pc;r]) ->
         let dn = s2n_esgd_win_fact asl
           (mk_pair(mk_comb(`word:num->int64`,
              mk_comb(mk_comb(`(+):num->num->num`, pc), `libs2n_data:num`)),
                    `libs2n_data_size:num`)) in
         [MP (SPECL [pc; r; s2n_esgd_win_tm] S2N_ESGD_STATICD_NOV) (CONJ th
           dn)]
     | (Const("S2N_CHV2_STATIC",_), [pc;r]) ->
         let dn = s2n_esgd_win_fact asl
           (mk_pair(mk_comb(`word:num->int64`,
              mk_comb(mk_comb(`(+):num->num->num`, pc), `libs2n_data:num`)),
                    `libs2n_data_size:num`)) in
         let inn = s2n_esgd_win_fact asl
           (mk_pair(mk_comb(`word:num->int64`, pc), `libs2n_size:num`)) in
         [MP (SPECL [pc; r; s2n_esgd_win_tm] S2N_ESGD_STATIC_NOV) (CONJ th
           (CONJ inn dn))]
     | (Const("S2N_CHV2_FOREIGN",_), [pc;blocks;sec;r]) ->
         (match r with
            Comb(Comb(Comb(Const("COND",_), cnd), a), b) ->
              let f = rator c in
              let th1 = CONV_RULE(REWR_CONV(ISPECL [cnd; f; a; b] COND_RAND))
                th in
              let ra = if s2n_esgd_zero_pair a then []
                       else map (DISCH cnd)
                              (s2n_esgd_safe_of asl avoid (REWRITE_RULE[ASSUME
                                cnd] th1)) in
              let ncnd = mk_neg cnd in
              let rb = map (DISCH ncnd)
                         (s2n_esgd_safe_of asl avoid (REWRITE_RULE[ASSUME ncnd]
                           th1)) in
              ra @ rb
          | _ ->
              let dn = s2n_esgd_win_fact asl
                (mk_pair(mk_comb(`word:num->int64`,
                   mk_comb(mk_comb(`(+):num->num->num`, pc),
                     `libs2n_data:num`)),
                         `libs2n_data_size:num`)) in
              let inn = s2n_esgd_win_fact asl
                (mk_pair(mk_comb(`word:num->int64`, pc), `libs2n_size:num`)) in
              let zn = s2n_esgd_win_fact asl `(word 0:int64,4096)` in
              let b' = mk_var("b", `:int64#num`) in
              let bs = s2n_esgd_findc asl
                (mk_forall(b', mk_imp(mk_comb(mk_comb(`MEM:int64#num->
                 (int64#num)list->bool`, b'), blocks),
                                      s2n_esgd_mk_nov b' s2n_esgd_win_tm))) in
              [MP (SPECL [pc; blocks; sec; r; s2n_esgd_win_tm]
                S2N_ESGD_FOREIGN_NOV)
                  (CONJ th (CONJ zn (CONJ inn (CONJ dn bs))))])
     | _ -> []);;

let s2n_esgd_ap26 asl =
  let th = snd(find (fun (_,th) -> match fst(strip_comb(concl th)) with
        Const("ALL",_) ->
          can (find_term (fun t -> is_const t && fst(dest_const t) =
            "S2N_CHV2_READSET")) (concl th)
      | _ -> false) asl) in
  let nz = s2n_esgd_findc asl `~(pol:int64 = word 0)` in
  REWRITE_RULE[S2N_CHV2_READSET; S2N_CHV2_BLK; s2n_map_pieces_gcc13_O2;
               ALL_APPEND; ALL; S2N_ESGD_ALL_LIST_OF_SEQ; S2N_ESGD_ALL_COND;
                 nz] th;;

let S2N_ESGD_NOV_BOUND = prove
 (`!(b:int64) n (c:int64) m. nonoverlapping (b,n) (c,m) /\ 0 < m ==> n < 2 EXP
   64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  UNDISCH_TAC `nonoverlapping (b:int64,n) (c:int64,m)` THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN `0 < n` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let S2N_ESGD_OFF_NOV3 = prove
 (`!(b:int64) k w n (e:int64) NES.
     nonoverlapping (b,n) (word_sub e (word NES),NES) /\ k + w <= n /\ 0 < NES
     ==> nonoverlapping (word_add b (word k),w) (word_sub e (word NES),NES)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGD_OFF_NOV2 THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ESGD_NOV_BOUND THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `word_sub (e:int64) (word NES)`; `NES:num`]
    THEN
  ASM_REWRITE_TAC[]);;

let S2N_ESGD_BASE_NOV3 = prove
 (`!(b:int64) w n (e:int64) NES.
     nonoverlapping (b,n) (word_sub e (word NES),NES) /\ w <= n /\ 0 < NES
     ==> nonoverlapping (b,w) (word_sub e (word NES),NES)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGD_BASE_NOV2 THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ESGD_NOV_BOUND THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `word_sub (e:int64) (word NES)`; `NES:num`]
    THEN
  ASM_REWRITE_TAC[]);;

(* addresses in the data segment of the image *)
let S2N_ESGD_NUM_DATA = prove
 (`!pc N w (y:int64#num).
     nonoverlapping (word(pc + 1016080):int64,205832) y /\
     1016080 <= N /\ N + w <= 1016080 + 205832
     ==> nonoverlapping (word(pc + N):int64,w) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word(pc + 1016080):int64,205832)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN `word_sub (word(pc + N):int64) (word(pc + 1016080)) =
                  word(N - 1016080)` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_SUB; WORD_ADD] THEN
      SUBGOAL_THEN `word_sub (word_add (word pc:int64) (word N))
                      (word_add (word pc) (word 1016080)) =
                    word_sub (word N) (word 1016080)` SUBST1_TAC THENL
       [CONV_TAC WORD_RULE; ALL_TAC] THEN
      ASM_SIMP_TAC[WORD_SUB; ARITH_RULE `1016080 <= N ==> 1016080 <= N`];
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(N - 1016080) MOD 2 EXP 64 = N - 1016080` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The evidence of the apartness, and the transport of the guarded facts.    *)
(*                                                                           *)
(* The apartness facts that the antecedent gives, guarded by NULL tests and  *)
(* quantified over indexes, are turned into facts about the window           *)
(* (S2N_ESGD_SAFE); a quantified guarded fact about the state s is carried   *)
(* to s' by instantiating it, transporting its closed reads and generalizing *)
(* again.                                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_base_off a =
  match a with
    Comb(Comb(Const("word_add",_), b), Comb(Const("word",_), k)) -> (b, Some k)
  | _ -> (a, None);;

let s2n_esgd_num_rel c =
  let c' = if is_neg c then rand c else c in
  is_comb c' && is_comb (rator c') &&
  (match rator(rator c') with
     Const(("<"|"<="|"="),_) -> type_of (rand (rator c')) = `:num`
   | _ -> false);;

let s2n_esgd_bound_fact c =
  (is_comb c && is_comb (rator c) &&
   (match rator(rator c) with
      Const(("<"|"<="),_) -> type_of (rand (rator c)) = `:num` && is_numeral
        (rand c)
    | _ -> false));;

let S2N_ESGD_LARITH =
  FIRST [ARITH_TAC;
         W(fun (asl,_) ->
           let (first,_) = chop_list (min 10 (length asl)) asl in
           let nums = filter (fun (_,th) -> s2n_esgd_num_rel (concl th)) first
             in
           let bounds = filter (fun (_,th) -> s2n_esgd_bound_fact (concl th))
             asl in
           MAP_EVERY (fun (_,th) -> MP_TAC th) (setify(nums @ bounds)) THEN
             ARITH_TAC)];;

let s2n_esgd_guard_tac =
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_LARITH;
         REWRITE_TAC[GEN_ALL(CONJUNCT2(SPEC_ALL DE_MORGAN_THM))] THEN REPEAT
           CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_LARITH]];;

let s2n_esgd_use_safe asl th1 =
  let rec go th =
    let c = concl th in
    if is_imp c then
      let g = lhand c in
      let gth = TAC_PROOF((asl,g), REPEAT CONJ_TAC THEN s2n_esgd_guard_tac) in
      go (MP th gth)
    else th in
  go th1;;

(* the facts about the apartness of a region from the window among the      *)
(* assumptions: !vs. guards ==> nonoverlapping (B,n) WIN                    *)
let s2n_esgd_safe_cands asl b =
  mapfilter (fun (_,th) ->
    let (vs,body) = strip_forall(concl th) in
    let rec core t gs =
      if is_imp t then core (rand t) (lhand t :: gs) else (t, rev gs) in
    let (cc,gs) = core body [] in
    match cc with
      Comb(Comb(Const("nonoverlapping",_), pr), win)
        when win = s2n_esgd_win_tm ->
          let (bp,np) = dest_pair pr in
          let (_,inst,_) = term_match (subtract (frees bp) vs) bp b in
          let vals = map (fun v -> try rev_assoc v inst with Failure _ -> v) vs
            in
          let th1 = SPECL vals th in
          (th1, gs, inst, vs)
    | _ -> failwith "no") asl;;

(* the apartness facts from the evidence in the statement *)
let s2n_esgd_evidence asl =
  let ths = map snd asl in
  let has_const names th =
    can (find_term (fun t -> is_const t && mem (fst(dest_const t)) names))
      (concl th) in
  let nz = s2n_esgd_findc asl `~(pol:int64 = word 0)` in
  let direct = filter (fun th ->
    has_const ["S2N_CHV2_STATICD"; "S2N_CHV2_STATIC"; "S2N_CHV2_FOREIGN"] th &&
    not(has_const ["S2N_CHV2_READSET"; "S2N_ESGD_AP"] th)) ths in
  let from_direct = List.concat (map (fun th ->
    try s2n_esgd_safe_of asl [] th with Failure _ -> []) direct) in
  let from_readset = (try s2n_esgd_safe_of asl [] (s2n_esgd_ap26 asl) with
    Failure _ -> []) in
  map (REWRITE_RULE[RIGHT_IMP_FORALL_THM]) (from_direct @ from_readset);;

let S2N_ESGD_SAFE_NUM =
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  MATCH_MP_TAC S2N_ESGD_NUM_DATA THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONJ_TAC THENL [S2N_ESGD_LARITH; S2N_ESGD_LARITH]];;

(* transport of a quantified guarded fact about the state s *)
let s2n_esgd_qcount = ref 0;;

let s2n_esgd_fresh v = incr s2n_esgd_qcount;
  mk_var("qv" ^ string_of_int !s2n_esgd_qcount, type_of v);;

let S2N_ESGD_C2_EVIDENCE =
  W(fun (asl,_) ->
    let evs = s2n_esgd_evidence asl in
    MAP_EVERY ASSUME_TAC evs) THEN
  (* the configuration is in the region (xa,xl) *)
  SUBGOAL_THEN `nonoverlapping (config:int64,552) (word_sub (esp:int64) (word
    NES),NES)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(xa:int64,xl:num)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let S2N_ESGD_LIVE_NOV = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s
    (r:int64#num) (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ ALL (nonoverlapping y) regions /\
     EX (contained r) (live h)
     ==> nonoverlapping r y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EX (contained (x:int64#num)) (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                   `s:armstate`; `x:int64#num`] S2N_ESGD_LIVE_REGIONS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (r:int64#num)) (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_EX_CONT_SUB THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_C2_MSG =
  SUBGOAL_THEN `~(conn:int64 = word 0)
     ==> nonoverlapping (word_add (bdata:int64) (word (val (rc:int32))),
                         val (word_sub (wc:int32) rc))
                        (word_sub (esp:int64) (word NES),NES)` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `wc:int32 = rc` THENL
     [ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
      MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val (rc:int32) <= val (wc:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (MP th (ASSUME `~(conn:int64 = word
       0)`))
                                          (ASSUME `~(wc:int32 = rc)`)));
      ALL_TAC] THEN
    SUBGOAL_THEN `val (wc:int32) <= val (bsize:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (MP th (ASSUME `~(conn:int64 = word
       0)`))
                                          (ASSUME `~(wc:int32 = rc)`)));
      ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping (bdata:int64,val (bsize:int32))
                    (word_sub (esp:int64) (word NES),NES)` ASSUME_TAC THENL
     [W(fun (asl,_) ->
        let args = s2n_esgd_am_args asl in
        let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
        let hv = rand(rator(concl hth)) in
        let ex = find (fun th -> match concl th with
            Comb(Comb(Const("==>",_), Comb(Const("~",_), _)),
                 Comb(Comb(Const("==>",_), _),
                      Comb(Comb(Const("EX",_), Comb(Const("contained",_), _)),
                        _))) -> true
          | _ -> false) (map snd asl) in
        let ex' = MP (MP ex (ASSUME `~(conn:int64 = word 0)`)) (ASSUME
          `~(wc:int32 = rc)`) in
        let am = find (fun t -> match fst(strip_comb(concl t)) with
                        Const("allocator_model",_) -> true | _ -> false) (map
                          snd asl) in
        let allw = s2n_esgd_findc asl
          (mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`,
                           mk_comb(`nonoverlapping:(int64#num)->
                             (int64#num)->bool`, s2n_esgd_win_tm)),
                   hd args)) in
        ACCEPT_TAC(MP (ISPECL (args @ [hv; `s:armstate`; `(bdata:int64,val
          (bsize:int32))`; s2n_esgd_win_tm])
                        S2N_ESGD_LIVE_NOV)
                      (CONJ am (CONJ hth (CONJ allw ex')))));
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_ESGD_OFF_NOV3 THEN EXISTS_TAC `val (bsize:int32)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`wc:int32`; `rc:int32`] VAL_WORD_SUB_CASES) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `val (rc:int32) <= val (wc:int32)`) THEN
      MP_TAC(ASSUME `val (wc:int32) <= val (bsize:int32)`) THEN ARITH_TAC;
      S2N_ESGD_ARI];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Lists of regions: keep lemmas for ALL and the heap blocks.                *)
(*                                                                           *)
(* Keep lemmas for a list of regions read, the representation of the heap    *)
(* and the contents of the live blocks, the table of the cipher suites, and  *)
(* the lists of regions of the antecedent (live blocks and the pieces of the *)
(* domain-name map).                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_ALL_READ_KEEP = prove
 (`!(l:(int64#num)list) (f:int64#num->num) (s:armstate) (s':armstate).
     ALL (\b. read (memory :> bytes b) s = f b) l /\
     (!b. MEM b l ==> read (memory :> bytes b) s' = read (memory :> bytes b) s)
     ==> ALL (\b. read (memory :> bytes b) s' = f b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ESGD_FE_BYTES_KEEP =
  let kth = assoc "bytes" S2N_ESGD_KE in
  prove
   (`!(b:int64#num) (s:armstate) (s':armstate).
      nonoverlapping b (word_sub (esp:int64) (word 32),32) /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [SP; X19; X20; X29; X30] ,,
       MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
      ==> read (memory :> bytes b) s' = read (memory :> bytes b) s`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(INST [`esp:int64`,`sp:int64`] (SPECL [`p2:num`; `p1:int64`] kth))
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[]);;

let S2N_ESGD_ALL_NOV_KEEP = prove
 (`!(esp:int64) (l:(int64#num)list) (f:int64#num->num) (s:armstate)
   (s':armstate).
     ALL (\b. read (memory :> bytes b) s = f b) l /\
     (!b. MEM b l ==> nonoverlapping b (word_sub esp (word 32),32)) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [SP; X19; X20; X29; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
     ==> ALL (\b. read (memory :> bytes b) s' = f b) l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGD_ALL_READ_KEEP THEN
  EXISTS_TAC `s:armstate` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
    THEN
  X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_ESGD_FE_BYTES_KEEP THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the heap representation and the contents of the live blocks *)
let S2N_ESGD_C2_HEAPS =
  W(fun (asl,_) ->
    let args = s2n_esgd_am_args asl in
    let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
    let h = rand(rator(concl hth)) in
    let ths = map snd asl in
    let live = List.nth args 3 in
    let regions = hd args in
    let fr = find (fun th -> match concl th with
        Comb(Comb(Comb(Comb(Const(",,",_),_),_),_),st) -> st = `s':armstate`
      | Comb(Comb(Comb(Const(",,",_),_),_),_) -> false
      | _ -> false) ths in
    let b = mk_var("b", `:int64#num`) in
    let fnov = `(word_sub (esp:int64) (word 32),32)` in
    SUBGOAL_THEN (mk_comb(mk_comb(List.nth args 2, h), `s':armstate`))
      ASSUME_TAC THENL
     [MP_TAC(ISPECL (args @ [h; `s:armstate`; `s':armstate`])
       S2N_ESGD_HEAP_KEEP2) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_forall(b, mk_imp(
        mk_comb(mk_comb(`MEM:int64#num->
                 (int64#num)list->bool`, b),
                mk_comb(live,h)),
        mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`, b),
          fnov))))
      ASSUME_TAC THENL
     [X_GEN_TAC b THEN DISCH_TAC THEN
      SUBGOAL_THEN
        (mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                              mk_comb(`contained:int64#num->int64#num->bool`,
                                b)), regions))
        ASSUME_TAC THENL
       [MP_TAC(ISPECL (args @ [h; `s:armstate`; b]) S2N_ESGD_LIVE_REGIONS) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_THEN ACCEPT_TAC;
        ALL_TAC] THEN
      S2N_ESGD_FE_NOV_REG;
      ALL_TAC]);;

let S2N_ESGD_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESGD_ALL_FOREIGN_NOV = prove
 (`!pc blocks sec (l:(int64#num)list) (y:int64#num).
     ALL (S2N_CHV2_FOREIGN pc blocks sec) l /\
     nonoverlapping (word 0:int64,4096) y /\
     nonoverlapping (word pc:int64,libs2n_size) y /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size) y /\
     (!b. MEM b blocks ==> nonoverlapping b y)
     ==> (!r. MEM r l ==> nonoverlapping r y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_ESGD_FOREIGN_NOV THEN
  MAP_EVERY EXISTS_TAC [`pc:num`; `blocks:(int64#num)list`; `sec:int64`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:int64#num` o
    check (fun th -> can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "S2N_CHV2_FOREIGN")) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_ESGD_ALL_NOV_KEEP2 = prove
 (`!(l:(int64#num)list) (f:int64#num->num) (s:armstate) (s':armstate)
   (esp:int64).
     ALL (\b. read (memory :> bytes b) s = f b) l
     ==> (!b. MEM b l ==> nonoverlapping b (word_sub esp (word 32),32))
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [SP; X19; X20; X29; X30] ,,
          MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
     ==> ALL (\b. read (memory :> bytes b) s' = f b) l`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL S2N_ESGD_ALL_NOV_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_ESGD_ALL_FOREIGN_NOV2 =
  REWRITE_RULE[GSYM IMP_IMP] S2N_ESGD_ALL_FOREIGN_NOV;;

let rec s2n_esgd_discharge asl th =
  let c = concl th in
  if is_imp c then
    (match (try Some (s2n_esgd_findc asl (lhand c)) with Failure _ -> None)
      with
       Some a -> s2n_esgd_discharge asl (MP th a)
     | None -> th)
  else th;;

let s2n_esgd_fe_frame_tm =
  mk_comb(mk_comb(subst [`esp:int64`,`sp:int64`] s2n_esgd_fe, `s:armstate`),
    `s':armstate`);;

(* the lists of regions read: the live blocks and the pieces of the map *)
let S2N_ESGD_C2_LISTS =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let args = s2n_esgd_am_args asl in
    let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
    let h = rand(rator(concl hth)) in
    let live = List.nth args 3 in
    let fr = find (fun th -> concl th = s2n_esgd_fe_frame_tm) ths in
    let b = mk_var("b", `:int64#num`) in
    let fnov = `(word_sub (esp:int64) (word 32),32)` in
    let mem_nov l = mk_forall(b, mk_imp(
        mk_comb(mk_comb(`MEM:int64#num->
                 (int64#num)list->bool`, b), l),
        mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`, b),
          fnov))) in
    let keep th nov =
      MP (MP (SPECL [`s':armstate`; `esp:int64`] (MATCH_MP
        S2N_ESGD_ALL_NOV_KEEP2 th)) nov) fr in
    (* the contents of the live blocks *)
    let th94 = find (fun th -> match concl th with
        Comb(Comb(Const("ALL",_), Abs(_, Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),st)),_))), l) ->
          st = `s:armstate` && l = mk_comb(live,h)
      | _ -> false) ths in
    let live_nov = find (fun th -> concl th = mem_nov (mk_comb(live,h))) ths in
    ASSUME_TAC(keep th94 live_nov) THEN
    (* the map *)
    (let th21 = find (fun th -> match fst(strip_comb(concl th)) with
         Const("s2n_map_in_gcc13_O2",_) -> true | _ -> false) ths in
     let th21' = REWRITE_RULE[s2n_map_in_gcc13_O2] th21 in
     let pieces = rand(concl th21') in
     let ap26 = find (fun th -> match fst(strip_comb(concl th)) with
         Const("ALL",_) ->
           can (find_term (fun t -> is_const t && fst(dest_const t) =
             "S2N_CHV2_READSET")) (concl th)
       | _ -> false) ths in
     let allf = CONJUNCT1(REWRITE_RULE[S2N_CHV2_READSET; ALL_APPEND] ap26) in
     let win_th = s2n_esgd_discharge asl
       (SPEC s2n_esgd_win_tm (MATCH_MP S2N_ESGD_ALL_FOREIGN_NOV2 allf)) in
     let nov_goal = mem_nov pieces in
     let nov_f = TAC_PROOF((("",win_th)::asl, nov_goal),
       GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_ESGD_NOV_SUB THEN
       EXISTS_TAC `NES:num` THEN REPEAT CONJ_TAC THENL
        [S2N_ESGD_ARI; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th -> if concl th = concl win_th then
           MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC)]) in
     ASSUME_TAC(keep th21' nov_f)));;

(* candidates whose region starts at word_add b (word k0) *)
let s2n_esgd_safe_cands2 asl b =
  mapfilter (fun (_,th) ->
    let (vs,body) = strip_forall(concl th) in
    let rec core t gs =
      if is_imp t then core (rand t) (lhand t :: gs) else (t, rev gs) in
    let (cc,gs) = core body [] in
    match cc with
      Comb(Comb(Const("nonoverlapping",_), pr), win)
        when win = s2n_esgd_win_tm ->
          let (bp,np) = dest_pair pr in
          (match bp with
             Comb(Comb(Const("word_add",_), bb), Comb(Const("word",_), k0)) ->
               let (_,inst,_) = term_match (subtract (frees bb) vs) bb b in
               let vals = map (fun v -> try rev_assoc v inst with Failure _ ->
                 v) vs in
               (SPECL vals th, k0)
           | _ -> failwith "no")
    | _ -> failwith "no") asl;;

let S2N_ESGD_CONT_OFF2 = prove
 (`!(b:int64) k0 k w n. k0 <= k /\ k + w <= k0 + n /\ k < 2 EXP 64
     ==> contained (word_add b (word k),w) (word_add b (word k0),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add b (word k):int64) (word_add b (word k0)) =
                word_sub (word k) (word k0)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word k:int64) (word k0) = word (k - k0)` SUBST1_TAC
    THENL
   [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k - k0) MOD 2 EXP 64 = k - k0` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_ESGD_OFF2_NOV3 = prove
 (`!(b:int64) k0 k w n (e:int64) NES.
     nonoverlapping (word_add b (word k0),n) (word_sub e (word NES),NES) /\
     k0 <= k /\ k + w <= k0 + n /\ k < 2 EXP 64 /\ 0 < NES
     ==> nonoverlapping (word_add b (word k),w) (word_sub e (word NES),NES)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add (b:int64) (word k0)`; `n:num`; `word_sub (e:int64)
    (word NES)`; `NES:num`]
         S2N_ESGD_NOV_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
           THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_add (b:int64) (word k0),n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_CONT_OFF2 THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_ESGD_SAFE_OFF =
  W(fun (asl,g) ->
    let (a,w) = dest_pair (lhand g) in
    let (b,ko) = s2n_esgd_base_off a in
    let nzs = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_neg c && is_eq (rand c) then th else failwith "no") asl in
    let simp th = REWRITE_RULE nzs th in
    let attempts = (match ko with Some _ -> [(b,ko); (a,None)] | None ->
      [(a,None)]) in
    let direct_thunks = List.concat (map (fun (bb,kk) ->
      map (fun (th1,_,_,_) -> fun (g1:goal) ->
        let ev = simp (s2n_esgd_use_safe asl th1) in
        let (_,pr) = dest_comb (rator(concl ev)) in
        let n = snd(dest_pair pr) in
        (match kk with
           Some k ->
             let inst = ISPECL [bb; k; w; n; `esp:int64`; `NES:num`]
               S2N_ESGD_OFF_NOV3 in
             (MATCH_MP_TAC inst THEN CONJ_TAC THENL
               [ACCEPT_TAC ev; CONJ_TAC THENL [S2N_ESGD_LARITH; S2N_ESGD_ARI]])
                 g1
         | None ->
             let inst = ISPECL [bb; w; n; `esp:int64`; `NES:num`]
               S2N_ESGD_BASE_NOV3 in
             (MATCH_MP_TAC inst THEN CONJ_TAC THENL
               [ACCEPT_TAC ev; CONJ_TAC THENL [S2N_ESGD_LARITH; S2N_ESGD_ARI]])
                 g1))
        (s2n_esgd_safe_cands asl bb)) attempts) in
    let second_thunks = (match ko with
        None -> []
      | Some k ->
          map (fun (th1,k0) -> fun (g1:goal) ->
            let ev = simp (s2n_esgd_use_safe asl th1) in
            let (_,pr) = dest_comb (rator(concl ev)) in
            let n = snd(dest_pair pr) in
            let inst = ISPECL [b; k0; k; w; n; `esp:int64`; `NES:num`]
              S2N_ESGD_OFF2_NOV3 in
            (MATCH_MP_TAC inst THEN CONJ_TAC THENL
              [ACCEPT_TAC ev;
               CONJ_TAC THENL [S2N_ESGD_LARITH;
                 CONJ_TAC THENL [S2N_ESGD_LARITH;
                   CONJ_TAC THENL [S2N_ESGD_LARITH; S2N_ESGD_ARI]]]]) g1)
            (s2n_esgd_safe_cands2 asl b)) in
    FIRST (direct_thunks @ second_thunks));;

let S2N_ESGD_SAFE_WIN =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         S2N_ESGD_SAFE_NUM;
         S2N_ESGD_SAFE_OFF];;

let S2N_ESGD_FE_NV =
  FIRST [S2N_ESGD_FE_NOV_REG;
         MATCH_MP_TAC S2N_ESGD_NOV_SUB THEN EXISTS_TAC `NES:num` THEN
         REPEAT CONJ_TAC THENL [S2N_ESGD_ARI; FIRST_ASSUM ACCEPT_TAC;
           S2N_ESGD_SAFE_WIN]];;

(* ------------------------------------------------------------------------- *)
(* The views of the stored ClientHello (they take the memory as a function)  *)
(* are kept by a frame that does not touch the connection and the block of   *)
(* the data.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGD_FE_KEEPALL = prove
 (`!(esp:int64) (s:armstate) (s':armstate).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [SP; X19; X20; X29; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
     ==> !a k. nonoverlapping (a:int64,k) (word_sub esp (word 32),32)
               ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k))
                 s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(S2N_ESGD_FE_BYTES_KEEP) THEN
  DISCH_THEN(MP_TAC o SPECL [`(a:int64,k:num)`; `s:armstate`; `s':armstate`])
    THEN
  ASM_REWRITE_TAC[]);;

let S2N_ESGD_BLOB_KEEP = prove
 (`!(b:int64) md n (s:armstate) (s':armstate) (esp:int64).
     nonoverlapping (b,12) (word_sub esp (word 32),32) /\
     nonoverlapping (md,n) (word_sub esp (word 32),32) /\
     s2n_pch_blob_in_gcc13_O2 b md n (read memory s) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [SP; X19; X20; X29; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
     ==> s2n_pch_blob_gcc13_O2 b (read memory s') =
         s2n_pch_blob_gcc13_O2 b (read memory s) /\
         s2n_pch_blob_in_gcc13_O2 b md n (read memory s') =
         s2n_pch_blob_in_gcc13_O2 b md n (read memory s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_ESGD_FE_KEEPALL th)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (b:int64)) (s':armstate) =
                read (memory :> bytes64 b) (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:int64`; `8`] (ASSUME `!a k. nonoverlapping (a:int64,k)
     (word_sub (esp:int64) (word 32),32)
             ==> read (memory :> bytes(a,k)) (s':armstate) = read (memory :>
               bytes(a,k)) (s:armstate)`)) THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(b:int64,12)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC;
        ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[S2N_ESGD_VAL_BYTES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add (b:int64) (word 8)))
    (s':armstate) =
                read (memory :> bytes32 (word_add b (word 8))) (s:armstate)`
                  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (b:int64) (word 8)`; `4`] (ASSUME `!a k.
     nonoverlapping (a:int64,k) (word_sub (esp:int64) (word 32),32)
             ==> read (memory :> bytes(a,k)) (s':armstate) = read (memory :>
               bytes(a,k)) (s:armstate)`)) THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(b:int64,12)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        REWRITE_TAC[WORD_RULE `word_sub (word_add (b:int64) (word 8)) b = word
          8`;
                    VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
        ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[S2N_ESGD_VAL_BYTES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_pch_blob_gcc13_O2; s2n_pch_blob_in_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `read (memory :> bytes32 (word_add (b:int64) (word 8)))
                  (s:armstate) = word 0` THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_WORD_0; bytelist_clauses];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytelist (read (memory :> bytes64 (b:int64))
    (s:armstate),
                  val (read (memory :> bytes32 (word_add b (word 8))) s)))
                    (s':armstate) =
                read (memory :> bytelist (read (memory :> bytes64 b) s,
                  val (read (memory :> bytes32 (word_add b (word 8))) s))) s`
    ASSUME_TAC THENL
   [MP_TAC(INST [`esp:int64`,`sp:int64`]
      (SPECL [`val (read (memory :> bytes32 (word_add (b:int64) (word 8)))
        (s:armstate))`;
              `read (memory :> bytes64 (b:int64)) (s:armstate)`]
             (assoc "bytelist" S2N_ESGD_KE))) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(md:int64,n:num)` THEN CONJ_TAC THENL
       [UNDISCH_TAC `~(read (memory :> bytes32 (word_add (b:int64) (word 8)))
         (s:armstate) = word 0)` THEN
        UNDISCH_TAC `s2n_pch_blob_in_gcc13_O2 b md n (read memory s)` THEN
        REWRITE_TAC[s2n_pch_blob_in_gcc13_O2; GSYM READ_COMPONENT_COMPOSE] THEN
        MESON_TAC[];
        ONCE_REWRITE_TAC[S2N_ESGD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let s2n_esgd_win32 = `(word_sub (esp:int64) (word 32),32)`;;

let s2n_esgd_nov_off k w =
  (* nonoverlapping (word_add ch (word k), w) F from the structure *)
  let kt = mk_small_numeral k and wt = mk_small_numeral w in
  let th = ISPECL [`ch:int64`; kt; wt; `840`; s2n_esgd_win32] S2N_ESGD_OFF_NOV2
    in
  MP th (CONJ (ASSUME `nonoverlapping (ch:int64,840) (word_sub (esp:int64)
    (word 32),32)`)
              (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th))))));;

(* the blob facts for the three named blobs *)
let S2N_ESGD_PCH_BLOBS =
  MAP_EVERY (fun (off,ai) ->
    let b = mk_comb(mk_comb(`word_add:int64->int64->int64`, `ch:int64`),
                    mk_comb(`word:num->int64`, mk_small_numeral off)) in
    FIRST_ASSUM(fun a4 ->
      match concl a4 with
        Comb(Const("!",_), _) when can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_pch_blob_gcc13_O2")) (concl a4) &&
                                  is_forall (concl a4) && not(is_imp (concl a4)
                                    && false) ->
          ASSUME_TAC(MP (SPEC b a4) (CONJ (s2n_esgd_nov_off off 12)
            (ASSUME(mk_comb(mk_comb(mk_comb(
              mk_comb(`s2n_pch_blob_in_gcc13_O2:int64->int64->num->
                       (int64->byte)->bool`, b), `md:int64`), `n:num`),
            `read memory (s:armstate)`)))))
      | _ -> NO_TAC)) [(784,3);(760,2);(808,1)];;

let s2n_esgd_pch_win = `(word_sub (esp:int64) (word 32),32)`;;

let s2n_esgd_fe_asm =
  ASSUME(mk_comb(mk_comb(subst [`esp:int64`,`sp:int64`] s2n_esgd_fe,
    `s:armstate`), `s':armstate`));;

let s2n_esgd_ke_eq kind args nov =
  let lem = INST [`esp:int64`,`sp:int64`] (SPECL args (assoc kind S2N_ESGD_KE))
    in
  MP (SPECL [`s:armstate`; `s':armstate`] (MP lem nov)) s2n_esgd_fe_asm;;

let S2N_ESGD_PCH_READS =
  W(fun (asl,_) ->
    let e8 = s2n_esgd_ke_eq "bytes8" [`word_add (ch:int64) (word 832)`]
      (s2n_esgd_nov_off 832 1) in
    let er = s2n_esgd_ke_eq "bytelist" [`32`; `word_add (ch:int64) (word 24)`]
      (s2n_esgd_nov_off 24 32) in
    ASSUME_TAC e8 THEN ASSUME_TAC er THEN
    SUBGOAL_THEN `!k. k < 21
       ==> read (memory :> bytes16 (word_add (ch:int64) (word (56 + 24 + 32 *
         k)))) (s':armstate) =
           read (memory :> bytes16 (word_add ch (word (56 + 24 + 32 * k))))
             (s:armstate)`
      ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MP_TAC(INST [`esp:int64`,`sp:int64`]
        (SPEC `word_add (ch:int64) (word (56 + 24 + 32 * k))` (assoc "bytes16"
          S2N_ESGD_KE))) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`ch:int64`; `56 + 24 + 32 * k`; `2`; `840`;
         s2n_esgd_pch_win]
                      S2N_ESGD_OFF_NOV2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
          DISCH_THEN ACCEPT_TAC];
        DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]);;

let s2n_esgd_pch_win = `(word_sub (esp:int64) (word 32),32)`;;

let S2N_ESGD_PCH_LOOP =

  SUBGOAL_THEN `!k. k < 21
      ==> s2n_pch_blob_gcc13_O2 (word_add (ch:int64) (word (56 + 32 * k)))
        (read memory (s':armstate)) =
          s2n_pch_blob_gcc13_O2 (word_add ch (word (56 + 32 * k))) (read memory
            (s:armstate)) /\
          (s2n_pch_blob_in_gcc13_O2 (word_add ch (word (56 + 32 * k))) md n
            (read memory s') <=>
           s2n_pch_blob_in_gcc13_O2 (word_add ch (word (56 + 32 * k))) md n
             (read memory s))`
    ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun a4 ->
      match concl a4 with
        Comb(Const("!",_), Abs(Var("b",_),_)) ->
          MP_TAC(SPEC `word_add (ch:int64) (word (56 + 32 * k))` a4)
      | _ -> NO_TAC) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`ch:int64`; `56 + 32 * k`; `12`; `840`;
         s2n_esgd_pch_win]
                      S2N_ESGD_OFF_NOV2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
          DISCH_THEN ACCEPT_TAC];
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th -> match concl th
          with
            Comb(Const("!",_), Abs(Var("k",_),
              Comb(Comb(Const("==>",_),_),
                Comb(Comb(Const("s2n_pch_blob_in_gcc13_O2",_),_),_)))) -> false
          | Comb(Const("!",_), Abs(Var("k",_), Comb(Comb(Const("==>",_), _),
            r))) ->
              (match fst(strip_comb r) with Const("s2n_pch_blob_in_gcc13_O2",_)
                -> true | _ -> false)
          | _ -> false)) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_ESGD_PCH_KEEP = prove
 (`!(ch:int64) md n (s:armstate) (s':armstate) (esp:int64).
     nonoverlapping (ch,840) (word_sub esp (word 32),32) /\
     nonoverlapping (md,n) (word_sub esp (word 32),32) /\
     s2n_pch_in_gcc13_O2 ch md n (read memory s) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [SP; X19; X20; X29; X30] ,,
      MAYCHANGE [memory :> bytes(word_sub esp (word 32),32)]) s s'
     ==> (s2n_pch_in_gcc13_O2 ch md n (read memory s') <=>
          s2n_pch_in_gcc13_O2 ch md n (read memory s)) /\
         s2n_pch_view_gcc13_O2 ch (read memory s') =
         s2n_pch_view_gcc13_O2 ch (read memory s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b:int64. nonoverlapping (b,12) (word_sub (esp:int64) (word
    32),32) /\
                    s2n_pch_blob_in_gcc13_O2 b md n (read memory (s:armstate))
                ==> s2n_pch_blob_gcc13_O2 b (read memory (s':armstate)) =
                    s2n_pch_blob_gcc13_O2 b (read memory s) /\
                    (s2n_pch_blob_in_gcc13_O2 b md n (read memory s') <=>
                     s2n_pch_blob_in_gcc13_O2 b md n (read memory s))`
    ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`b:int64`; `md:int64`; `n:num`; `s:armstate`; `s':armstate`;
      `esp:int64`]
           S2N_ESGD_BLOB_KEEP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_pch_in_gcc13_O2 ch md n (read memory (s:armstate))` THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2] THEN STRIP_TAC THEN
  S2N_ESGD_PCH_BLOBS THEN S2N_ESGD_PCH_LOOP THEN S2N_ESGD_PCH_READS THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_pch_in_gcc13_O2] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_pch_view_gcc13_O2; GSYM READ_COMPONENT_COMPOSE; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let S2N_ESGD_MEM_EX = prove
 (`!(x:int64#num) l. MEM x l ==> EX (contained x) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  EXISTS_TAC `x:int64#num` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL]);;

(* the data of the stored hello is apart from the window *)
let S2N_ESGD_C2_CDATA =
  SUBGOAL_THEN `~(conn:int64 = word 0)
      ==> nonoverlapping (cdata:int64, val (csize:int32))
                         (word_sub (esp:int64) (word NES),NES)` ASSUME_TAC
                           THENL
   [DISCH_TAC THEN ASM_CASES_TAC `cdata:int64 = word 0` THENL
     [SUBGOAL_THEN `csize:int32 = word 0` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (MP th (ASSUME `~(conn:int64 = word
         0)`))
                                            (ASSUME `cdata:int64 = word 0`)));
        ALL_TAC] THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN
      MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val (csize:int32) <= val (calloc:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (MP th (ASSUME `~(conn:int64 = word
       0)`))
                                          (ASSUME `~(cdata:int64 = word 0)`)));
      ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping (cdata:int64, val (calloc:int32))
                    (word_sub (esp:int64) (word NES),NES)` ASSUME_TAC THENL
     [W(fun (asl,_) ->
        let args = s2n_esgd_am_args asl in
        let hth = s2n_esgd_find_heap_asm asl "heap_repr" in
        let hv = rand(rator(concl hth)) in
        let ex = find (fun th -> match concl th with
            Comb(Comb(Const("==>",_), Comb(Const("~",_), _)),
                 Comb(Comb(Const("==>",_), Comb(Const("~",_), _)),
                      Comb(Comb(Const("MEM",_), _), Comb(_,_)))) -> true
          | _ -> false) (map snd asl) in
        let mem = MP (MP ex (ASSUME `~(conn:int64 = word 0)`)) (ASSUME
          `~(cdata:int64 = word 0)`) in
        let am = find (fun t -> match fst(strip_comb(concl t)) with
                        Const("allocator_model",_) -> true | _ -> false) (map
                          snd asl) in
        let allw = s2n_esgd_findc asl
          (mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`,
                           mk_comb(`nonoverlapping:(int64#num)->
                             (int64#num)->bool`, s2n_esgd_win_tm)),
                   hd args)) in
        let xp = rand(rator(concl mem)) in
        let exth = MP (ISPECL [xp; rand(concl mem)] S2N_ESGD_MEM_EX) mem in
        ACCEPT_TAC(MP (ISPECL (args @ [hv; `s:armstate`; xp; s2n_esgd_win_tm])
          S2N_ESGD_LIVE_NOV)
                      (CONJ am (CONJ hth (CONJ allw exth)))));
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_ESGD_BASE_NOV3 THEN EXISTS_TAC `val (calloc:int32)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_ESGD_ARI];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* C2: the atoms of the precondition.                                        *)
(*                                                                           *)
(* Each atom of the precondition P is carried from s to s' (the transport of *)
(* the facts, with the views of the stored ClientHello by S2N_ESGD_PCH_KEEP) *)
(* and the proof of the part puts the atoms and AP together.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_esgd_is_pch_pair c =
  is_conj c &&
  (match fst(strip_comb (rand c)) with
     Const("s2n_pch_in_gcc13_O2",_) -> true | _ -> false);;

let s2n_esgd_pch_transport nv asl th =
  let a = CONJUNCT1 th and b = CONJUNCT2 th in
  let (_,args) = strip_comb (concl b) in
  let ch = el 0 args and md = el 1 args and n = el 2 args in
  let nov goal = TAC_PROOF((asl, goal), nv) in
  let fnov = `(word_sub (esp:int64) (word 32),32)` in
  let nov_ch = nov (s2n_esgd_mk_nov (mk_pair(ch, `840`)) fnov) in
  let nov_md = nov (s2n_esgd_mk_nov (mk_pair(md, n)) fnov) in
  let keep = MP (ISPECL [ch; md; n; `s:armstate`; `s':armstate`; `esp:int64`]
                        S2N_ESGD_PCH_KEEP)
                (CONJ nov_ch (CONJ nov_md (CONJ b s2n_esgd_fe_asm))) in
  CONJ (TRANS (CONJUNCT2 keep) a) (EQ_MP (SYM (CONJUNCT1 keep)) b);;

let rec s2n_esgd_transport_deep fam nv asl th =
  let c = concl th in
  if s2n_esgd_is_pch_pair c then s2n_esgd_pch_transport nv asl th
  else if is_conj c then
    CONJ (s2n_esgd_transport_deep fam nv asl (CONJUNCT1 th))
         (s2n_esgd_transport_deep fam nv asl (CONJUNCT2 th))
  else if is_forall c then
    let v = fst(dest_forall c) in
    let v' = s2n_esgd_fresh v in
    GEN v' (s2n_esgd_transport_deep fam nv asl (SPEC v' th))
  else if is_imp c then
    let g = lhand c in
    let gths = CONJUNCTS (ASSUME g) in
    let bounds = List.concat(map (fun gth ->
      match concl gth with
        Comb(Comb(Const("<",_), v), n) when n = `36` && is_var v ->
          CONJUNCTS(MP (SPEC v S2N_ESGD_TABLE_BOUNDS) gth)
      | _ -> []) gths) in
    let asl' = map (fun t -> ("",t)) (gths @ bounds) @ asl in
    DISCH g (s2n_esgd_transport_deep fam nv asl' (MP th (ASSUME g)))
  else
    (try s2n_esgd_transport fam nv asl th
     with Failure "s2n_esgd_transport: no reads" -> th);;

let S2N_ESGD_C2_ATOMS =
  W(fun (asl,_) ->
    let atoms = filter (fun (_,th) ->
      let c = concl th in
      free_in `s:armstate` c && not(free_in `s':armstate` c)) asl in
    MAP_EVERY (fun (_,th) ->
      match (try Some (s2n_esgd_transport_deep S2N_ESGD_KE S2N_ESGD_FE_NV asl
        th)
             with Failure _ -> None) with
        Some th' -> ASSUME_TAC th' | None -> ALL_TAC) atoms);;

let S2N_ESGD_C2_SCA =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let th45 = find (fun th -> match fst(strip_comb(concl th)) with
        Const("s2n_sca_data_gcc13_O2",_) -> true | _ -> false) ths in
    let th45' = REWRITE_RULE[s2n_sca_data_gcc13_O2] th45 in
    ASSUME_TAC (s2n_esgd_transport_deep S2N_ESGD_KE S2N_ESGD_FE_NV asl
      th45'));;

let S2N_ESGD_C2_TAC =
  S2N_ESGD_C2_START THEN
  S2N_ESGD_UNFOLD_ASM s2n_esgd_c_ap S2N_ESGD_AP THEN S2N_ESGD_EXPAND_LISTS THEN
  S2N_ESGD_C2_BLOCKS THEN S2N_ESGD_C2_EVIDENCE THEN
  S2N_ESGD_C2_MSG THEN S2N_ESGD_C2_CDATA THEN
  S2N_ESGD_FE_REGIONS THEN S2N_ESGD_C3_REGKEEP THEN S2N_ESGD_C2_HEAPS THEN
  S2N_ESGD_C2_LISTS THEN S2N_ESGD_C2_SCA THEN S2N_ESGD_C2_ATOMS THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[s2n_map_in_gcc13_O2] THEN FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[s2n_sca_data_gcc13_O2] THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_ESGD_C2 = prove(s2n_esgd_c2_stmt, S2N_ESGD_C2_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lemma: the six parts put together.  Its hypotheses are those of the   *)
(* statement of s2n_client_hello_recv (the theorem of the callee, assumed).  *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_ES_CHR_DISCHARGE =
  let parts = [S2N_ESGD_C1; S2N_ESGD_C2; S2N_ESGD_C3; S2N_ESGD_C4;
               S2N_ESGD_C5; S2N_ESGD_C6] in
  prove(S2N_ESGD_DISCHARGE_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST (map (fun part ->
      FIRST_ASSUM(fun hall ->
        ACCEPT_TAC(MP (SPECL s2n_esgd_lvars part) hall))) parts));;
