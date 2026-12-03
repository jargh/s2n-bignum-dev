(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* A report on the contract hypotheses of the statements proved in a         *)
(* session, for the end of a link file (after relative_report ()).           *)
(*                                                                           *)
(* relative_close discharges the assumptions of a theorem (the statements    *)
(* given to assume_spec) with their proofs. A statement can also take a      *)
(* contract as an antecedent: a predicate, defined in a spec file, that      *)
(* states the behaviour of a callee (an ensures, under quantifiers and       *)
(* implications) for parameters such as its address, its stack window and    *)
(* the regions it may change. The link does not check such antecedents: the  *)
(* theorem holds of every callee that meets the contract, and says nothing   *)
(* about the code if the actual callee does not meet it. A contract is met   *)
(* where a theorem of the session concludes it (a discharge lemma), usually  *)
(* derived from the proved theorem of the callee.                            *)
(*                                                                           *)
(* contract_report () prints, for the statements of relative_contracts that  *)
(* have a proof, every constant in their antecedents that is a contract,     *)
(* with the statements that assume it and its discharge lemmas, then counts  *)
(* of the contracts with and without a lemma. The terms are:                 *)
(*                                                                           *)
(*  - A contract is a constant whose type is a predicate (its last range is  *)
(*    bool) and whose definition (in definitions()) has ensures, ensures_n   *)
(*    or ensures2 in its right-hand side, or another contract (bundles, and  *)
(*    contracts stated on others, such as the generalized forms of           *)
(*    s2n_extension_send_gen_spec.ml). It also finds the contracts built in  *)
(*    OCaml from a statement, which a search of the spec files for           *)
(*    "ensures" misses (e.g. s2n_call_secret_callbacks_xcontract_gcc13_O2).  *)
(*    Contracts of the build are those whose names end in _gcc13_O2:         *)
(*    functions of the image and callbacks (of the image or of the           *)
(*    application). The others are contracts of library functions reached    *)
(*    through the PLT (contracts.ml, crypto_*_contracts.ml,                  *)
(*    utils/alloc_contract.ml and the ones of some spec files, such as       *)
(*    s2n_alpns_strlen_contract), which no lemma is expected to meet.        *)
(*                                                                           *)
(*  - The antecedents of a statement are the left sides of the implications  *)
(*    of its spine, under its universal quantifiers. A statement assumes a   *)
(*    contract if the contract occurs anywhere in an antecedent (also under  *)
(*    ~(f = word 0) ==> ..., ALL or quantifiers).                            *)
(*                                                                           *)
(*  - A discharge lemma of a contract c is a theorem of the session (a       *)
(*    value of type thm of the toplevel, as update_database finds them, or   *)
(*    a proved statement) whose conclusion, with the universal quantifiers,  *)
(*    implications and conjunctions of its spine stripped, has an            *)
(*    application of c as one of its parts, unless an antecedent on the way  *)
(*    has c too (a lemma from c itself, e.g. one that widens the stack       *)
(*    window). Lemmas are listed with the contracts of the build that their  *)
(*    antecedents have ("from": lemmas that lift one contract to another).   *)
(*                                                                           *)
(*  - A lemma counts if its assumptions are statements whose proofs can be   *)
(*    closed (as relative_close would close them) and its instance is not    *)
(*    vacuous. The others are marked "not closed" (e.g. a lemma assumed in   *)
(*    a spec file whose proof file is not loaded) or "any address": the      *)
(*    first argument of c (the address of the callee, in the callback        *)
(*    contracts) is a variable of type int64 that the antecedents do not     *)
(*    mention, so that the lemma holds whatever code is at that address      *)
(*    (lemmas for a NULL connection, or for a region that overlaps the       *)
(*    image, which the users need on paths without the call).                *)
(*                                                                           *)
(* The lemmas are found by the form of their conclusions: whether they meet  *)
(* the instances that the users assume (the callback addresses, windows and  *)
(* contents) is not checked. Names of theorems are printed without the       *)
(* suffix _GCC13_O2_IMAGE_SUBROUTINE_CORRECT. contract_report_users "c"      *)
(* prints all the statements that assume the contract c (the report          *)
(* abbreviates the long lists of the contracts of library functions).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;

(* ------------------------------------------------------------------------- *)
(* Output: lines, and lists of words wrapped at 79 characters.               *)
(* ------------------------------------------------------------------------- *)

let contract_report_print s =
  Format.print_string s; Format.print_newline();;

let contract_report_wrap p words =
  let ind = String.make (String.length p) ' ' in
  let rec go line fresh words =
    match words with
      [] -> if not fresh then contract_report_print line
    | w::ws ->
        if fresh then go (line ^ w) false ws
        else if String.length line + 1 + String.length w > 79 then
          (contract_report_print line; go (ind ^ w) false ws)
        else go (line ^ " " ^ w) false ws in
  go p true words;;

let rec contract_report_commas l =
  match l with
    [] -> []
  | [w] -> [w]
  | w::ws -> (w ^ ",")::contract_report_commas ws;;

let contract_report_ends s n =
  let k = String.length n and m = String.length s in
  k >= m && String.sub n (k - m) m = s;;

let contract_report_short n =
  let sfx = "_GCC13_O2_IMAGE_SUBROUTINE_CORRECT" in
  let k = String.length n and m = String.length sfx in
  if k > m && contract_report_ends sfx n then String.sub n 0 (k - m) else n;;

let contract_report_upper n =
  n <> "" &&
  (let ch = String.get n 0 in ch >= 'A' && ch <= 'Z');;

(* ------------------------------------------------------------------------- *)
(* Terms: the names of the constants in a list of terms (without             *)
(* repetitions), a fingerprint of a statement that depends neither on the    *)
(* names of its variables nor on its leading quantifiers (so that a theorem  *)
(* |- t and its recorded contract !frees. t get the same one), the           *)
(* antecedents of the spine of a statement, and the parts of a conclusion    *)
(* with the antecedents above them.                                          *)
(* ------------------------------------------------------------------------- *)

let contract_report_consts tms =
  let seen = Hashtbl.create 64 in
  let rec go acc tm =
    match tm with
      Const(c,_) ->
        if Hashtbl.mem seen c then acc else (Hashtbl.add seen c (); c::acc)
    | Var(_,_) -> acc
    | Comb(f,x) -> go (go acc f) x
    | Abs(_,b) -> go acc b in
  List.rev (itlist (fun tm acc -> go acc tm) (List.rev tms) []);;

let contract_report_fp tm =
  let step h k = (31 * h + k) land max_int in
  let rec go h tm =
    match tm with
      Var(_,_) -> step h 1
    | Const(c,_) -> step h (Hashtbl.hash c)
    | Comb(f,x) -> go (go (step h 2) f) x
    | Abs(_,b) -> go (step h 3) b in
  go 0 (snd(strip_forall tm));;

let contract_report_ants tm =
  let rec go acc tm =
    let tm = snd(strip_forall tm) in
    if is_imp tm then let a,b = dest_imp tm in go (a::acc) b
    else List.rev acc in
  go [] tm;;

let contract_report_parts tm =
  let rec go ants tm acc =
    let tm = snd(strip_forall tm) in
    if is_imp tm then let a,b = dest_imp tm in go (a::ants) b acc
    else if is_conj tm then
      let l,r = dest_conj tm in go ants l (go ants r acc)
    else (ants,tm)::acc in
  go [] tm [];;

(* ------------------------------------------------------------------------- *)
(* The data of the report: the number of proved statements; for each         *)
(* contract in their antecedents, its name, whether it is a contract of the  *)
(* build, the statements that assume it and its lemmas (name, the contracts  *)
(* of the build it is from, whether it counts, whether it can be closed,     *)
(* whether it holds for any address); the contracts of the build that have   *)
(* lemmas but no user, in the same form; and the statements that have an     *)
(* ensures in an antecedent outside any contract.                            *)
(* ------------------------------------------------------------------------- *)

let contract_report_data () =
  let markers = ["ensures"; "ensures_n"; "ensures2"] in
  let build c = contract_report_ends "_gcc13_O2" c in
  (* Contracts, from the right-hand sides of the basic definitions.          *)
  let deftbl = Hashtbl.create 4096 in
  List.iter (fun th ->
      try let l,r = dest_eq(concl th) in
          Hashtbl.replace deftbl (fst(dest_const l)) r
      with Failure _ -> ())
    (definitions());
  let memo = Hashtbl.create 1024 in
  let rec range ty =
    match ty with Tyapp("fun",[_;r]) -> range r | _ -> ty in
  let rec is_contract c =
    try Hashtbl.find memo c with Not_found ->
    Hashtbl.replace memo c false;
    let r =
      (try range(get_const_type c) = bool_ty with Failure _ -> false) &&
      (try let cs = contract_report_consts [Hashtbl.find deftbl c] in
           exists (fun d -> mem d markers) cs || exists is_contract cs
       with Not_found -> false) in
    Hashtbl.replace memo c r; r in
  let contracts_of tms = filter is_contract (contract_report_consts tms) in
  (* The stated contracts (statements), found by fingerprint and aconv.      *)
  let entries = List.rev !relative_contracts in
  let ftbl = Hashtbl.create 4096 in
  List.iter (fun ((s,_,_) as e) -> Hashtbl.add ftbl (contract_report_fp s) e)
    entries;
  let entry_of_stmt tm =
    match Hashtbl.find_all ftbl (contract_report_fp tm) with
      [] -> None
    | l -> let ctm = relative_contract_of tm in
           try Some(find (fun (s,_,_) -> aconv s ctm) l)
           with Failure _ -> None in
  let entry_of_hyp h =
    match entry_of_stmt h with
      Some e -> Some e
    | None -> relative_find_contract h in
  (* The theorems of the toplevel, and the names of the statements.          *)
  update_database();
  let named = !theorems in
  let names = ref [] in
  List.iter (fun (n,th) ->
      match entry_of_stmt (concl th) with
        Some(s,_,_) ->
          (try let n0 = List.assq s !names in
               if not (contract_report_upper n0) && contract_report_upper n
               then names := (s,n)::filter (fun (s',_) -> not(s' == s)) !names
           with Not_found -> names := (s,n)::(!names))
      | None -> ())
    named;
  let k = ref 0 in
  let entry_names =
    map (fun (s,_,_) ->
          incr k;
          s,(try contract_report_short (List.assq s !names)
             with Not_found -> "(statement "^string_of_int !k^")"))
        entries in
  let name_of s = List.assq s entry_names in
  (* Whether the assumptions of a theorem are statements whose proofs can be *)
  (* closed (one proof after another is tried, as relative_close does).      *)
  let okm = ref [] in
  let rec closable_entry visiting (s,p,c) =
    match !c with
      Some _ -> true
    | None ->
        try List.assq s !okm with Not_found ->
        if List.memq s visiting then false else
        let r = exists (fun th -> forall (closable_hyp (s::visiting)) (hyp th))
                       !p in
        okm := (s,r)::(!okm); r
  and closable_hyp visiting h =
    match entry_of_hyp h with
      Some e -> closable_entry visiting e
    | None -> false in
  let closable th = forall (closable_hyp []) (hyp th) in
  (* The users: the proved statements and the contracts they assume.         *)
  let proved = filter (fun (_,p,_) -> !p <> []) entries in
  let uses =
    map (fun (s,_,_) ->
          let cs = contract_report_consts (contract_report_ants s) in
          name_of s,filter is_contract cs,exists (fun d -> mem d markers) cs)
        proved in
  (* The lemmas, from the theorems of the toplevel and the proved statements *)
  (* that have no name there.                                                *)
  let candidates =
    map (fun (n,th) -> contract_report_short n,th) named @
    mapfilter (fun (s,p,_) ->
                 if exists (fun (s',_) -> s' == s) !names then fail()
                 else (name_of s,hd(!p)))
              proved in
  let lemmas = ref [] in
  let seen c n th =
    exists (fun (c',(n',th',_,_,_)) -> c' = c && (n' = n || th' == th))
           !lemmas in
  let any_address ants args =
    match args with
      a::_ -> is_var a && type_of a = `:int64` &&
              not(exists (vfree_in a) ants)
    | [] -> false in
  List.iter (fun (n,th) ->
      List.iter (fun (ants,atom) ->
          match strip_comb atom with
            Const(c,_),args when is_contract c ->
              let acs = contracts_of ants in
              if mem c acs || seen c n th then ()
              else lemmas := (c,(n,th,filter build acs,closable th,
                                 any_address ants args))::(!lemmas)
          | _ -> ())
        (contract_report_parts (concl th)))
    candidates;
  let lemmas = List.rev !lemmas in
  let used = setify (itlist (fun (_,cs,_) acc -> cs @ acc) uses []) in
  let lemmas_of c =
    sort (fun (n,_,_,_,_) (n',_,_,_,_) -> n <= n')
     (mapfilter (fun (c',(n,_,f,ok,v)) ->
                   if c' = c then (n,f,ok && not v,ok,v) else fail())
                lemmas) in
  let data =
    map (fun c ->
          c,build c,
          sort (<=) (mapfilter (fun (n,cs,_) -> if mem c cs then n else fail())
                               uses),
          lemmas_of c)
        used in
  let orphans =
    map (fun c -> c,true,[],lemmas_of c)
        (filter (fun c -> build c && not(mem c used))
                (setify (map fst lemmas))) in
  let inline = sort (<=) (mapfilter (fun (n,_,b) -> if b then n else fail())
                                    uses) in
  length proved,data,orphans,inline;;

(* ------------------------------------------------------------------------- *)
(* The report.                                                               *)
(* ------------------------------------------------------------------------- *)

let contract_report_lemma (n,f,_,ok,v) =
  contract_report_wrap "  lemma "
   ([n] @ (if f = [] then [] else "from"::contract_report_commas f) @
    (if ok then [] else ["[not closed]"]) @
    (if v then ["[any address]"] else []));;

let contract_report_entry (c,b,users,lms) =
  let nu = length users and nl = length lms in
  contract_report_print
   (c^": "^string_of_int nu^(if nu = 1 then " user, " else " users, ")^
    string_of_int nl^(if nl = 1 then " lemma" else " lemmas"));
  (if b || nu <= 12 then
     contract_report_wrap "  users: " (contract_report_commas users)
   else
     contract_report_print
      ("  users: "^string_of_int nu^" statements (contract_report_users \""^
       c^"\")"));
  do_list contract_report_lemma lms;;

let contract_report () =
  let np,data,orphans,inline = contract_report_data () in
  let ok (_,_,ok,_,_) = ok in
  let bdata = filter (fun (_,b,_,_) -> b) data
  and edata = filter (fun (_,b,_,_) -> not b) data in
  contract_report_print
   ("contract_report: the contracts in the antecedents of the "^
    string_of_int np^" proved statements");
  contract_report_print
   "(theorem names without _GCC13_O2_IMAGE_SUBROUTINE_CORRECT)";
  contract_report_print "";
  contract_report_print
   "Contracts of the build (functions of the image, callbacks):";
  do_list contract_report_entry bdata;
  contract_report_print "";
  contract_report_print
   "Contracts of library functions (no lemma expected):";
  do_list contract_report_entry edata;
  contract_report_print "";
  (if orphans <> [] then
    (contract_report_print
      "Contracts of the build with lemmas but no user in this session:";
     do_list contract_report_entry orphans;
     contract_report_print ""));
  let with_lemma = filter (fun (_,_,_,l) -> exists ok l) bdata in
  let reduced =
    filter (fun (_,_,_,l) -> forall (fun (_,f,ok,_,_) -> not ok || f <> []) l)
           with_lemma in
  let without = filter (fun (_,_,_,l) -> not(exists ok l)) bdata in
  contract_report_print
   ("contract_report: "^string_of_int(length bdata)^
    " contracts of the build are assumed: "^
    string_of_int(length with_lemma)^" with a discharge lemma ("^
    string_of_int(length reduced)^
    " of them only by lemmas from other contracts of the build), "^
    string_of_int(length without)^" without"^
    (if without = [] then "" else ":"));
  contract_report_wrap "  "
   (contract_report_commas(map (fun (c,_,_,_) -> c) without));
  contract_report_print
   ("contract_report: "^string_of_int(length edata)^
    " contracts of library functions are assumed");
  contract_report_print
   ("contract_report: "^string_of_int(length orphans)^
    " contracts of the build have lemmas but no user"^
    (if orphans = [] then "" else ":"));
  contract_report_wrap "  "
   (contract_report_commas(map (fun (c,_,_,_) -> c) orphans));
  contract_report_print
   ("contract_report: "^string_of_int(length inline)^
    " proved statements have an ensures in an antecedent outside a"^
    " contract"^(if inline = [] then "" else ":"));
  contract_report_wrap "  " (contract_report_commas inline);;

let contract_report_users c =
  let _,data,_,_ = contract_report_data () in
  let users =
    try let _,_,u,_ = find (fun (c',_,_,_) -> c' = c) data in u
    with Failure _ -> [] in
  contract_report_print
   (c^": "^string_of_int(length users)^" proved statements assume it");
  contract_report_wrap "  " (contract_report_commas users);;
