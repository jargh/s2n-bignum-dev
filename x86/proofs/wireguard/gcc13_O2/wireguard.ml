(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The code and read-only data of the WireGuard handshake image for x86-64   *)
(* compiled by gcc 13 with -O2 from Linux 6.18.64 (see wireguard/README.md), *)
(* as one image, with a function f in it at pc + f for the address pc of    *)
(* the image, with the names for the addresses and sizes in the binary that  *)
(* are listed in layout.ml. Unlike the AArch64 image, it only works at the   *)
(* address wireguard_base (0x400000) that it is linked for, since some of    *)
(* the code gives the addresses of the image or its data as immediate        *)
(* operands as well as relative to the instruction pointer (the kernel's     *)
(* code model). The theorems for the functions with such code assume         *)
(* wireguard_linked pc below; the others hold wherever the image is.         *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/wireguard/gcc13_O2/layout.ml";;
needs "x86/proofs/utils/wireguard.ml";;

let wireguard_gcc13_O2_mc = define_from_elf
  "wireguard_gcc13_O2_mc" "x86/wireguard/gcc13_O2/wireguard.o";;

let LENGTH_WIREGUARD_GCC13_O2_MC =
  CONV_RULE(RAND_CONV LENGTH_CONV)
   (AP_TERM `LENGTH:byte list->num` wireguard_gcc13_O2_mc);;

(* The image has the size given in the layout file.                          *)

let () =
  if dest_small_numeral(rhs(concl LENGTH_WIREGUARD_GCC13_O2_MC)) <>
     layout "wireguard_size"
  then failwith "The size of the image is not wireguard_size";;

(* ------------------------------------------------------------------------- *)
(* The image at the address that it is linked for. This is a predicate       *)
(* rather than the equation pc = wireguard_base in the theorems, so that the *)
(* simulation, which rewrites with the assumptions, keeps the addresses      *)
(* relative to pc. WG_ABS_ADDR_TAC then rewrites each absolute address word  *)
(* k of the image or its data (from wireguard_base up to the end of the      *)
(* data) in the facts about the current state, as the simulation of an      *)
(* immediate operand gives it, to word(pc + (k - wireguard_base)), using the *)
(* assumption wireguard_linked pc.                                           *)
(* ------------------------------------------------------------------------- *)

let wireguard_linked = new_definition
 `wireguard_linked (pc:num) <=> pc = wireguard_base`;;

let WG_ABS_ADDR_TAC : tactic =
  let base = layout "wireguard_base" in
  let top = base + layout "wireguard_data" + layout "wireguard_data_size" in
  let ltm = `wireguard_linked pc` and int64_ty = `:int64` in
  fun (asl,w as gl) ->
    let pcth =
      try REWRITE_RULE[wireguard_linked]
            (snd(find (fun (_,th) -> concl th = ltm) asl))
      with Failure _ -> failwith "WG_ABS_ADDR_TAC: no wireguard_linked pc" in
    let isabs t =
      match t with
        Comb(Const("word",Tyapp("fun",[_;ty])),n) ->
          ty = int64_ty && is_numeral n &&
          (let k = dest_numeral n in k >=/ num base && k </ num top)
      | _ -> false in
    let s = rand w in
    let cur th =
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),s')),_) -> s' = s
      | _ -> false in
    let tms = setify(itlist (fun (_,th) acc ->
      if cur th then find_terms isabs (rand(concl th)) @ acc else acc)
      asl []) in
    let eq t =
      let k = dest_small_numeral(rand t) in
      let r = mk_comb(`word:num->int64`,
                mk_binop `(+):num->num->num` `pc:num`
                         (mk_small_numeral(k - base))) in
      SYM((REWRITE_CONV[pcth] THENC NUM_REDUCE_CONV) r) in
    if tms = [] then ALL_TAC gl else
    let eqs = map eq tms in
    RULE_ASSUM_TAC(fun th -> if cur th then REWRITE_RULE eqs th else th) gl;;
