(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools for the proofs about the image of s2n-tls's libs2n.so (see          *)
(* arm/s2n_tls/README.md), loaded at an address pc that is a multiple of     *)
(* 4096, as the dynamic loader does, and not wrapping around the end of the  *)
(* address space. A function f in the image is at pc + f, with the names    *)
(* for addresses and sizes of the build's layout.ml.                         *)
(*                                                                           *)
(* The image is about 830 KB, several times bigger than the other images in  *)
(* s2n-bignum. As one byte list it takes about a minute to define (and to    *)
(* print), and finding the code of a function in it goes through all the     *)
(* bytes before the function. So here the image is cut into chunks at the    *)
(* starts of the PLT stubs, the functions and the read-only data objects     *)
(* (the list libs2n_layout_chunks of layout.ml), each chunk is a constant    *)
(* defined as its own byte list, and the image is a balanced tree of APPENDs *)
(* of the chunks. The code of a function, and the theorems decoding it at    *)
(* its address in the image, come from its chunk in a number of steps        *)
(* logarithmic in the number of chunks, and only the functions that are      *)
(* simulated are decoded. The decoding theorems have the same form as those  *)
(* of ARM_MK_EXEC_RANGES_RULE for a whole image, so the simulation tactics   *)
(* use them as they are.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/layout.ml";;

(* ------------------------------------------------------------------------- *)
(* Addresses in the image when it is at a multiple of 4096 (as in            *)
(* common/fips203/properties/mlkem_native_image.ml and                       *)
(* arm/proofs/utils/mlkem_native_image.ml of the native-unify branch).       *)
(* ------------------------------------------------------------------------- *)

let ALIGNED_4096_WORD_AND = prove
 (`!x:int64. aligned 4096 x <=> word_and x (word 4095) = word 0`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`x:int64`; `12`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIVIDES_MOD; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x MOD 4096 < 4096`; ARITH_RULE
    `x < 4096 ==> x < 2 EXP 64`]);;

let PAGE_ADD_ALIGNED = prove
 (`!x y:int64.
        word_and x (word 4095) = word 0
        ==> word_and (word_add x y) (word 0xFFFFFFFFFFFFF000) =
            word_add x (word_and y (word 0xFFFFFFFFFFFFF000)) /\
            word_subword (word_add x y) (0,12):(12)word =
            word_subword y (0,12) /\
            word_subword (word_add x y) (4,8):(12)word =
            word_subword y (4,8)`,
  BITBLAST_TAC);;

let ADRP_WITHIN_BOUNDS_ALIGNED = prove
 (`!pc a b.
        aligned 4096 (word pc:int64) /\
        pc + a < 2 EXP 64 /\ pc + b < 2 EXP 64 /\
        a < 2 EXP 32 /\ b < 2 EXP 32
        ==> adrp_within_bounds (word (pc + b)) (word (pc + a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `pc MOD 18446744073709551616 = pc` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  REWRITE_TAC[adrp_within_bounds] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[word_uge; word_ult; word_ule; relational2; VAL_WORD_SUB_CASES;
              VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[ARITH_RULE `(4096 * x + b) DIV 4096 = x + b DIV 4096`] THEN
  MP_TAC(SPECL [`4096`; `a:num`] DIV_MUL_LE) THEN
  MP_TAC(SPECL [`4096`; `b:num`] DIV_MUL_LE) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(x + a DIV 4096) MOD 18014398509481984 = x + a DIV 4096 /\
                (x + b DIV 4096) MOD 18014398509481984 = x + b DIV 4096`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Byte lists. The terms are those of term_of_bytes, but the 256 terms       *)
(* word n are shared, which makes building them several times faster.       *)
(* ------------------------------------------------------------------------- *)

let s2n_bytelist_term =
  let word = `word:num->byte` and nil = `NIL:byte list`
  and cons = `CONS:byte->byte list->byte list` in
  let bt = Array.init 256 (fun i -> mk_comb(word, mk_numeral(num i))) in
  fun (b:bytes) lo hi ->
    let rec go i acc =
      if i < lo then acc else
      go (i - 1)
         (mk_comb(mk_comb(cons, bt.(Char.code(Bytes.get b i))), acc)) in
    go (hi - 1) nil;;

(* ------------------------------------------------------------------------- *)
(* The chunked image. define_chunked_image name file chunks defines          *)
(* <name>_mc as a balanced tree of APPENDs of the bytes of the code of the   *)
(* assembled transcription file cut at the chunks (cname,lo,hi) (which must  *)
(* cover the image without gaps). It is one definition, made in a few        *)
(* seconds; a constant <name>_<cname>_mc for a chunk, with the bytes lo to   *)
(* hi, is only defined when the rules below need it, and the lengths of the *)
(* parts of the tree are only proved when they are needed. The result is a  *)
(* handle (so that the toplevel prints nothing big); the rules take it.      *)
(* ------------------------------------------------------------------------- *)

type s2n_image_tree =
    S2n_leaf of int
  | S2n_node of s2n_image_tree * s2n_image_tree * term * int * int *
               thm option ref;;
    (* left, right, the APPEND term, lo, hi,                     *)
    (* |- LENGTH (APPEND l r) = hi - lo once proved               *)

type s2n_chunk = {
  c_name : string; c_lo : int; c_hi : int; c_term : term;
  c_len : thm option ref;             (* |- LENGTH <bytes> = hi - lo *)
  c_def : thm option ref };;          (* |- <name>_<cname>_mc = <bytes> *)

type s2n_image = {
  s2n_name : string;
  s2n_def : thm;                       (* |- <name>_mc = <tree> *)
  s2n_length : thm option ref;         (* |- LENGTH <name>_mc = size *)
  s2n_chunks : s2n_chunk array;
  s2n_index : (string, int) Hashtbl.t;
  s2n_tree : s2n_image_tree;
  s2n_exec_cache : (string, (int * thm) list) Hashtbl.t };;

type s2n_image_handle = S2n_image of string;;

let s2n_images = (Hashtbl.create 4 : (string, s2n_image) Hashtbl.t);;

let s2n_image_get (S2n_image name) =
  try Hashtbl.find s2n_images name
  with Not_found -> failwith ("no s2n image " ^ name);;

let define_chunked_image =
  let app_tm = `APPEND:byte list->byte list->byte list` in
  fun name file chunks ->
    let bytes = load_elf_contents_arm file in
    let n = Bytes.length bytes in
    let _ = itlist (fun (c,lo,hi) prev ->
              if lo <> prev || hi < lo then
                failwith ("define_chunked_image: chunk " ^ c ^
                          " is not contiguous")
              else hi) (rev chunks) 0 in
    let last = match rev chunks with (_,_,hi)::_ -> hi | [] -> 0 in
    if last <> n then
      failwith (Printf.sprintf
        "define_chunked_image: chunks end at 0x%x, image size 0x%x"
        last n) else
    let arr = Array.of_list (map (fun (c,lo,hi) ->
      { c_name = c; c_lo = lo; c_hi = hi;
        c_term = s2n_bytelist_term bytes lo hi;
        c_len = ref None; c_def = ref None }) chunks) in
    let index = Hashtbl.create 4096 in
    Array.iteri (fun i c -> Hashtbl.replace index c.c_name i) arr;
    let tree_tm = function
        S2n_leaf i -> arr.(i).c_term | S2n_node(_,_,t,_,_,_) -> t in
    let rec build i j =
      if j - i = 1 then S2n_leaf i else
      let k = (i + j) / 2 in
      let l = build i k and r = build k j in
      S2n_node(l, r, mk_comb(mk_comb(app_tm, tree_tm l), tree_tm r),
               arr.(i).c_lo, arr.(j - 1).c_hi, ref None) in
    let tree = build 0 (Array.length arr) in
    let def = define_word_list (name ^ "_mc") (tree_tm tree) in
    Hashtbl.replace s2n_images name
      { s2n_name = name; s2n_def = def; s2n_length = ref None;
        s2n_chunks = arr; s2n_index = index; s2n_tree = tree;
        s2n_exec_cache = Hashtbl.create 64 };
    S2n_image name;;

(* The length of a part of the tree, proved on first use *)

let S2N_IMAGE_TREE_LENGTH =
  let len_tm = `LENGTH:byte list->num` and plus_tm = `(+):num->num->num` in
  let lapp = ISPECL [`l1:byte list`; `l2:byte list`] LENGTH_APPEND in
  let rec length img t =
    match t with
      S2n_leaf i ->
        let c = img.s2n_chunks.(i) in
        (match !(c.c_len) with Some th -> th | None ->
         let th = LENGTH_CONV (mk_comb(len_tm, c.c_term)) in
         c.c_len := Some th; th)
    | S2n_node(l,r,tm,_,_,memo) ->
        (match !memo with Some th -> th | None ->
         let lt = lhand tm and rt = rand tm in
         let th1 = INST [lt,`l1:byte list`; rt,`l2:byte list`] lapp in
         let th2 = TRANS th1 (MK_COMB(AP_TERM plus_tm (length img l),
                                      length img r)) in
         let th3 = CONV_RULE (RAND_CONV NUM_ADD_CONV) th2 in
         memo := Some th3; th3) in
  length;;

let s2n_image_length h =
  let img = s2n_image_get h in
  match !(img.s2n_length) with Some th -> th | None ->
  let th = TRANS (AP_TERM `LENGTH:byte list->num` img.s2n_def)
                 (S2N_IMAGE_TREE_LENGTH img img.s2n_tree) in
  img.s2n_length := Some th; th;;

let s2n_image_def h = (s2n_image_get h).s2n_def;;

(* The constant for a chunk, defined on first use *)

let s2n_chunk_def h c =
  let img = s2n_image_get h in
  let i = try Hashtbl.find img.s2n_index c
          with Not_found -> failwith ("s2n_chunk_def: no chunk " ^ c) in
  let ch = img.s2n_chunks.(i) in
  match !(ch.c_def) with Some th -> th | None ->
  let th = define_word_list (img.s2n_name ^ "_" ^ c ^ "_mc") ch.c_term in
  ch.c_def := Some th; th;;

(* ------------------------------------------------------------------------- *)
(* The path to a chunk: the theorem                                          *)
(*                                                                           *)
(*   |- !s pc. aligned_bytes_loaded s (word pc) <name>_mc                    *)
(*             ==> aligned_bytes_loaded s (word (pc + lo)) <chunk>           *)
(*                                                                           *)
(* for a chunk of code, whose start is a multiple of 4, where <chunk> is the *)
(* chunk's constant, and the same with bytes_loaded in the conclusion for   *)
(* any chunk (S2N_IMAGE_DATA_RULE).                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_IMAGE_CHUNK_RULES =
  let left_th = prove
   (`!s pc l1 l2. aligned_bytes_loaded s pc (APPEND l1 l2:byte list)
                  ==> aligned_bytes_loaded s pc l1`,
    REWRITE_TAC[aligned_bytes_loaded_append_left])
  and right_th = prove
   (`!s pc l1 l2 n.
        LENGTH l1 = n /\ 4 divides n
        ==> aligned_bytes_loaded s (word pc) (APPEND l1 l2:byte list)
            ==> aligned_bytes_loaded s (word(pc + n)) l2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[aligned_bytes_loaded_append; WORD_ADD])
  and bleft_th = prove
   (`!s pc l1 l2. bytes_loaded s pc (APPEND l1 l2:byte list)
                  ==> bytes_loaded s pc l1`,
    SIMP_TAC[bytes_loaded_append])
  and bright_th = prove
   (`!s pc l1 l2 n.
        LENGTH l1 = n
        ==> bytes_loaded s (word pc) (APPEND l1 l2:byte list)
            ==> bytes_loaded s (word(pc + n)) l2`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[bytes_loaded_append; WORD_ADD])
  and abl_th = prove
   (`!s pc l. aligned_bytes_loaded s pc (l:byte list) ==> bytes_loaded s pc l`,
    SIMP_TAC[aligned_bytes_loaded])
  and assoc_conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM ADD_ASSOC] THENC
    DEPTH_CONV NUM_ADD_CONV
  and s_tm = `s:armstate` and pc_tm = `pc:num`
  and div_tm = `(divides):num->num->bool` in
  let term_of = function
      S2n_leaf _ -> failwith "term_of" | S2n_node(_,_,t,_,_,_) -> t in
  let rule aligned h c =
    let img = s2n_image_get h in
    let i = try Hashtbl.find img.s2n_index c
            with Not_found ->
              failwith ("S2N_IMAGE_CHUNK_RULE: no chunk " ^ c) in
    let clo = img.s2n_chunks.(i).c_lo in
    let abl = ASSUME (list_mk_comb
      (`aligned_bytes_loaded:armstate->int64->byte list->bool`,
       [s_tm; `word pc:int64`; lhs(concl img.s2n_def)])) in
    let start = if aligned then abl else
                MP (ISPECL [s_tm; `word pc:int64`; lhs(concl img.s2n_def)]
                           abl_th) abl in
    let start = EQ_MP (AP_TERM (rator(concl start)) img.s2n_def) start in
    let rec down t th =
      match t with
        S2n_leaf _ -> th
      | S2n_node(l,r,tm,_,_,_) ->
          let lt = lhand tm and rt = rand tm in
          let lhi = match l with S2n_leaf j -> img.s2n_chunks.(j).c_hi
                               | S2n_node(_,_,_,_,hi,_) -> hi in
          if clo < lhi then
            let th' = MP (ISPECL [s_tm; rand(rator(concl th)); lt; rt]
                            (if aligned then left_th else bleft_th)) th in
            down l th'
          else
            let p = rand(rand(rator(concl th))) in
            let lth = S2N_IMAGE_TREE_LENGTH img l in
            let n = rand(concl lth) in
            let hyps = if aligned then
                CONJ lth (EQT_ELIM(DIVIDES_CONV
                           (mk_comb(mk_comb(div_tm,`4`), n))))
              else lth in
            let th1 = MP (ISPECL [s_tm; p; lt; rt; n]
                            (if aligned then right_th else bright_th)) hyps in
            let th2 = MP th1 th in
            let th3 =
              CONV_RULE (RATOR_CONV(RAND_CONV(RAND_CONV assoc_conv))) th2 in
            down r th3 in
    let th = down img.s2n_tree start in
    (* Replace the bytes of the chunk by its constant *)
    let cdef = s2n_chunk_def h c in
    let th' = CONV_RULE (RAND_CONV (REWR_CONV (SYM cdef))) th in
    let _ = term_of in
    GENL [s_tm; pc_tm] (DISCH_ALL th') in
  rule true, rule false;;

let S2N_IMAGE_CODE_RULE = fst S2N_IMAGE_CHUNK_RULES
and S2N_IMAGE_DATA_RULE = snd S2N_IMAGE_CHUNK_RULES;;

(* ------------------------------------------------------------------------- *)
(* S2N_IMAGE_EXEC_RULE h [c1;...;ck] decodes the chunks c1,...,ck (the       *)
(* functions or PLT stubs to be simulated) and gives the pair               *)
(*                                                                           *)
(*   |- LENGTH <name>_mc = size,                                             *)
(*   arr: thm option array                                                   *)
(*                                                                           *)
(* where arr.(k), for the address k of an instruction of a chunk, is         *)
(*                                                                           *)
(*   |- !s pc. aligned_bytes_loaded s (word pc) <name>_mc                    *)
(*             ==> arm_decode s (word (pc + k)) <instruction>                *)
(*                                                                           *)
(* as from ARM_MK_EXEC_RANGES_RULE. The decoding of each chunk is cached.    *)
(* ------------------------------------------------------------------------- *)

let S2N_IMAGE_EXEC_RULE =
  let assoc_conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM ADD_ASSOC] THENC
    DEPTH_CONV NUM_ADD_CONV
  and s_tm = `s:armstate` and pc_tm = `pc:num`
  and plus_tm = `(+):num->num->num` in
  fun h cs ->
    let img = s2n_image_get h in
    let lenth = s2n_image_length h in
    let size = dest_small_numeral(rand(concl lenth)) in
    let arr = Array.make size None in
    List.iter (fun c ->
      let entries =
        try Hashtbl.find img.s2n_exec_cache c with Not_found ->
        let i = try Hashtbl.find img.s2n_index c
                with Not_found ->
                  failwith ("S2N_IMAGE_EXEC_RULE: no chunk " ^ c) in
        let lo = img.s2n_chunks.(i).c_lo in
        let code = SPECL [s_tm; pc_tm] (S2N_IMAGE_CODE_RULE h c) in
        let _,carr = ARM_MK_EXEC_RULE (s2n_chunk_def h c) in
        let es = ref [] in
        Array.iteri (fun k opt -> match opt with
            None -> ()
          | Some th ->
              let pclo = mk_binop plus_tm pc_tm (mk_small_numeral lo) in
              let th1 = SPECL [s_tm; pclo] th in
              let th2 = IMP_TRANS code th1 in
              let th3 = CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV
                          (fun t -> if is_binop plus_tm t &&
                                       is_binop plus_tm (lhand t)
                                    then assoc_conv t else failwith "")))
                          th2 in
              es := (lo + k, GENL [s_tm; pc_tm] th3) :: !es) carr;
        Hashtbl.replace img.s2n_exec_cache c !es; !es in
      List.iter (fun (k,th) -> arr.(k) <- Some th) entries) cs;
    lenth, arr;;
