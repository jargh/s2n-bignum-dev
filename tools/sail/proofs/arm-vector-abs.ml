(* Agreement for all seven public ABS_VEC and NEG_VEC geometries. In
   particular, the most-negative signed lane is included: mathematical abs
   and negation are truncated back to the lane width by actual source
   integer slicing, matching iword and word_neg. Vector31 and every
   overlap are included. No decoder/access-fault claim is made. *)
needs "tools/sail/proofs/report.ml";;
loadt "tools/sail/_build/arm-vector-abs.ml";;

(* The source negates the signed lane value as an integer and slices it
   back to the lane width; that is the word negation of the lane. *)
let SAIL_HL_ARM_VECTOR_NEG_LANE = prove
 (`!x:N word. iword(--(ival x)):N word = word_neg x`,
  REWRITE_TAC[IWORD_INT_NEG; IWORD_IVAL]);;

let SAIL_HL_ARM_VECTOR_ABS_VALUE_TAC =
  W(fun (_, goal) ->
    let is_write term =
      let head, arguments = strip_comb term in
      is_const head && fst(dest_const head) = "write" &&
      length arguments = 3 in
    let _, source = strip_comb(find_term is_write (lhand goal)) in
    let _, target = strip_comb(find_term is_write (rand goal)) in
    SUBGOAL_THEN (mk_eq(el 1 source,el 1 target))
      (fun theorem -> REWRITE_TAC[theorem; EQ_SYM_EQ]) THEN
    REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_INSERT; BIT_WORD_JOIN;
      BIT_WORD_SUBWORD; BIT_WORD_ZX; BIT_WORD_OR; BIT_WORD_AND;
      BIT_WORD_SHL; BIT_WORD_0] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let SAIL_HL_ARM_VECTOR_ABS_TAC definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[definition; arm_ABS_VEC; arm_NEG_VEC; assign; LET_DEF;
    LET_END_DEF; FST; SND; NUM_OF_INT_OF_NUM; QREG'; DREG;
    READ_ZEROTOP_64; WRITE_ZEROTOP_64; SAIL_HL_ARM_VECTOR_NEG_LANE;
    usimd16; usimd8; usimd4; usimd2] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[EQ_SYM_EQ] THEN
  SAIL_HL_ARM_VECTOR_ABS_VALUE_TAC THEN PRINT_GOAL_TAC;;

(* Construct proof statements only; retain every unchanged source export. *)
let SAIL_HL_ARM_VECTOR_ABS_CLAIM instruction width element_width definition =
  let _, body = strip_forall (concl definition) in
  let source = fst(dest_const(fst(strip_comb(lhand body)))) in
  let statement = parse_term
    ("!d n:5 word. !s t:armstate. " ^ source ^ " d n s t <=> arm_" ^
     instruction ^ " (QREG' d) (QREG' n) " ^ string_of_int element_width ^
     " " ^ string_of_int width ^ " s t") in
  let theorem = prove(statement, SAIL_HL_ARM_VECTOR_ABS_TAC definition) in
  let name = Printf.sprintf "SAIL_HL_ARM_%s%dE%d_EQ"
    instruction width element_width in
  sail_hl_report (name, theorem);
  name, theorem;;

let SAIL_HL_ARM_VECTOR_ABS_CLAIMS = map
  (fun (instruction, width, element_width, definition) ->
    SAIL_HL_ARM_VECTOR_ABS_CLAIM instruction width element_width definition) [
  "ABS_VEC",64,8,sail_hl_arm_5fABS_5fVEC64E8;
  "ABS_VEC",64,16,sail_hl_arm_5fABS_5fVEC64E16;
  "ABS_VEC",64,32,sail_hl_arm_5fABS_5fVEC64E32;
  "ABS_VEC",128,8,sail_hl_arm_5fABS_5fVEC128E8;
  "ABS_VEC",128,16,sail_hl_arm_5fABS_5fVEC128E16;
  "ABS_VEC",128,32,sail_hl_arm_5fABS_5fVEC128E32;
  "ABS_VEC",128,64,sail_hl_arm_5fABS_5fVEC128E64;
  "NEG_VEC",64,8,sail_hl_arm_5fNEG_5fVEC64E8;
  "NEG_VEC",64,16,sail_hl_arm_5fNEG_5fVEC64E16;
  "NEG_VEC",64,32,sail_hl_arm_5fNEG_5fVEC64E32;
  "NEG_VEC",128,8,sail_hl_arm_5fNEG_5fVEC128E8;
  "NEG_VEC",128,16,sail_hl_arm_5fNEG_5fVEC128E16;
  "NEG_VEC",128,32,sail_hl_arm_5fNEG_5fVEC128E32;
  "NEG_VEC",128,64,sail_hl_arm_5fNEG_5fVEC128E64;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_VECTOR_ABS_PROOFS_OK";;
