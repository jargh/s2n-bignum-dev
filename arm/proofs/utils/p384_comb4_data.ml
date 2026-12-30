(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Data for the proof of p384_jscalarmulbase_alt: the kernels on which the   *)
(* templates of the G kinds are proved (one field-operation body each, as    *)
(* code literals) with their driver data, and the driver data of the         *)
(* straight-line regions (nodes with kind, operation, operands and their     *)
(* locations, the steps of each node; the steps at which dead facts are      *)
(* dropped), generated from the annotation of the code.                      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/p384_comb4_tactics.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The kernels: their codes (code literals), their driver data and the       *)
(* kernel of each G kind.                                                    *)
(* ------------------------------------------------------------------------- *)

(* the steps a, a + 1, .., a + n - 1 of each run (a,n) *)
let p384_comb4_runs l = itlist (fun (a,n) r -> (a--(a + n - 1)) @ r) l [];;

(* ========================================================================= *)
(* The codes of the kernels on which the templates of the G kinds are proved *)
(* (one field operation each: the instructions of one node of the function   *)
(* alone), as literal lists of 32-bit instruction words with their           *)
(* disassembly. comb4_define_code defines a code as a byte list by           *)
(* define_word_list (as define_mc_from_intlist of arm/proofs/equiv.ml);      *)
(* comb4_kernel_mcs registers the kernels for comb4_load_kernel.             *)
(* Generated from the assembled kernels.                                     *)
(* ========================================================================= *)

(* a code from its 32-bit instruction words (little-endian) *)
let comb4_define_code name (l:int list) =
  let b = Bytes.create (4 * length l) in
  List.iteri (fun i w ->
      List.iter (fun k ->
          Bytes.set b (4 * i + k) (Char.chr ((w lsr (8 * k)) land 255)))
        [0; 1; 2; 3]) l;
  define_word_list name (term_of_bytes b);;

let comb4_kern_sub_A0_mc = comb4_define_code "comb4_kern_sub_A0_mc" [
  0xa94f1b45;   (* ldp x5, x6, [x26, #240] *)
  0xa94c0f44;   (* ldp x4, x3, [x26, #192] *)
  0xeb0400a5;   (* subs x5, x5, x4 *)
  0xfa0300c6;   (* sbcs x6, x6, x3 *)
  0xa9502347;   (* ldp x7, x8, [x26, #256] *)
  0xa94d0f44;   (* ldp x4, x3, [x26, #208] *)
  0xfa0400e7;   (* sbcs x7, x7, x4 *)
  0xfa030108;   (* sbcs x8, x8, x3 *)
  0xa9512b49;   (* ldp x9, x10, [x26, #272] *)
  0xa94e0f44;   (* ldp x4, x3, [x26, #224] *)
  0xfa040129;   (* sbcs x9, x9, x4 *)
  0xfa03014a;   (* sbcs x10, x10, x3 *)
  0xda9f23e3;   (* csetm x3, cc // cc = lo, ul, last *)
  0xb2407fe4;   (* mov x4, #0xffffffff // #4294967295 *)
  0x8a030084;   (* and x4, x4, x3 *)
  0xab0400a5;   (* adds x5, x5, x4 *)
  0xca030084;   (* eor x4, x4, x3 *)
  0xba0400c6;   (* adcs x6, x6, x4 *)
  0x92800024;   (* mov x4, #0xfffffffffffffffe // #-2 *)
  0x8a030084;   (* and x4, x4, x3 *)
  0xba0400e7;   (* adcs x7, x7, x4 *)
  0xba030108;   (* adcs x8, x8, x3 *)
  0xba030129;   (* adcs x9, x9, x3 *)
  0x9a03014a;   (* adc x10, x10, x3 *)
  0xa9031b85;   (* stp x5, x6, [x28, #48] *)
  0xa9042387;   (* stp x7, x8, [x28, #64] *)
  0xa9052b89    (* stp x9, x10, [x28, #80] *)
];;

let comb4_kern_add_A2_mc = comb4_define_code "comb4_kern_add_A2_mc" [
  0xa94c1343;   (* ldp x3, x4, [x26, #192] *)
  0xa94f2b49;   (* ldp x9, x10, [x26, #240] *)
  0xab090063;   (* adds x3, x3, x9 *)
  0xba0a0084;   (* adcs x4, x4, x10 *)
  0xa94d1b45;   (* ldp x5, x6, [x26, #208] *)
  0xa9502b49;   (* ldp x9, x10, [x26, #256] *)
  0xba0900a5;   (* adcs x5, x5, x9 *)
  0xba0a00c6;   (* adcs x6, x6, x10 *)
  0xa94e2347;   (* ldp x7, x8, [x26, #224] *)
  0xa9512b49;   (* ldp x9, x10, [x26, #272] *)
  0xba0900e7;   (* adcs x7, x7, x9 *)
  0xba0a0108;   (* adcs x8, x8, x10 *)
  0x9a1f03ea;   (* adc x10, xzr, xzr *)
  0xb2407fe9;   (* mov x9, #0xffffffff // #4294967295 *)
  0xeb09007f;   (* cmp x3, x9 *)
  0xb2607fe9;   (* mov x9, #0xffffffff00000000 // #-4294967296 *)
  0xfa09009f;   (* sbcs xzr, x4, x9 *)
  0x92800029;   (* mov x9, #0xfffffffffffffffe // #-2 *)
  0xfa0900bf;   (* sbcs xzr, x5, x9 *)
  0xba1f00df;   (* adcs xzr, x6, xzr *)
  0xba1f00ff;   (* adcs xzr, x7, xzr *)
  0xba1f011f;   (* adcs xzr, x8, xzr *)
  0xba1f014a;   (* adcs x10, x10, xzr *)
  0xda9f03ea;   (* csetm x10, ne // ne = any *)
  0xb2407fe9;   (* mov x9, #0xffffffff // #4294967295 *)
  0x8a0a0129;   (* and x9, x9, x10 *)
  0xeb090063;   (* subs x3, x3, x9 *)
  0xca0a0129;   (* eor x9, x9, x10 *)
  0xfa090084;   (* sbcs x4, x4, x9 *)
  0x92800029;   (* mov x9, #0xfffffffffffffffe // #-2 *)
  0x8a0a0129;   (* and x9, x9, x10 *)
  0xfa0900a5;   (* sbcs x5, x5, x9 *)
  0xfa0a00c6;   (* sbcs x6, x6, x10 *)
  0xfa0a00e7;   (* sbcs x7, x7, x10 *)
  0xda0a0108;   (* sbc x8, x8, x10 *)
  0xa9151383;   (* stp x3, x4, [x28, #336] *)
  0xa9161b85;   (* stp x5, x6, [x28, #352] *)
  0xa9172387    (* stp x7, x8, [x28, #368] *)
];;

let comb4_kern_half_A24_mc = comb4_define_code "comb4_kern_half_A24_mc" [
  0xa94013c3;   (* ldp x3, x4, [x30] *)
  0xa9411bc5;   (* ldp x5, x6, [x30, #16] *)
  0xa94223c7;   (* ldp x7, x8, [x30, #32] *)
  0x9240006a;   (* and x10, x3, #0x1 *)
  0xcb0a03ea;   (* neg x10, x10 *)
  0x92407d4b;   (* and x11, x10, #0xffffffff *)
  0xab0b0063;   (* adds x3, x3, x11 *)
  0x92607d4b;   (* and x11, x10, #0xffffffff00000000 *)
  0xba0b0084;   (* adcs x4, x4, x11 *)
  0x927ff94b;   (* and x11, x10, #0xfffffffffffffffe *)
  0xba0b00a5;   (* adcs x5, x5, x11 *)
  0xba0a00c6;   (* adcs x6, x6, x10 *)
  0xba0a00e7;   (* adcs x7, x7, x10 *)
  0xba0a0108;   (* adcs x8, x8, x10 *)
  0x9a1f03e9;   (* adc x9, xzr, xzr *)
  0x93c30483;   (* extr x3, x4, x3, #1 *)
  0x93c404a4;   (* extr x4, x5, x4, #1 *)
  0x93c504c5;   (* extr x5, x6, x5, #1 *)
  0x93c604e6;   (* extr x6, x7, x6, #1 *)
  0x93c70507;   (* extr x7, x8, x7, #1 *)
  0x93c80528;   (* extr x8, x9, x8, #1 *)
  0xa90f1383;   (* stp x3, x4, [x28, #240] *)
  0xa9101b85;   (* stp x5, x6, [x28, #256] *)
  0xa9112387    (* stp x7, x8, [x28, #272] *)
];;

let comb4_kern_nadd_L59_mc = comb4_define_code "comb4_kern_nadd_L59_mc" [
  0xa94013c3;   (* ldp x3, x4, [x30] *)
  0xa9462b89;   (* ldp x9, x10, [x28, #96] *)
  0xab090063;   (* adds x3, x3, x9 *)
  0xba0a0084;   (* adcs x4, x4, x10 *)
  0xa9411bc5;   (* ldp x5, x6, [x30, #16] *)
  0xa9472b89;   (* ldp x9, x10, [x28, #112] *)
  0xba0900a5;   (* adcs x5, x5, x9 *)
  0xba0a00c6;   (* adcs x6, x6, x10 *)
  0xa94223c7;   (* ldp x7, x8, [x30, #32] *)
  0xa9482b89;   (* ldp x9, x10, [x28, #128] *)
  0xba0900e7;   (* adcs x7, x7, x9 *)
  0xba0a0108;   (* adcs x8, x8, x10 *)
  0x9a1f03eb;   (* adc x11, xzr, xzr *)
  0xb2407fe9;   (* mov x9, #0xffffffff // #4294967295 *)
  0xeb030123;   (* subs x3, x9, x3 *)
  0xb2607fea;   (* mov x10, #0xffffffff00000000 // #-4294967296 *)
  0xfa040144;   (* sbcs x4, x10, x4 *)
  0x9280002c;   (* mov x12, #0xfffffffffffffffe // #-2 *)
  0xfa050185;   (* sbcs x5, x12, x5 *)
  0x9280000d;   (* mov x13, #0xffffffffffffffff // #-1 *)
  0xfa0601a6;   (* sbcs x6, x13, x6 *)
  0xfa0701a7;   (* sbcs x7, x13, x7 *)
  0xfa0801a8;   (* sbcs x8, x13, x8 *)
  0xda0b03eb;   (* ngc x11, x11 *)
  0x8a0b0129;   (* and x9, x9, x11 *)
  0xab090063;   (* adds x3, x3, x9 *)
  0x8a0b014a;   (* and x10, x10, x11 *)
  0xba0a0084;   (* adcs x4, x4, x10 *)
  0x8a0b018c;   (* and x12, x12, x11 *)
  0xba0c00a5;   (* adcs x5, x5, x12 *)
  0xba0b00c6;   (* adcs x6, x6, x11 *)
  0xba0b00e7;   (* adcs x7, x7, x11 *)
  0x9a0b0108;   (* adc x8, x8, x11 *)
  0xa9121383;   (* stp x3, x4, [x28, #288] *)
  0xa9131b85;   (* stp x5, x6, [x28, #304] *)
  0xa9142387    (* stp x7, x8, [x28, #320] *)
];;

let comb4_kern_mul_A8_mc = comb4_define_code "comb4_kern_mul_A8_mc" [
  0xa95213e3;   (* ldp x3, x4, [sp, #288] *)
  0xa9531be5;   (* ldp x5, x6, [sp, #304] *)
  0xa95b23e7;   (* ldp x7, x8, [sp, #432] *)
  0xd280002a;   (* mov x10, #0x1 // #1 *)
  0xa9542fe1;   (* ldp x1, x11, [sp, #320] *)
  0xa95c37ec;   (* ldp x12, x13, [sp, #448] *)
  0xa95d3be2;   (* ldp x2, x14, [sp, #464] *)
  0x9b077c8f;   (* mul x15, x4, x7 *)
  0x9bc77c70;   (* umulh x16, x3, x7 *)
  0x9b077cb1;   (* mul x17, x5, x7 *)
  0x9bc77c93;   (* umulh x19, x4, x7 *)
  0x9bc77cb4;   (* umulh x20, x5, x7 *)
  0x9b087c75;   (* mul x21, x3, x8 *)
  0x9b087c96;   (* mul x22, x4, x8 *)
  0xab1001ef;   (* adds x15, x15, x16 *)
  0xba130230;   (* adcs x16, x17, x19 *)
  0x9b077cd1;   (* mul x17, x6, x7 *)
  0xba140231;   (* adcs x17, x17, x20 *)
  0x9b077c33;   (* mul x19, x1, x7 *)
  0x9bc77cd4;   (* umulh x20, x6, x7 *)
  0xba140273;   (* adcs x19, x19, x20 *)
  0x9b077d74;   (* mul x20, x11, x7 *)
  0x9bc77c37;   (* umulh x23, x1, x7 *)
  0xba170294;   (* adcs x20, x20, x23 *)
  0x9bc77d77;   (* umulh x23, x11, x7 *)
  0x9a1f02f7;   (* adc x23, x23, xzr *)
  0x9b087cb8;   (* mul x24, x5, x8 *)
  0xab1501ef;   (* adds x15, x15, x21 *)
  0xba160210;   (* adcs x16, x16, x22 *)
  0xba180231;   (* adcs x17, x17, x24 *)
  0x9b087cd5;   (* mul x21, x6, x8 *)
  0xba150273;   (* adcs x19, x19, x21 *)
  0x9b087c35;   (* mul x21, x1, x8 *)
  0xba150294;   (* adcs x20, x20, x21 *)
  0x9b087d75;   (* mul x21, x11, x8 *)
  0xba1502f5;   (* adcs x21, x23, x21 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9b0c7c77;   (* mul x23, x3, x12 *)
  0x9b0c7c98;   (* mul x24, x4, x12 *)
  0x9bc87c79;   (* umulh x25, x3, x8 *)
  0xab190210;   (* adds x16, x16, x25 *)
  0x9bc87c99;   (* umulh x25, x4, x8 *)
  0xba190231;   (* adcs x17, x17, x25 *)
  0x9bc87cb9;   (* umulh x25, x5, x8 *)
  0xba190273;   (* adcs x19, x19, x25 *)
  0x9bc87cd9;   (* umulh x25, x6, x8 *)
  0xba190294;   (* adcs x20, x20, x25 *)
  0x9bc87c39;   (* umulh x25, x1, x8 *)
  0xba1902b5;   (* adcs x21, x21, x25 *)
  0x9bc87d68;   (* umulh x8, x11, x8 *)
  0x9a0802c8;   (* adc x8, x22, x8 *)
  0xab170210;   (* adds x16, x16, x23 *)
  0xba180231;   (* adcs x17, x17, x24 *)
  0x9b0c7cb6;   (* mul x22, x5, x12 *)
  0xba160273;   (* adcs x19, x19, x22 *)
  0x9b0c7cd6;   (* mul x22, x6, x12 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b0c7c36;   (* mul x22, x1, x12 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0c7d76;   (* mul x22, x11, x12 *)
  0xba160108;   (* adcs x8, x8, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9b0d7c77;   (* mul x23, x3, x13 *)
  0x9b077c67;   (* mul x7, x3, x7 *)
  0x9bcc7c78;   (* umulh x24, x3, x12 *)
  0xab180231;   (* adds x17, x17, x24 *)
  0x9bcc7c98;   (* umulh x24, x4, x12 *)
  0xba180273;   (* adcs x19, x19, x24 *)
  0x9bcc7cb8;   (* umulh x24, x5, x12 *)
  0xba180294;   (* adcs x20, x20, x24 *)
  0x9bcc7cd8;   (* umulh x24, x6, x12 *)
  0xba1802b5;   (* adcs x21, x21, x24 *)
  0x9bcc7c38;   (* umulh x24, x1, x12 *)
  0xba180108;   (* adcs x8, x8, x24 *)
  0x9bcc7d6c;   (* umulh x12, x11, x12 *)
  0x9a0c02cc;   (* adc x12, x22, x12 *)
  0xab170231;   (* adds x17, x17, x23 *)
  0x9b0d7c96;   (* mul x22, x4, x13 *)
  0xba160273;   (* adcs x19, x19, x22 *)
  0x9b0d7cb6;   (* mul x22, x5, x13 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b0d7cd6;   (* mul x22, x6, x13 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0d7c36;   (* mul x22, x1, x13 *)
  0xba160108;   (* adcs x8, x8, x22 *)
  0x9b0d7d76;   (* mul x22, x11, x13 *)
  0xba16018c;   (* adcs x12, x12, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9bcd7c77;   (* umulh x23, x3, x13 *)
  0xab170273;   (* adds x19, x19, x23 *)
  0x9bcd7c97;   (* umulh x23, x4, x13 *)
  0xba170294;   (* adcs x20, x20, x23 *)
  0x9bcd7cb7;   (* umulh x23, x5, x13 *)
  0xba1702b5;   (* adcs x21, x21, x23 *)
  0x9bcd7cd7;   (* umulh x23, x6, x13 *)
  0xba170108;   (* adcs x8, x8, x23 *)
  0x9bcd7c37;   (* umulh x23, x1, x13 *)
  0xba17018c;   (* adcs x12, x12, x23 *)
  0x9bcd7d6d;   (* umulh x13, x11, x13 *)
  0x9a0d02cd;   (* adc x13, x22, x13 *)
  0x9b027c76;   (* mul x22, x3, x2 *)
  0xab160273;   (* adds x19, x19, x22 *)
  0x9b027c96;   (* mul x22, x4, x2 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b027cb6;   (* mul x22, x5, x2 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b027cd6;   (* mul x22, x6, x2 *)
  0xba160108;   (* adcs x8, x8, x22 *)
  0x9b027c36;   (* mul x22, x1, x2 *)
  0xba16018c;   (* adcs x12, x12, x22 *)
  0x9b027d76;   (* mul x22, x11, x2 *)
  0xba1601ad;   (* adcs x13, x13, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9bc27c77;   (* umulh x23, x3, x2 *)
  0xab170294;   (* adds x20, x20, x23 *)
  0x9bc27c97;   (* umulh x23, x4, x2 *)
  0xba1702b5;   (* adcs x21, x21, x23 *)
  0x9bc27cb7;   (* umulh x23, x5, x2 *)
  0xba170108;   (* adcs x8, x8, x23 *)
  0x9bc27cd7;   (* umulh x23, x6, x2 *)
  0xba17018c;   (* adcs x12, x12, x23 *)
  0x9bc27c37;   (* umulh x23, x1, x2 *)
  0xba1701ad;   (* adcs x13, x13, x23 *)
  0x9bc27d62;   (* umulh x2, x11, x2 *)
  0x9a0202c2;   (* adc x2, x22, x2 *)
  0x9b0e7c76;   (* mul x22, x3, x14 *)
  0x9bce7c63;   (* umulh x3, x3, x14 *)
  0xab160294;   (* adds x20, x20, x22 *)
  0x9b0e7c96;   (* mul x22, x4, x14 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0e7cb6;   (* mul x22, x5, x14 *)
  0xba160108;   (* adcs x8, x8, x22 *)
  0x9b0e7cd6;   (* mul x22, x6, x14 *)
  0xba16018c;   (* adcs x12, x12, x22 *)
  0x9b0e7c36;   (* mul x22, x1, x14 *)
  0xba1601ad;   (* adcs x13, x13, x22 *)
  0x9b0e7d76;   (* mul x22, x11, x14 *)
  0xba160042;   (* adcs x2, x2, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9bce7c84;   (* umulh x4, x4, x14 *)
  0xab0302a3;   (* adds x3, x21, x3 *)
  0xba040104;   (* adcs x4, x8, x4 *)
  0x9bce7ca5;   (* umulh x5, x5, x14 *)
  0xba050185;   (* adcs x5, x12, x5 *)
  0x9bce7cc6;   (* umulh x6, x6, x14 *)
  0xba0601a6;   (* adcs x6, x13, x6 *)
  0x9bce7c21;   (* umulh x1, x1, x14 *)
  0xba010041;   (* adcs x1, x2, x1 *)
  0x9bce7d62;   (* umulh x2, x11, x14 *)
  0x9a0202c2;   (* adc x2, x22, x2 *)
  0xab0300e7;   (* adds x7, x7, x3 *)
  0xba0401e8;   (* adcs x8, x15, x4 *)
  0xba05020b;   (* adcs x11, x16, x5 *)
  0xba06022c;   (* adcs x12, x17, x6 *)
  0xba01026d;   (* adcs x13, x19, x1 *)
  0xba02028e;   (* adcs x14, x20, x2 *)
  0x9a1f014f;   (* adc x15, x10, xzr *)
  0xd3607c70;   (* lsl x16, x3, #32 *)
  0x93c38091;   (* extr x17, x4, x3, #32 *)
  0xab030223;   (* adds x3, x17, x3 *)
  0x93c480b3;   (* extr x19, x5, x4, #32 *)
  0xba040264;   (* adcs x4, x19, x4 *)
  0x93c580d4;   (* extr x20, x6, x5, #32 *)
  0xba050285;   (* adcs x5, x20, x5 *)
  0x93c68035;   (* extr x21, x1, x6, #32 *)
  0xba0602a6;   (* adcs x6, x21, x6 *)
  0x93c18056;   (* extr x22, x2, x1, #32 *)
  0xba0102c1;   (* adcs x1, x22, x1 *)
  0xd360fc57;   (* lsr x23, x2, #32 *)
  0xba0202e2;   (* adcs x2, x23, x2 *)
  0x9a1f03f8;   (* adc x24, xzr, xzr *)
  0xab100108;   (* adds x8, x8, x16 *)
  0xba030163;   (* adcs x3, x11, x3 *)
  0xba040184;   (* adcs x4, x12, x4 *)
  0xba0501a5;   (* adcs x5, x13, x5 *)
  0xba0601c6;   (* adcs x6, x14, x6 *)
  0xba0101e1;   (* adcs x1, x15, x1 *)
  0xba1f0042;   (* adcs x2, x2, xzr *)
  0x9a1f030b;   (* adc x11, x24, xzr *)
  0xeb1000e7;   (* subs x7, x7, x16 *)
  0xfa110108;   (* sbcs x8, x8, x17 *)
  0xfa130063;   (* sbcs x3, x3, x19 *)
  0xfa140084;   (* sbcs x4, x4, x20 *)
  0xfa1500a5;   (* sbcs x5, x5, x21 *)
  0xfa1600c6;   (* sbcs x6, x6, x22 *)
  0xfa170021;   (* sbcs x1, x1, x23 *)
  0xfa1f0042;   (* sbcs x2, x2, xzr *)
  0xda1f016b;   (* sbc x11, x11, xzr *)
  0xd3607c2c;   (* lsl x12, x1, #32 *)
  0x93c1804d;   (* extr x13, x2, x1, #32 *)
  0xab0c004e;   (* adds x14, x2, x12 *)
  0xba0d002f;   (* adcs x15, x1, x13 *)
  0x93c28170;   (* extr x16, x11, x2, #32 *)
  0xba100042;   (* adcs x2, x2, x16 *)
  0x9a1f0171;   (* adc x17, x11, xzr *)
  0xeb0c0021;   (* subs x1, x1, x12 *)
  0xfa0d01cc;   (* sbcs x12, x14, x13 *)
  0xcb0b020b;   (* sub x11, x16, x11 *)
  0xfa0b01eb;   (* sbcs x11, x15, x11 *)
  0xfa1f0042;   (* sbcs x2, x2, xzr *)
  0xda1f022d;   (* sbc x13, x17, xzr *)
  0xab0100e1;   (* adds x1, x7, x1 *)
  0xba0c0107;   (* adcs x7, x8, x12 *)
  0xba0b0063;   (* adcs x3, x3, x11 *)
  0xba020082;   (* adcs x2, x4, x2 *)
  0xba0d00a4;   (* adcs x4, x5, x13 *)
  0xba1f00c5;   (* adcs x5, x6, xzr *)
  0xda9f23e8;   (* csetm x8, cc // cc = lo, ul, last *)
  0x92407d09;   (* and x9, x8, #0xffffffff *)
  0x92607d0a;   (* and x10, x8, #0xffffffff00000000 *)
  0x927ff90b;   (* and x11, x8, #0xfffffffffffffffe *)
  0xab090021;   (* adds x1, x1, x9 *)
  0xba0a00e6;   (* adcs x6, x7, x10 *)
  0xba0b0063;   (* adcs x3, x3, x11 *)
  0xba080042;   (* adcs x2, x2, x8 *)
  0xba080084;   (* adcs x4, x4, x8 *)
  0x9a0800a5;   (* adc x5, x5, x8 *)
  0xa90c1b81;   (* stp x1, x6, [x28, #192] *)
  0xa90d0b83;   (* stp x3, x2, [x28, #208] *)
  0xa90e1784    (* stp x4, x5, [x28, #224] *)
];;

let comb4_kern_sqr_A22_mc = comb4_define_code "comb4_kern_sqr_A22_mc" [
  0xa94913c3;   (* ldp x3, x4, [x30, #144] *)
  0xa94a1bc5;   (* ldp x5, x6, [x30, #160] *)
  0xa94b1fc1;   (* ldp x1, x7, [x30, #176] *)
  0xd2800029;   (* mov x9, #0x1 // #1 *)
  0x9b057c6a;   (* mul x10, x3, x5 *)
  0x9bc47c6b;   (* umulh x11, x3, x4 *)
  0x9b067c6c;   (* mul x12, x3, x6 *)
  0x9bc57c6d;   (* umulh x13, x3, x5 *)
  0x9b017c6e;   (* mul x14, x3, x1 *)
  0x9bc67c6f;   (* umulh x15, x3, x6 *)
  0x9bc17c70;   (* umulh x16, x3, x1 *)
  0x9b057c91;   (* mul x17, x4, x5 *)
  0xab0b014a;   (* adds x10, x10, x11 *)
  0xba0d018b;   (* adcs x11, x12, x13 *)
  0xba0f01cc;   (* adcs x12, x14, x15 *)
  0x9b077c6d;   (* mul x13, x3, x7 *)
  0xba1001ad;   (* adcs x13, x13, x16 *)
  0x9bc77c6e;   (* umulh x14, x3, x7 *)
  0x9a1f01ce;   (* adc x14, x14, xzr *)
  0x9b067c8f;   (* mul x15, x4, x6 *)
  0x9bc57c90;   (* umulh x16, x4, x5 *)
  0xab11016b;   (* adds x11, x11, x17 *)
  0xba0f018c;   (* adcs x12, x12, x15 *)
  0x9b017c8f;   (* mul x15, x4, x1 *)
  0xba0f01ad;   (* adcs x13, x13, x15 *)
  0x9b077c8f;   (* mul x15, x4, x7 *)
  0xba0f01ce;   (* adcs x14, x14, x15 *)
  0x9a1f03ef;   (* adc x15, xzr, xzr *)
  0x9bc67c91;   (* umulh x17, x4, x6 *)
  0x9bc17c93;   (* umulh x19, x4, x1 *)
  0x9bc77c94;   (* umulh x20, x4, x7 *)
  0x9b067cb5;   (* mul x21, x5, x6 *)
  0xab10018c;   (* adds x12, x12, x16 *)
  0xba1101ad;   (* adcs x13, x13, x17 *)
  0xba1301ce;   (* adcs x14, x14, x19 *)
  0x9a1401ef;   (* adc x15, x15, x20 *)
  0x9b017cb0;   (* mul x16, x5, x1 *)
  0x9bc67cb1;   (* umulh x17, x5, x6 *)
  0x9b047c73;   (* mul x19, x3, x4 *)
  0x9b077cb4;   (* mul x20, x5, x7 *)
  0xab1501ad;   (* adds x13, x13, x21 *)
  0xba1001ce;   (* adcs x14, x14, x16 *)
  0xba1401ef;   (* adcs x15, x15, x20 *)
  0x9a1f03f0;   (* adc x16, xzr, xzr *)
  0x9bc17cb4;   (* umulh x20, x5, x1 *)
  0x9bc37c75;   (* umulh x21, x3, x3 *)
  0x9bc77cb6;   (* umulh x22, x5, x7 *)
  0x9b017cd7;   (* mul x23, x6, x1 *)
  0xab1101ce;   (* adds x14, x14, x17 *)
  0xba1401ef;   (* adcs x15, x15, x20 *)
  0x9a160210;   (* adc x16, x16, x22 *)
  0x9b047c91;   (* mul x17, x4, x4 *)
  0x9bc47c84;   (* umulh x4, x4, x4 *)
  0xab1701ef;   (* adds x15, x15, x23 *)
  0x9b077cd4;   (* mul x20, x6, x7 *)
  0xba140210;   (* adcs x16, x16, x20 *)
  0x9a1f03f4;   (* adc x20, xzr, xzr *)
  0x9bc17cd6;   (* umulh x22, x6, x1 *)
  0xab160210;   (* adds x16, x16, x22 *)
  0x9bc77cd6;   (* umulh x22, x6, x7 *)
  0x9a160294;   (* adc x20, x20, x22 *)
  0x9b077c36;   (* mul x22, x1, x7 *)
  0xab160294;   (* adds x20, x20, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0xab130273;   (* adds x19, x19, x19 *)
  0xba0a014a;   (* adcs x10, x10, x10 *)
  0xba0b016b;   (* adcs x11, x11, x11 *)
  0xba0c018c;   (* adcs x12, x12, x12 *)
  0xba0d01ad;   (* adcs x13, x13, x13 *)
  0xba0e01ce;   (* adcs x14, x14, x14 *)
  0xba0f01ef;   (* adcs x15, x15, x15 *)
  0xba100210;   (* adcs x16, x16, x16 *)
  0xba140294;   (* adcs x20, x20, x20 *)
  0x9bc77c37;   (* umulh x23, x1, x7 *)
  0x8b1702d6;   (* add x22, x22, x23 *)
  0xba1602d6;   (* adcs x22, x22, x22 *)
  0x9a1f03f7;   (* adc x23, xzr, xzr *)
  0xab150273;   (* adds x19, x19, x21 *)
  0xba11014a;   (* adcs x10, x10, x17 *)
  0xba040164;   (* adcs x4, x11, x4 *)
  0x9b057cab;   (* mul x11, x5, x5 *)
  0xba0b018b;   (* adcs x11, x12, x11 *)
  0x9bc57ca5;   (* umulh x5, x5, x5 *)
  0xba0501a5;   (* adcs x5, x13, x5 *)
  0x9b067ccc;   (* mul x12, x6, x6 *)
  0xba0c01cc;   (* adcs x12, x14, x12 *)
  0x9bc67cc6;   (* umulh x6, x6, x6 *)
  0xba0601e6;   (* adcs x6, x15, x6 *)
  0x9b017c2d;   (* mul x13, x1, x1 *)
  0xba0d020d;   (* adcs x13, x16, x13 *)
  0x9bc17c21;   (* umulh x1, x1, x1 *)
  0xba010281;   (* adcs x1, x20, x1 *)
  0x9b077cee;   (* mul x14, x7, x7 *)
  0xba0e02ce;   (* adcs x14, x22, x14 *)
  0x9bc77ce7;   (* umulh x7, x7, x7 *)
  0x9a0702e7;   (* adc x7, x23, x7 *)
  0x9b037c63;   (* mul x3, x3, x3 *)
  0xd3607d8f;   (* lsl x15, x12, #32 *)
  0x93cc80d0;   (* extr x16, x6, x12, #32 *)
  0x93c681b1;   (* extr x17, x13, x6, #32 *)
  0xab0c0063;   (* adds x3, x3, x12 *)
  0xba060273;   (* adcs x19, x19, x6 *)
  0xba0d014a;   (* adcs x10, x10, x13 *)
  0xba010084;   (* adcs x4, x4, x1 *)
  0xba0e016b;   (* adcs x11, x11, x14 *)
  0xba0700a5;   (* adcs x5, x5, x7 *)
  0x9a1f0134;   (* adc x20, x9, xzr *)
  0xeb0f0063;   (* subs x3, x3, x15 *)
  0xfa100273;   (* sbcs x19, x19, x16 *)
  0xfa11014a;   (* sbcs x10, x10, x17 *)
  0x93cd8035;   (* extr x21, x1, x13, #32 *)
  0xfa150084;   (* sbcs x4, x4, x21 *)
  0x93c181d6;   (* extr x22, x14, x1, #32 *)
  0xfa16016b;   (* sbcs x11, x11, x22 *)
  0x93ce80f7;   (* extr x23, x7, x14, #32 *)
  0xfa1700a5;   (* sbcs x5, x5, x23 *)
  0xd360fcf8;   (* lsr x24, x7, #32 *)
  0xfa180294;   (* sbcs x20, x20, x24 *)
  0xda1f03f9;   (* ngc x25, xzr *)
  0xab0c020c;   (* adds x12, x16, x12 *)
  0xba060226;   (* adcs x6, x17, x6 *)
  0xba0d02ad;   (* adcs x13, x21, x13 *)
  0xba0102c1;   (* adcs x1, x22, x1 *)
  0xba0e02ee;   (* adcs x14, x23, x14 *)
  0xba070307;   (* adcs x7, x24, x7 *)
  0x9a1f03f0;   (* adc x16, xzr, xzr *)
  0xab0f026f;   (* adds x15, x19, x15 *)
  0xba0c014a;   (* adcs x10, x10, x12 *)
  0xba060084;   (* adcs x4, x4, x6 *)
  0xba0d0166;   (* adcs x6, x11, x13 *)
  0xba0100a1;   (* adcs x1, x5, x1 *)
  0xba0e0285;   (* adcs x5, x20, x14 *)
  0xba070327;   (* adcs x7, x25, x7 *)
  0x9a10032b;   (* adc x11, x25, x16 *)
  0xd3607cac;   (* lsl x12, x5, #32 *)
  0x93c580ed;   (* extr x13, x7, x5, #32 *)
  0xab0c00ee;   (* adds x14, x7, x12 *)
  0xba0d00b0;   (* adcs x16, x5, x13 *)
  0x93c78171;   (* extr x17, x11, x7, #32 *)
  0xba1100e7;   (* adcs x7, x7, x17 *)
  0x9a1f0173;   (* adc x19, x11, xzr *)
  0xeb0c00a5;   (* subs x5, x5, x12 *)
  0xfa0d01cc;   (* sbcs x12, x14, x13 *)
  0xcb0b022b;   (* sub x11, x17, x11 *)
  0xfa0b020b;   (* sbcs x11, x16, x11 *)
  0xfa1f00e7;   (* sbcs x7, x7, xzr *)
  0xda1f026d;   (* sbc x13, x19, xzr *)
  0xab050063;   (* adds x3, x3, x5 *)
  0xba0c01e5;   (* adcs x5, x15, x12 *)
  0xba0b014a;   (* adcs x10, x10, x11 *)
  0xba070084;   (* adcs x4, x4, x7 *)
  0xba0d00c6;   (* adcs x6, x6, x13 *)
  0xba1f0021;   (* adcs x1, x1, xzr *)
  0xda9f23e8;   (* csetm x8, cc // cc = lo, ul, last *)
  0x92407d09;   (* and x9, x8, #0xffffffff *)
  0x92607d0b;   (* and x11, x8, #0xffffffff00000000 *)
  0x927ff90c;   (* and x12, x8, #0xfffffffffffffffe *)
  0xab090063;   (* adds x3, x3, x9 *)
  0xba0b00a5;   (* adcs x5, x5, x11 *)
  0xba0c0147;   (* adcs x7, x10, x12 *)
  0xba080084;   (* adcs x4, x4, x8 *)
  0xba0800c6;   (* adcs x6, x6, x8 *)
  0x9a080021;   (* adc x1, x1, x8 *)
  0xa90017c3;   (* stp x3, x5, [x30] *)
  0xa90113c7;   (* stp x7, x4, [x30, #16] *)
  0xa90207c6    (* stp x6, x1, [x30, #32] *)
];;

let comb4_kern_red12_A12_mc = comb4_define_code "comb4_kern_red12_A12_mc" [
  0xf9433be1;   (* ldr x1, [sp, #1648] *)
  0xf9436be2;   (* ldr x2, [sp, #1744] *)
  0xf94373e3;   (* ldr x3, [sp, #1760] *)
  0xb2407fe4;   (* mov x4, #0xffffffff // #4294967295 *)
  0xd2800025;   (* mov x5, #0x1 // #1 *)
  0xf94343e6;   (* ldr x6, [sp, #1664] *)
  0xf9434be7;   (* ldr x7, [sp, #1680] *)
  0xf9437be8;   (* ldr x8, [sp, #1776] *)
  0xf94353e9;   (* ldr x9, [sp, #1696] *)
  0xf94383ea;   (* ldr x10, [sp, #1792] *)
  0xf9438beb;   (* ldr x11, [sp, #1808] *)
  0xf9435bec;   (* ldr x12, [sp, #1712] *)
  0xf94363ed;   (* ldr x13, [sp, #1728] *)
  0xf94393ee;   (* ldr x14, [sp, #1824] *)
  0xd3607c4f;   (* lsl x15, x2, #32 *)
  0x93c28070;   (* extr x16, x3, x2, #32 *)
  0xab020021;   (* adds x1, x1, x2 *)
  0xba0300c6;   (* adcs x6, x6, x3 *)
  0xba0800e7;   (* adcs x7, x7, x8 *)
  0xba0a0129;   (* adcs x9, x9, x10 *)
  0xba0b018c;   (* adcs x12, x12, x11 *)
  0xba0e01ad;   (* adcs x13, x13, x14 *)
  0x9a1f03f1;   (* adc x17, xzr, xzr *)
  0x93c38113;   (* extr x19, x8, x3, #32 *)
  0xab020202;   (* adds x2, x16, x2 *)
  0xba030263;   (* adcs x3, x19, x3 *)
  0x93c88154;   (* extr x20, x10, x8, #32 *)
  0xba080288;   (* adcs x8, x20, x8 *)
  0x93ca8175;   (* extr x21, x11, x10, #32 *)
  0xba0a02aa;   (* adcs x10, x21, x10 *)
  0x93cb81d6;   (* extr x22, x14, x11, #32 *)
  0xba0b02cb;   (* adcs x11, x22, x11 *)
  0xd360fdd7;   (* lsr x23, x14, #32 *)
  0xba0e02ee;   (* adcs x14, x23, x14 *)
  0x9a1f03f8;   (* adc x24, xzr, xzr *)
  0xab0f00c6;   (* adds x6, x6, x15 *)
  0xba0200e2;   (* adcs x2, x7, x2 *)
  0xba030123;   (* adcs x3, x9, x3 *)
  0xba080187;   (* adcs x7, x12, x8 *)
  0xba0a01a8;   (* adcs x8, x13, x10 *)
  0xba0b0229;   (* adcs x9, x17, x11 *)
  0xba1f01ca;   (* adcs x10, x14, xzr *)
  0x9a1f030b;   (* adc x11, x24, xzr *)
  0xeb0f0021;   (* subs x1, x1, x15 *)
  0xfa1000c6;   (* sbcs x6, x6, x16 *)
  0xfa130042;   (* sbcs x2, x2, x19 *)
  0xfa140063;   (* sbcs x3, x3, x20 *)
  0xfa1500e7;   (* sbcs x7, x7, x21 *)
  0xfa160108;   (* sbcs x8, x8, x22 *)
  0xfa170129;   (* sbcs x9, x9, x23 *)
  0xfa1f014a;   (* sbcs x10, x10, xzr *)
  0xda1f016b;   (* sbc x11, x11, xzr *)
  0xd3607d2c;   (* lsl x12, x9, #32 *)
  0x93c9814d;   (* extr x13, x10, x9, #32 *)
  0xab0c014e;   (* adds x14, x10, x12 *)
  0xba0d012f;   (* adcs x15, x9, x13 *)
  0x93ca8170;   (* extr x16, x11, x10, #32 *)
  0xba10014a;   (* adcs x10, x10, x16 *)
  0x9a1f0171;   (* adc x17, x11, xzr *)
  0xeb0c0129;   (* subs x9, x9, x12 *)
  0xfa0d01cc;   (* sbcs x12, x14, x13 *)
  0xcb0b020b;   (* sub x11, x16, x11 *)
  0xfa0b01eb;   (* sbcs x11, x15, x11 *)
  0xfa1f014a;   (* sbcs x10, x10, xzr *)
  0xda1f022d;   (* sbc x13, x17, xzr *)
  0xeb04012e;   (* subs x14, x9, x4 *)
  0xba040184;   (* adcs x4, x12, x4 *)
  0xba050165;   (* adcs x5, x11, x5 *)
  0xba1f014f;   (* adcs x15, x10, xzr *)
  0x9a1f01b0;   (* adc x16, x13, xzr *)
  0xab090029;   (* adds x9, x1, x9 *)
  0xba0c00cc;   (* adcs x12, x6, x12 *)
  0xba0b004b;   (* adcs x11, x2, x11 *)
  0xba0a006a;   (* adcs x10, x3, x10 *)
  0xba0d00ed;   (* adcs x13, x7, x13 *)
  0x9a1f0111;   (* adc x17, x8, xzr *)
  0xab0e0021;   (* adds x1, x1, x14 *)
  0xba0400c4;   (* adcs x4, x6, x4 *)
  0xba050042;   (* adcs x2, x2, x5 *)
  0xba0f0063;   (* adcs x3, x3, x15 *)
  0xba1000e5;   (* adcs x5, x7, x16 *)
  0xba1f0106;   (* adcs x6, x8, xzr *)
  0x9a892021;   (* csel x1, x1, x9, cs // cs = hs, nlast *)
  0x9a8c2084;   (* csel x4, x4, x12, cs // cs = hs, nlast *)
  0x9a8b2042;   (* csel x2, x2, x11, cs // cs = hs, nlast *)
  0x9a8a2063;   (* csel x3, x3, x10, cs // cs = hs, nlast *)
  0x9a8d20a5;   (* csel x5, x5, x13, cs // cs = hs, nlast *)
  0x9a9120c6;   (* csel x6, x6, x17, cs // cs = hs, nlast *)
  0xa9121381;   (* stp x1, x4, [x28, #288] *)
  0xa9130f82;   (* stp x2, x3, [x28, #304] *)
  0xa9141b85    (* stp x5, x6, [x28, #320] *)
];;

let comb4_kern_red13_A52_mc = comb4_define_code "comb4_kern_red13_A52_mc" [
  0xf942d3e1;   (* ldr x1, [sp, #1440] *)
  0xf94303e2;   (* ldr x2, [sp, #1536] *)
  0xf9430be3;   (* ldr x3, [sp, #1552] *)
  0xb2407fe4;   (* mov x4, #0xffffffff // #4294967295 *)
  0xd2800025;   (* mov x5, #0x1 // #1 *)
  0xf942dbe6;   (* ldr x6, [sp, #1456] *)
  0xf942e3e7;   (* ldr x7, [sp, #1472] *)
  0xf94313e8;   (* ldr x8, [sp, #1568] *)
  0xf942ebe9;   (* ldr x9, [sp, #1488] *)
  0xf9431bea;   (* ldr x10, [sp, #1584] *)
  0xf94323eb;   (* ldr x11, [sp, #1600] *)
  0xf942f3ec;   (* ldr x12, [sp, #1504] *)
  0xf942fbed;   (* ldr x13, [sp, #1520] *)
  0xf9432bee;   (* ldr x14, [sp, #1616] *)
  0xf94333ef;   (* ldr x15, [sp, #1632] *)
  0xd3607c50;   (* lsl x16, x2, #32 *)
  0x93c28071;   (* extr x17, x3, x2, #32 *)
  0xab010041;   (* adds x1, x2, x1 *)
  0xba060066;   (* adcs x6, x3, x6 *)
  0xba070107;   (* adcs x7, x8, x7 *)
  0xba090149;   (* adcs x9, x10, x9 *)
  0xba0c016c;   (* adcs x12, x11, x12 *)
  0xba0d01cd;   (* adcs x13, x14, x13 *)
  0xba1f01f3;   (* adcs x19, x15, xzr *)
  0x93c38114;   (* extr x20, x8, x3, #32 *)
  0xab020222;   (* adds x2, x17, x2 *)
  0xba030283;   (* adcs x3, x20, x3 *)
  0x93c88155;   (* extr x21, x10, x8, #32 *)
  0xba0802a8;   (* adcs x8, x21, x8 *)
  0x93ca8176;   (* extr x22, x11, x10, #32 *)
  0xba0a02ca;   (* adcs x10, x22, x10 *)
  0x93cb81d7;   (* extr x23, x14, x11, #32 *)
  0xba0b02eb;   (* adcs x11, x23, x11 *)
  0x93ce81f8;   (* extr x24, x15, x14, #32 *)
  0xba0e030e;   (* adcs x14, x24, x14 *)
  0xba1f01ef;   (* adcs x15, x15, xzr *)
  0xab1000c6;   (* adds x6, x6, x16 *)
  0xba0200e2;   (* adcs x2, x7, x2 *)
  0xba030123;   (* adcs x3, x9, x3 *)
  0xba080187;   (* adcs x7, x12, x8 *)
  0xba0a01a8;   (* adcs x8, x13, x10 *)
  0xba0b0269;   (* adcs x9, x19, x11 *)
  0xba1f01ca;   (* adcs x10, x14, xzr *)
  0x9a1f01eb;   (* adc x11, x15, xzr *)
  0xeb100021;   (* subs x1, x1, x16 *)
  0xfa1100c6;   (* sbcs x6, x6, x17 *)
  0xfa140042;   (* sbcs x2, x2, x20 *)
  0xfa150063;   (* sbcs x3, x3, x21 *)
  0xfa1600e7;   (* sbcs x7, x7, x22 *)
  0xfa170108;   (* sbcs x8, x8, x23 *)
  0xfa180129;   (* sbcs x9, x9, x24 *)
  0xfa1f014a;   (* sbcs x10, x10, xzr *)
  0xda1f016b;   (* sbc x11, x11, xzr *)
  0xd3607d2c;   (* lsl x12, x9, #32 *)
  0x93c9814d;   (* extr x13, x10, x9, #32 *)
  0xab0c014e;   (* adds x14, x10, x12 *)
  0xba0d012f;   (* adcs x15, x9, x13 *)
  0x93ca8170;   (* extr x16, x11, x10, #32 *)
  0xba10014a;   (* adcs x10, x10, x16 *)
  0x9a1f0171;   (* adc x17, x11, xzr *)
  0xeb0c0129;   (* subs x9, x9, x12 *)
  0xfa0d01cc;   (* sbcs x12, x14, x13 *)
  0xcb0b020b;   (* sub x11, x16, x11 *)
  0xfa0b01eb;   (* sbcs x11, x15, x11 *)
  0xfa1f014a;   (* sbcs x10, x10, xzr *)
  0xda1f022d;   (* sbc x13, x17, xzr *)
  0xeb04012e;   (* subs x14, x9, x4 *)
  0xba040184;   (* adcs x4, x12, x4 *)
  0xba050165;   (* adcs x5, x11, x5 *)
  0xba1f014f;   (* adcs x15, x10, xzr *)
  0x9a1f01b0;   (* adc x16, x13, xzr *)
  0xab090029;   (* adds x9, x1, x9 *)
  0xba0c00cc;   (* adcs x12, x6, x12 *)
  0xba0b004b;   (* adcs x11, x2, x11 *)
  0xba0a006a;   (* adcs x10, x3, x10 *)
  0xba0d00ed;   (* adcs x13, x7, x13 *)
  0x9a1f0111;   (* adc x17, x8, xzr *)
  0xab0e0021;   (* adds x1, x1, x14 *)
  0xba0400c4;   (* adcs x4, x6, x4 *)
  0xba050042;   (* adcs x2, x2, x5 *)
  0xba0f0063;   (* adcs x3, x3, x15 *)
  0xba1000e5;   (* adcs x5, x7, x16 *)
  0xba1f0106;   (* adcs x6, x8, xzr *)
  0x9a892021;   (* csel x1, x1, x9, cs // cs = hs, nlast *)
  0x9a8c2084;   (* csel x4, x4, x12, cs // cs = hs, nlast *)
  0x9a8b2042;   (* csel x2, x2, x11, cs // cs = hs, nlast *)
  0x9a8a2063;   (* csel x3, x3, x10, cs // cs = hs, nlast *)
  0x9a8d20a5;   (* csel x5, x5, x13, cs // cs = hs, nlast *)
  0x9a9120c6;   (* csel x6, x6, x17, cs // cs = hs, nlast *)
  0xa90313e1;   (* stp x1, x4, [sp, #48] *)
  0xa9040fe2;   (* stp x2, x3, [sp, #64] *)
  0xa9051be5    (* stp x5, x6, [sp, #80] *)
];;

let comb4_kern_gdot_L50_mc = comb4_define_code "comb4_kern_gdot_L50_mc" [
  0xa9430bc1;   (* ldp x1, x2, [x30, #48] *)
  0xa94413c3;   (* ldp x3, x4, [x30, #64] *)
  0xf9407b85;   (* ldr x5, [x28, #240] *)
  0xa9451fc6;   (* ldp x6, x7, [x30, #80] *)
  0xf9407f88;   (* ldr x8, [x28, #248] *)
  0xf9408389;   (* ldr x9, [x28, #256] *)
  0xf940878a;   (* ldr x10, [x28, #264] *)
  0xf9408b8b;   (* ldr x11, [x28, #272] *)
  0xf9408f8c;   (* ldr x12, [x28, #280] *)
  0x9b057c4d;   (* mul x13, x2, x5 *)
  0x9bc57c2e;   (* umulh x14, x1, x5 *)
  0x9b057c6f;   (* mul x15, x3, x5 *)
  0x9bc57c50;   (* umulh x16, x2, x5 *)
  0x9bc57c71;   (* umulh x17, x3, x5 *)
  0x9b087c33;   (* mul x19, x1, x8 *)
  0x9b057c94;   (* mul x20, x4, x5 *)
  0x9bc57c95;   (* umulh x21, x4, x5 *)
  0xab0e01ad;   (* adds x13, x13, x14 *)
  0xba1001ee;   (* adcs x14, x15, x16 *)
  0xba11028f;   (* adcs x15, x20, x17 *)
  0x9b057cd0;   (* mul x16, x6, x5 *)
  0xba150210;   (* adcs x16, x16, x21 *)
  0x9b057cf1;   (* mul x17, x7, x5 *)
  0x9bc57cd4;   (* umulh x20, x6, x5 *)
  0xba140231;   (* adcs x17, x17, x20 *)
  0x9bc57cf4;   (* umulh x20, x7, x5 *)
  0x9a1f0294;   (* adc x20, x20, xzr *)
  0x9b087c55;   (* mul x21, x2, x8 *)
  0x9bc87c36;   (* umulh x22, x1, x8 *)
  0xab1301ad;   (* adds x13, x13, x19 *)
  0xba1501ce;   (* adcs x14, x14, x21 *)
  0x9b087c73;   (* mul x19, x3, x8 *)
  0xba1301ef;   (* adcs x15, x15, x19 *)
  0x9b087c93;   (* mul x19, x4, x8 *)
  0xba130210;   (* adcs x16, x16, x19 *)
  0x9b087cd3;   (* mul x19, x6, x8 *)
  0xba130231;   (* adcs x17, x17, x19 *)
  0x9b087cf3;   (* mul x19, x7, x8 *)
  0xba130293;   (* adcs x19, x20, x19 *)
  0x9a1f03f4;   (* adc x20, xzr, xzr *)
  0x9bc87c55;   (* umulh x21, x2, x8 *)
  0xab1601ce;   (* adds x14, x14, x22 *)
  0xba1501ef;   (* adcs x15, x15, x21 *)
  0x9bc87c75;   (* umulh x21, x3, x8 *)
  0xba150210;   (* adcs x16, x16, x21 *)
  0x9bc87c95;   (* umulh x21, x4, x8 *)
  0xba150231;   (* adcs x17, x17, x21 *)
  0x9bc87cd5;   (* umulh x21, x6, x8 *)
  0xba150273;   (* adcs x19, x19, x21 *)
  0x9bc87ce8;   (* umulh x8, x7, x8 *)
  0x9a080288;   (* adc x8, x20, x8 *)
  0x9b097c34;   (* mul x20, x1, x9 *)
  0x9b097c55;   (* mul x21, x2, x9 *)
  0x9bc97c36;   (* umulh x22, x1, x9 *)
  0xab1401ce;   (* adds x14, x14, x20 *)
  0xba1501ef;   (* adcs x15, x15, x21 *)
  0x9b097c74;   (* mul x20, x3, x9 *)
  0xba140210;   (* adcs x16, x16, x20 *)
  0x9b097c94;   (* mul x20, x4, x9 *)
  0xba140231;   (* adcs x17, x17, x20 *)
  0x9b097cd4;   (* mul x20, x6, x9 *)
  0xba140273;   (* adcs x19, x19, x20 *)
  0x9b097cf4;   (* mul x20, x7, x9 *)
  0xba140108;   (* adcs x8, x8, x20 *)
  0x9a1f03f4;   (* adc x20, xzr, xzr *)
  0x9bc97c55;   (* umulh x21, x2, x9 *)
  0xab1601ef;   (* adds x15, x15, x22 *)
  0xba150210;   (* adcs x16, x16, x21 *)
  0x9bc97c75;   (* umulh x21, x3, x9 *)
  0xba150231;   (* adcs x17, x17, x21 *)
  0x9bc97c95;   (* umulh x21, x4, x9 *)
  0xba150273;   (* adcs x19, x19, x21 *)
  0x9bc97cd5;   (* umulh x21, x6, x9 *)
  0xba150108;   (* adcs x8, x8, x21 *)
  0x9bc97ce9;   (* umulh x9, x7, x9 *)
  0x9a090289;   (* adc x9, x20, x9 *)
  0x9b0a7c54;   (* mul x20, x2, x10 *)
  0x9b0a7c35;   (* mul x21, x1, x10 *)
  0x9b0a7c76;   (* mul x22, x3, x10 *)
  0x9b0a7c97;   (* mul x23, x4, x10 *)
  0x9bca7c78;   (* umulh x24, x3, x10 *)
  0xab1501ef;   (* adds x15, x15, x21 *)
  0xba140210;   (* adcs x16, x16, x20 *)
  0xba160231;   (* adcs x17, x17, x22 *)
  0xba170273;   (* adcs x19, x19, x23 *)
  0x9b0a7cd4;   (* mul x20, x6, x10 *)
  0xba140108;   (* adcs x8, x8, x20 *)
  0x9b0a7cf4;   (* mul x20, x7, x10 *)
  0xba140129;   (* adcs x9, x9, x20 *)
  0x9a1f03f4;   (* adc x20, xzr, xzr *)
  0x9b057c25;   (* mul x5, x1, x5 *)
  0x9b0b7c35;   (* mul x21, x1, x11 *)
  0xa9193fce;   (* stp x14, x15, [x30, #400] *)
  0x9bca7c2e;   (* umulh x14, x1, x10 *)
  0xa91837c5;   (* stp x5, x13, [x30, #384] *)
  0x9bca7c45;   (* umulh x5, x2, x10 *)
  0x9bca7c8d;   (* umulh x13, x4, x10 *)
  0x9b0b7c4f;   (* mul x15, x2, x11 *)
  0x9bcb7c36;   (* umulh x22, x1, x11 *)
  0xab0e020e;   (* adds x14, x16, x14 *)
  0xba050225;   (* adcs x5, x17, x5 *)
  0xba180270;   (* adcs x16, x19, x24 *)
  0xba0d0108;   (* adcs x8, x8, x13 *)
  0x9bca7ccd;   (* umulh x13, x6, x10 *)
  0xba0d0129;   (* adcs x9, x9, x13 *)
  0x9bca7cea;   (* umulh x10, x7, x10 *)
  0x9a0a028a;   (* adc x10, x20, x10 *)
  0xab1501cd;   (* adds x13, x14, x21 *)
  0xba0f00a5;   (* adcs x5, x5, x15 *)
  0x9b0b7c6e;   (* mul x14, x3, x11 *)
  0xba0e020e;   (* adcs x14, x16, x14 *)
  0x9b0b7c8f;   (* mul x15, x4, x11 *)
  0xba0f0108;   (* adcs x8, x8, x15 *)
  0x9b0b7ccf;   (* mul x15, x6, x11 *)
  0xba0f0129;   (* adcs x9, x9, x15 *)
  0x9b0b7cef;   (* mul x15, x7, x11 *)
  0xba0f014a;   (* adcs x10, x10, x15 *)
  0x9a1f03ef;   (* adc x15, xzr, xzr *)
  0x9bcb7c50;   (* umulh x16, x2, x11 *)
  0x9bcb7c71;   (* umulh x17, x3, x11 *)
  0x9b0c7c33;   (* mul x19, x1, x12 *)
  0x9bcb7c94;   (* umulh x20, x4, x11 *)
  0xab1600a5;   (* adds x5, x5, x22 *)
  0xba1001ce;   (* adcs x14, x14, x16 *)
  0xba110108;   (* adcs x8, x8, x17 *)
  0xba140129;   (* adcs x9, x9, x20 *)
  0x9bcb7cd0;   (* umulh x16, x6, x11 *)
  0xba10014a;   (* adcs x10, x10, x16 *)
  0x9bcb7ceb;   (* umulh x11, x7, x11 *)
  0x9a0b01eb;   (* adc x11, x15, x11 *)
  0x9b0c7c4f;   (* mul x15, x2, x12 *)
  0x9bcc7c21;   (* umulh x1, x1, x12 *)
  0xab1300a5;   (* adds x5, x5, x19 *)
  0xba0f01ce;   (* adcs x14, x14, x15 *)
  0x9b0c7c6f;   (* mul x15, x3, x12 *)
  0xba0f0108;   (* adcs x8, x8, x15 *)
  0x9b0c7c8f;   (* mul x15, x4, x12 *)
  0xba0f0129;   (* adcs x9, x9, x15 *)
  0x9b0c7ccf;   (* mul x15, x6, x12 *)
  0xba0f014a;   (* adcs x10, x10, x15 *)
  0x9b0c7cef;   (* mul x15, x7, x12 *)
  0xba0f016b;   (* adcs x11, x11, x15 *)
  0x9a1f03ef;   (* adc x15, xzr, xzr *)
  0x9bcc7c42;   (* umulh x2, x2, x12 *)
  0xa91a17cd;   (* stp x13, x5, [x30, #416] *)
  0x9bcc7c63;   (* umulh x3, x3, x12 *)
  0x9bcc7c84;   (* umulh x4, x4, x12 *)
  0xab0101c1;   (* adds x1, x14, x1 *)
  0xba020102;   (* adcs x2, x8, x2 *)
  0xba030123;   (* adcs x3, x9, x3 *)
  0xba040144;   (* adcs x4, x10, x4 *)
  0x9bcc7cc5;   (* umulh x5, x6, x12 *)
  0xba050165;   (* adcs x5, x11, x5 *)
  0x9bcc7ce6;   (* umulh x6, x7, x12 *)
  0x9a0601e6;   (* adc x6, x15, x6 *)
  0xa91b0bc1;   (* stp x1, x2, [x30, #432] *)
  0xa91c13c3;   (* stp x3, x4, [x30, #448] *)
  0xa91d1bc5;   (* stp x5, x6, [x30, #464] *)
  0xa9520bc1;   (* ldp x1, x2, [x30, #288] *)
  0xa95313c3;   (* ldp x3, x4, [x30, #304] *)
  0xf94063c5;   (* ldr x5, [x30, #192] *)
  0xb2407fe6;   (* mov x6, #0xffffffff // #4294967295 *)
  0xd2800027;   (* mov x7, #0x1 // #1 *)
  0xa95427c8;   (* ldp x8, x9, [x30, #320] *)
  0xf94067ca;   (* ldr x10, [x30, #200] *)
  0xf9406bcb;   (* ldr x11, [x30, #208] *)
  0xf9406fcc;   (* ldr x12, [x30, #216] *)
  0xf94073cd;   (* ldr x13, [x30, #224] *)
  0xf94077ce;   (* ldr x14, [x30, #232] *)
  0x9b057c4f;   (* mul x15, x2, x5 *)
  0x9bc57c30;   (* umulh x16, x1, x5 *)
  0x9b057c71;   (* mul x17, x3, x5 *)
  0x9bc57c53;   (* umulh x19, x2, x5 *)
  0x9bc57c74;   (* umulh x20, x3, x5 *)
  0x9b0a7c35;   (* mul x21, x1, x10 *)
  0x9b0a7c56;   (* mul x22, x2, x10 *)
  0xab1001ef;   (* adds x15, x15, x16 *)
  0xba130230;   (* adcs x16, x17, x19 *)
  0x9b057c91;   (* mul x17, x4, x5 *)
  0xba140231;   (* adcs x17, x17, x20 *)
  0x9b057d13;   (* mul x19, x8, x5 *)
  0x9bc57c94;   (* umulh x20, x4, x5 *)
  0xba140273;   (* adcs x19, x19, x20 *)
  0x9b057d34;   (* mul x20, x9, x5 *)
  0x9bc57d17;   (* umulh x23, x8, x5 *)
  0xba170294;   (* adcs x20, x20, x23 *)
  0x9bc57d37;   (* umulh x23, x9, x5 *)
  0x9a1f02f7;   (* adc x23, x23, xzr *)
  0x9b0a7c78;   (* mul x24, x3, x10 *)
  0xab1501ef;   (* adds x15, x15, x21 *)
  0xba160210;   (* adcs x16, x16, x22 *)
  0xba180231;   (* adcs x17, x17, x24 *)
  0x9b0a7c95;   (* mul x21, x4, x10 *)
  0xba150273;   (* adcs x19, x19, x21 *)
  0x9b0a7d15;   (* mul x21, x8, x10 *)
  0xba150294;   (* adcs x20, x20, x21 *)
  0x9b0a7d35;   (* mul x21, x9, x10 *)
  0xba1502f5;   (* adcs x21, x23, x21 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9b0b7c37;   (* mul x23, x1, x11 *)
  0x9b0b7c58;   (* mul x24, x2, x11 *)
  0x9bca7c39;   (* umulh x25, x1, x10 *)
  0xab190210;   (* adds x16, x16, x25 *)
  0x9bca7c59;   (* umulh x25, x2, x10 *)
  0xba190231;   (* adcs x17, x17, x25 *)
  0x9bca7c79;   (* umulh x25, x3, x10 *)
  0xba190273;   (* adcs x19, x19, x25 *)
  0x9bca7c99;   (* umulh x25, x4, x10 *)
  0xba190294;   (* adcs x20, x20, x25 *)
  0x9bca7d19;   (* umulh x25, x8, x10 *)
  0xba1902b5;   (* adcs x21, x21, x25 *)
  0x9bca7d2a;   (* umulh x10, x9, x10 *)
  0x9a0a02ca;   (* adc x10, x22, x10 *)
  0xab170210;   (* adds x16, x16, x23 *)
  0xba180231;   (* adcs x17, x17, x24 *)
  0x9b0b7c76;   (* mul x22, x3, x11 *)
  0xba160273;   (* adcs x19, x19, x22 *)
  0x9b0b7c96;   (* mul x22, x4, x11 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b0b7d16;   (* mul x22, x8, x11 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0b7d36;   (* mul x22, x9, x11 *)
  0xba16014a;   (* adcs x10, x10, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9b0c7c37;   (* mul x23, x1, x12 *)
  0x9b057c25;   (* mul x5, x1, x5 *)
  0x9bcb7c38;   (* umulh x24, x1, x11 *)
  0xab180231;   (* adds x17, x17, x24 *)
  0x9bcb7c58;   (* umulh x24, x2, x11 *)
  0xba180273;   (* adcs x19, x19, x24 *)
  0x9bcb7c78;   (* umulh x24, x3, x11 *)
  0xba180294;   (* adcs x20, x20, x24 *)
  0x9bcb7c98;   (* umulh x24, x4, x11 *)
  0xba1802b5;   (* adcs x21, x21, x24 *)
  0x9bcb7d18;   (* umulh x24, x8, x11 *)
  0xba18014a;   (* adcs x10, x10, x24 *)
  0x9bcb7d2b;   (* umulh x11, x9, x11 *)
  0x9a0b02cb;   (* adc x11, x22, x11 *)
  0xab170231;   (* adds x17, x17, x23 *)
  0x9b0c7c56;   (* mul x22, x2, x12 *)
  0xba160273;   (* adcs x19, x19, x22 *)
  0x9b0c7c76;   (* mul x22, x3, x12 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b0c7c96;   (* mul x22, x4, x12 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0c7d16;   (* mul x22, x8, x12 *)
  0xba16014a;   (* adcs x10, x10, x22 *)
  0x9b0c7d36;   (* mul x22, x9, x12 *)
  0xba16016b;   (* adcs x11, x11, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9bcc7c37;   (* umulh x23, x1, x12 *)
  0xab170273;   (* adds x19, x19, x23 *)
  0x9bcc7c57;   (* umulh x23, x2, x12 *)
  0xba170294;   (* adcs x20, x20, x23 *)
  0x9bcc7c77;   (* umulh x23, x3, x12 *)
  0xba1702b5;   (* adcs x21, x21, x23 *)
  0x9bcc7c97;   (* umulh x23, x4, x12 *)
  0xba17014a;   (* adcs x10, x10, x23 *)
  0x9bcc7d17;   (* umulh x23, x8, x12 *)
  0xba17016b;   (* adcs x11, x11, x23 *)
  0x9bcc7d2c;   (* umulh x12, x9, x12 *)
  0x9a0c02cc;   (* adc x12, x22, x12 *)
  0x9b0d7c36;   (* mul x22, x1, x13 *)
  0xab160273;   (* adds x19, x19, x22 *)
  0x9b0d7c56;   (* mul x22, x2, x13 *)
  0xba160294;   (* adcs x20, x20, x22 *)
  0x9b0d7c76;   (* mul x22, x3, x13 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0d7c96;   (* mul x22, x4, x13 *)
  0xba16014a;   (* adcs x10, x10, x22 *)
  0x9b0d7d16;   (* mul x22, x8, x13 *)
  0xba16016b;   (* adcs x11, x11, x22 *)
  0x9b0d7d36;   (* mul x22, x9, x13 *)
  0xba16018c;   (* adcs x12, x12, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0x9bcd7c37;   (* umulh x23, x1, x13 *)
  0xab170294;   (* adds x20, x20, x23 *)
  0x9bcd7c57;   (* umulh x23, x2, x13 *)
  0xba1702b5;   (* adcs x21, x21, x23 *)
  0x9bcd7c77;   (* umulh x23, x3, x13 *)
  0xba17014a;   (* adcs x10, x10, x23 *)
  0x9bcd7c97;   (* umulh x23, x4, x13 *)
  0xba17016b;   (* adcs x11, x11, x23 *)
  0x9bcd7d17;   (* umulh x23, x8, x13 *)
  0xba17018c;   (* adcs x12, x12, x23 *)
  0x9bcd7d2d;   (* umulh x13, x9, x13 *)
  0x9a0d02cd;   (* adc x13, x22, x13 *)
  0x9b0e7c36;   (* mul x22, x1, x14 *)
  0x9bce7c21;   (* umulh x1, x1, x14 *)
  0xab160294;   (* adds x20, x20, x22 *)
  0x9b0e7c56;   (* mul x22, x2, x14 *)
  0xba1602b5;   (* adcs x21, x21, x22 *)
  0x9b0e7c76;   (* mul x22, x3, x14 *)
  0xba16014a;   (* adcs x10, x10, x22 *)
  0x9b0e7c96;   (* mul x22, x4, x14 *)
  0xba16016b;   (* adcs x11, x11, x22 *)
  0x9b0e7d16;   (* mul x22, x8, x14 *)
  0xba16018c;   (* adcs x12, x12, x22 *)
  0x9b0e7d36;   (* mul x22, x9, x14 *)
  0xba1601ad;   (* adcs x13, x13, x22 *)
  0x9a1f03f6;   (* adc x22, xzr, xzr *)
  0xa95863d7;   (* ldp x23, x24, [x30, #384] *)
  0xab0102a1;   (* adds x1, x21, x1 *)
  0x9bce7c42;   (* umulh x2, x2, x14 *)
  0xba020142;   (* adcs x2, x10, x2 *)
  0x9bce7c63;   (* umulh x3, x3, x14 *)
  0xba030163;   (* adcs x3, x11, x3 *)
  0x9bce7c84;   (* umulh x4, x4, x14 *)
  0xba040184;   (* adcs x4, x12, x4 *)
  0x9bce7d08;   (* umulh x8, x8, x14 *)
  0xba0801a8;   (* adcs x8, x13, x8 *)
  0x9bce7d29;   (* umulh x9, x9, x14 *)
  0x9a0902c9;   (* adc x9, x22, x9 *)
  0xab0502e5;   (* adds x5, x23, x5 *)
  0xba0f030a;   (* adcs x10, x24, x15 *)
  0xa95933cb;   (* ldp x11, x12, [x30, #400] *)
  0xba10016b;   (* adcs x11, x11, x16 *)
  0xba11018c;   (* adcs x12, x12, x17 *)
  0xa95a3bcd;   (* ldp x13, x14, [x30, #416] *)
  0xba1301ad;   (* adcs x13, x13, x19 *)
  0xba1401ce;   (* adcs x14, x14, x20 *)
  0xa95b43cf;   (* ldp x15, x16, [x30, #432] *)
  0xba0101e1;   (* adcs x1, x15, x1 *)
  0xba020202;   (* adcs x2, x16, x2 *)
  0xa95c43cf;   (* ldp x15, x16, [x30, #448] *)
  0xba0301e3;   (* adcs x3, x15, x3 *)
  0xba040204;   (* adcs x4, x16, x4 *)
  0xa95d43cf;   (* ldp x15, x16, [x30, #464] *)
  0xba0801e8;   (* adcs x8, x15, x8 *)
  0xba090209;   (* adcs x9, x16, x9 *)
  0x9a1f03ef;   (* adc x15, xzr, xzr *)
  0xd3607c30;   (* lsl x16, x1, #32 *)
  0xab050025;   (* adds x5, x1, x5 *)
  0xba0a004a;   (* adcs x10, x2, x10 *)
  0xba0b006b;   (* adcs x11, x3, x11 *)
  0xba0c008c;   (* adcs x12, x4, x12 *)
  0xba0d010d;   (* adcs x13, x8, x13 *)
  0xba0e012e;   (* adcs x14, x9, x14 *)
  0xba1f01f1;   (* adcs x17, x15, xzr *)
  0x93c18053;   (* extr x19, x2, x1, #32 *)
  0xab010261;   (* adds x1, x19, x1 *)
  0x93c28074;   (* extr x20, x3, x2, #32 *)
  0xba020282;   (* adcs x2, x20, x2 *)
  0x93c38095;   (* extr x21, x4, x3, #32 *)
  0xba0302a3;   (* adcs x3, x21, x3 *)
  0x93c48116;   (* extr x22, x8, x4, #32 *)
  0xba0402c4;   (* adcs x4, x22, x4 *)
  0x93c88137;   (* extr x23, x9, x8, #32 *)
  0xba0802e8;   (* adcs x8, x23, x8 *)
  0x93c981f8;   (* extr x24, x15, x9, #32 *)
  0xba090309;   (* adcs x9, x24, x9 *)
  0xba1f01ef;   (* adcs x15, x15, xzr *)
  0xab10014a;   (* adds x10, x10, x16 *)
  0xba010161;   (* adcs x1, x11, x1 *)
  0xba020182;   (* adcs x2, x12, x2 *)
  0xba0301a3;   (* adcs x3, x13, x3 *)
  0xba0401c4;   (* adcs x4, x14, x4 *)
  0xba080228;   (* adcs x8, x17, x8 *)
  0xba1f0129;   (* adcs x9, x9, xzr *)
  0x9a1f01eb;   (* adc x11, x15, xzr *)
  0xeb1000a5;   (* subs x5, x5, x16 *)
  0xfa13014a;   (* sbcs x10, x10, x19 *)
  0xfa140021;   (* sbcs x1, x1, x20 *)
  0xfa150042;   (* sbcs x2, x2, x21 *)
  0xfa160063;   (* sbcs x3, x3, x22 *)
  0xfa170084;   (* sbcs x4, x4, x23 *)
  0xfa180108;   (* sbcs x8, x8, x24 *)
  0xfa1f0129;   (* sbcs x9, x9, xzr *)
  0xda1f016b;   (* sbc x11, x11, xzr *)
  0xd3607d0c;   (* lsl x12, x8, #32 *)
  0x93c8812d;   (* extr x13, x9, x8, #32 *)
  0xab0c012e;   (* adds x14, x9, x12 *)
  0xba0d010f;   (* adcs x15, x8, x13 *)
  0x93c98170;   (* extr x16, x11, x9, #32 *)
  0xba100129;   (* adcs x9, x9, x16 *)
  0x9a1f0171;   (* adc x17, x11, xzr *)
  0xeb0c0108;   (* subs x8, x8, x12 *)
  0xfa0d01cc;   (* sbcs x12, x14, x13 *)
  0xcb0b020b;   (* sub x11, x16, x11 *)
  0xfa0b01eb;   (* sbcs x11, x15, x11 *)
  0xfa1f0129;   (* sbcs x9, x9, xzr *)
  0xda1f022d;   (* sbc x13, x17, xzr *)
  0xeb06010e;   (* subs x14, x8, x6 *)
  0xba060186;   (* adcs x6, x12, x6 *)
  0xba070167;   (* adcs x7, x11, x7 *)
  0xba1f012f;   (* adcs x15, x9, xzr *)
  0x9a1f01b0;   (* adc x16, x13, xzr *)
  0xab0800a8;   (* adds x8, x5, x8 *)
  0xba0c014c;   (* adcs x12, x10, x12 *)
  0xba0b002b;   (* adcs x11, x1, x11 *)
  0xba090049;   (* adcs x9, x2, x9 *)
  0xba0d006d;   (* adcs x13, x3, x13 *)
  0x9a1f0091;   (* adc x17, x4, xzr *)
  0xab0e00a5;   (* adds x5, x5, x14 *)
  0xba060146;   (* adcs x6, x10, x6 *)
  0xba070021;   (* adcs x1, x1, x7 *)
  0xba0f0042;   (* adcs x2, x2, x15 *)
  0xba100063;   (* adcs x3, x3, x16 *)
  0xba1f0084;   (* adcs x4, x4, xzr *)
  0x9a8820a5;   (* csel x5, x5, x8, cs // cs = hs, nlast *)
  0x9a8c20c6;   (* csel x6, x6, x12, cs // cs = hs, nlast *)
  0x9a8b2021;   (* csel x1, x1, x11, cs // cs = hs, nlast *)
  0x9a892042;   (* csel x2, x2, x9, cs // cs = hs, nlast *)
  0x9a8d2063;   (* csel x3, x3, x13, cs // cs = hs, nlast *)
  0x9a912084;   (* csel x4, x4, x17, cs // cs = hs, nlast *)
  0xa9001bc5;   (* stp x5, x6, [x30] *)
  0xa9010bc1;   (* stp x1, x2, [x30, #16] *)
  0xa90213c3    (* stp x3, x4, [x30, #32] *)
];;

comb4_kernel_mcs :=
  ["sub_A0", comb4_kern_sub_A0_mc;
   "add_A2", comb4_kern_add_A2_mc;
   "half_A24", comb4_kern_half_A24_mc;
   "nadd_L59", comb4_kern_nadd_L59_mc;
   "mul_A8", comb4_kern_mul_A8_mc;
   "sqr_A22", comb4_kern_sqr_A22_mc;
   "red12_A12", comb4_kern_red12_A12_mc;
   "red13_A52", comb4_kern_red13_A52_mc;
   "gdot_L50", comb4_kern_gdot_L50_mc];;
(* the driver data of the kernels *)
(* driver data of a kernel: node 0 of region A alone, 27 steps *)

let comb4_region_kern_sub_A0 = comb4_mk_region "kern_sub_A0" 0x0 27
 [(0, "G", "sub", "0", ["eA"], ["v1"; "v0"], [("eA",("x28",48));
   ("v1",("x26",240)); ("v0",("x26",192))], (p384_comb4_runs [1,27]),
   ["ldp x5, x6, [x26, #240]"; "ldp x4, x3, [x26, #192]"; "subs x5, x5, x4";
   "sbcs x6, x6, x3"; "ldp x7, x8, [x26, #240+16]";
   "ldp x4, x3, [x26, #192+16]"; "sbcs x7, x7, x4"; "sbcs x8, x8, x3";
   "ldp x9, x10, [x26, #240+32]"; "ldp x4, x3, [x26, #192+32]";
   "sbcs x9, x9, x4"; "sbcs x10, x10, x3"; "csetm x3, lo";
   "mov x4, #4294967295"; "and x4, x4, x3"; "adds x5, x5, x4";
   "eor x4, x4, x3"; "adcs x6, x6, x4"; "mov x4, #-2"; "and x4, x4, x3";
   "adcs x7, x7, x4"; "adcs x8, x8, x3"; "adcs x9, x9, x3"; "adc x10, x10, x3";
   "stp x5, x6, [x28, #48]"; "stp x7, x8, [x28, #48+16]";
   "stp x9, x10, [x28, #48+32]"])]
 (replicate 0 27)
 []
 []
 [("eA",("x28",48))];;
(* driver data of a kernel: node 2 of region A alone, 38 steps *)

let comb4_region_kern_add_A2 = comb4_mk_region "kern_add_A2" 0x0 38
 [(2, "G", "add", "0", ["sA0"], ["v0"; "v1"], [("sA0",("x28",336));
   ("v0",("x26",192)); ("v1",("x26",240))], (p384_comb4_runs [1,38]),
   ["ldp x3, x4, [x26, #192]"; "ldp x9, x10, [x26, #240]"; "adds x3, x3, x9";
   "adcs x4, x4, x10"; "ldp x5, x6, [x26, #192+16]";
   "ldp x9, x10, [x26, #240+16]"; "adcs x5, x5, x9"; "adcs x6, x6, x10";
   "ldp x7, x8, [x26, #192+32]"; "ldp x9, x10, [x26, #240+32]";
   "adcs x7, x7, x9"; "adcs x8, x8, x10"; "adc x10, xzr, xzr";
   "mov x9, #0x00000000ffffffff"; "subs xzr, x3, x9";
   "mov x9, #0xffffffff00000000"; "sbcs xzr, x4, x9";
   "mov x9, #0xfffffffffffffffe"; "sbcs xzr, x5, x9"; "adcs xzr, x6, xzr";
   "adcs xzr, x7, xzr"; "adcs xzr, x8, xzr"; "adcs x10, x10, xzr";
   "csetm x10, ne"; "mov x9, #0x00000000ffffffff"; "and x9, x9, x10";
   "subs x3, x3, x9"; "eor x9, x9, x10"; "sbcs x4, x4, x9";
   "mov x9, #0xfffffffffffffffe"; "and x9, x9, x10"; "sbcs x5, x5, x9";
   "sbcs x6, x6, x10"; "sbcs x7, x7, x10"; "sbc x8, x8, x10";
   "stp x3, x4, [x28, #336]"; "stp x5, x6, [x28, #336+16]";
   "stp x7, x8, [x28, #336+32]"])]
 (replicate 0 38)
 []
 []
 [("sA0",("x28",336))];;
(* driver data of a kernel: node 24 of region A alone, 24 steps *)

let comb4_region_kern_half_A24 = comb4_mk_region "kern_half_A24" 0x0 24
 [(24, "G", "half", "0", ["f0"], ["Q2"], [("f0",("x28",240));
   ("Q2",("x30",0))], (p384_comb4_runs [1,24]), ["ldp x3, x4, [x30, #0]";
   "ldp x5, x6, [x30, #0+16]"; "ldp x7, x8, [x30, #0+32]"; "and x10, x3, #1";
   "neg x10, x10"; "and x11, x10, #0x00000000ffffffff"; "adds x3, x3, x11";
   "and x11, x10, #0xffffffff00000000"; "adcs x4, x4, x11";
   "and x11, x10, #0xfffffffffffffffe"; "adcs x5, x5, x11"; "adcs x6, x6, x10";
   "adcs x7, x7, x10"; "adcs x8, x8, x10"; "adc x9, xzr, xzr";
   "extr x3, x4, x3, #1"; "extr x4, x5, x4, #1"; "extr x5, x6, x5, #1";
   "extr x6, x7, x6, #1"; "extr x7, x8, x7, #1"; "extr x8, x9, x8, #1";
   "stp x3, x4, [x28, #240]"; "stp x5, x6, [x28, #240+16]";
   "stp x7, x8, [x28, #240+32]"])]
 (replicate 0 24)
 []
 []
 [("f0",("x28",240))];;
(* driver data of a kernel: node 59 of region loop alone, 36 steps *)

let comb4_region_kern_nadd_L59 = comb4_mk_region "kern_nadd_L59" 0x0 36
 [(59, "G", "nadd", "0", ["nAR"], ["xA"; "xR"], [("nAR",("x28",288));
   ("xA",("x30",0)); ("xR",("x28",96))], (p384_comb4_runs [1,36]),
   ["ldp x3, x4, [x30, #0]"; "ldp x9, x10, [x28, #96]"; "adds x3, x3, x9";
   "adcs x4, x4, x10"; "ldp x5, x6, [x30, #0+16]";
   "ldp x9, x10, [x28, #96+16]"; "adcs x5, x5, x9"; "adcs x6, x6, x10";
   "ldp x7, x8, [x30, #0+32]"; "ldp x9, x10, [x28, #96+32]"; "adcs x7, x7, x9";
   "adcs x8, x8, x10"; "adc x11, xzr, xzr"; "mov x9, #0x00000000ffffffff";
   "subs x3, x9, x3"; "mov x10, #0xffffffff00000000"; "sbcs x4, x10, x4";
   "mov x12, #0xfffffffffffffffe"; "sbcs x5, x12, x5"; "mov x13, #-1";
   "sbcs x6, x13, x6"; "sbcs x7, x13, x7"; "sbcs x8, x13, x8";
   "sbc x11, xzr, x11"; "and x9, x9, x11"; "adds x3, x3, x9";
   "and x10, x10, x11"; "adcs x4, x4, x10"; "and x12, x12, x11";
   "adcs x5, x5, x12"; "adcs x6, x6, x11"; "adcs x7, x7, x11";
   "adc x8, x8, x11"; "stp x3, x4, [x28, #288]"; "stp x5, x6, [x28, #288+16]";
   "stp x7, x8, [x28, #288+32]"])]
 (replicate 0 36)
 []
 []
 [("nAR",("x28",288))];;
(* driver data of a kernel: node 8 of region A alone, 220 steps *)

let comb4_region_kern_mul_A8 = comb4_mk_region "kern_mul_A8" 0x0 220
 [(8, "G", "mul", "0", ["g"], ["d0"; "d1"], [("g",("x28",192));
   ("d0",("sp",288)); ("d1",("sp",432))], (p384_comb4_runs [1,220]),
   ["ldp x3, x4, [sp, #288]"; "ldp x5, x6, [sp, #288+16]";
   "ldp x7, x8, [sp, #432]"; "mov x10, #1"; "ldp x1, x11, [sp, #288+32]";
   "ldp x12, x13, [sp, #432+16]"; "ldp x2, x14, [sp, #432+32]";
   "mul x15, x4, x7"; "umulh x16, x3, x7"; "mul x17, x5, x7";
   "umulh x19, x4, x7"; "umulh x20, x5, x7"; "mul x21, x3, x8";
   "mul x22, x4, x8"; "adds x15, x15, x16"; "adcs x16, x17, x19";
   "mul x17, x6, x7"; "adcs x17, x17, x20"; "mul x19, x1, x7";
   "umulh x20, x6, x7"; "adcs x19, x19, x20"; "mul x20, x11, x7";
   "umulh x23, x1, x7"; "adcs x20, x20, x23"; "umulh x23, x11, x7";
   "adc x23, x23, xzr"; "mul x24, x5, x8"; "adds x15, x15, x21";
   "adcs x16, x16, x22"; "adcs x17, x17, x24"; "mul x21, x6, x8";
   "adcs x19, x19, x21"; "mul x21, x1, x8"; "adcs x20, x20, x21";
   "mul x21, x11, x8"; "adcs x21, x23, x21"; "adc x22, xzr, xzr";
   "mul x23, x3, x12"; "mul x24, x4, x12"; "umulh x25, x3, x8";
   "adds x16, x16, x25"; "umulh x25, x4, x8"; "adcs x17, x17, x25";
   "umulh x25, x5, x8"; "adcs x19, x19, x25"; "umulh x25, x6, x8";
   "adcs x20, x20, x25"; "umulh x25, x1, x8"; "adcs x21, x21, x25";
   "umulh x8, x11, x8"; "adc x8, x22, x8"; "adds x16, x16, x23";
   "adcs x17, x17, x24"; "mul x22, x5, x12"; "adcs x19, x19, x22";
   "mul x22, x6, x12"; "adcs x20, x20, x22"; "mul x22, x1, x12";
   "adcs x21, x21, x22"; "mul x22, x11, x12"; "adcs x8, x8, x22";
   "adc x22, xzr, xzr"; "mul x23, x3, x13"; "mul x7, x3, x7";
   "umulh x24, x3, x12"; "adds x17, x17, x24"; "umulh x24, x4, x12";
   "adcs x19, x19, x24"; "umulh x24, x5, x12"; "adcs x20, x20, x24";
   "umulh x24, x6, x12"; "adcs x21, x21, x24"; "umulh x24, x1, x12";
   "adcs x8, x8, x24"; "umulh x12, x11, x12"; "adc x12, x22, x12";
   "adds x17, x17, x23"; "mul x22, x4, x13"; "adcs x19, x19, x22";
   "mul x22, x5, x13"; "adcs x20, x20, x22"; "mul x22, x6, x13";
   "adcs x21, x21, x22"; "mul x22, x1, x13"; "adcs x8, x8, x22";
   "mul x22, x11, x13"; "adcs x12, x12, x22"; "adc x22, xzr, xzr";
   "umulh x23, x3, x13"; "adds x19, x19, x23"; "umulh x23, x4, x13";
   "adcs x20, x20, x23"; "umulh x23, x5, x13"; "adcs x21, x21, x23";
   "umulh x23, x6, x13"; "adcs x8, x8, x23"; "umulh x23, x1, x13";
   "adcs x12, x12, x23"; "umulh x13, x11, x13"; "adc x13, x22, x13";
   "mul x22, x3, x2"; "adds x19, x19, x22"; "mul x22, x4, x2";
   "adcs x20, x20, x22"; "mul x22, x5, x2"; "adcs x21, x21, x22";
   "mul x22, x6, x2"; "adcs x8, x8, x22"; "mul x22, x1, x2";
   "adcs x12, x12, x22"; "mul x22, x11, x2"; "adcs x13, x13, x22";
   "adc x22, xzr, xzr"; "umulh x23, x3, x2"; "adds x20, x20, x23";
   "umulh x23, x4, x2"; "adcs x21, x21, x23"; "umulh x23, x5, x2";
   "adcs x8, x8, x23"; "umulh x23, x6, x2"; "adcs x12, x12, x23";
   "umulh x23, x1, x2"; "adcs x13, x13, x23"; "umulh x2, x11, x2";
   "adc x2, x22, x2"; "mul x22, x3, x14"; "umulh x3, x3, x14";
   "adds x20, x20, x22"; "mul x22, x4, x14"; "adcs x21, x21, x22";
   "mul x22, x5, x14"; "adcs x8, x8, x22"; "mul x22, x6, x14";
   "adcs x12, x12, x22"; "mul x22, x1, x14"; "adcs x13, x13, x22";
   "mul x22, x11, x14"; "adcs x2, x2, x22"; "adc x22, xzr, xzr";
   "umulh x4, x4, x14"; "adds x3, x21, x3"; "adcs x4, x8, x4";
   "umulh x5, x5, x14"; "adcs x5, x12, x5"; "umulh x6, x6, x14";
   "adcs x6, x13, x6"; "umulh x1, x1, x14"; "adcs x1, x2, x1";
   "umulh x2, x11, x14"; "adc x2, x22, x2"; "adds x7, x7, x3";
   "adcs x8, x15, x4"; "adcs x11, x16, x5"; "adcs x12, x17, x6";
   "adcs x13, x19, x1"; "adcs x14, x20, x2"; "adc x15, x10, xzr";
   "lsl x16, x3, #32"; "extr x17, x4, x3, #32"; "adds x3, x17, x3";
   "extr x19, x5, x4, #32"; "adcs x4, x19, x4"; "extr x20, x6, x5, #32";
   "adcs x5, x20, x5"; "extr x21, x1, x6, #32"; "adcs x6, x21, x6";
   "extr x22, x2, x1, #32"; "adcs x1, x22, x1"; "lsr x23, x2, #32";
   "adcs x2, x23, x2"; "adc x24, xzr, xzr"; "adds x8, x8, x16";
   "adcs x3, x11, x3"; "adcs x4, x12, x4"; "adcs x5, x13, x5";
   "adcs x6, x14, x6"; "adcs x1, x15, x1"; "adcs x2, x2, xzr";
   "adc x11, x24, xzr"; "subs x7, x7, x16"; "sbcs x8, x8, x17";
   "sbcs x3, x3, x19"; "sbcs x4, x4, x20"; "sbcs x5, x5, x21";
   "sbcs x6, x6, x22"; "sbcs x1, x1, x23"; "sbcs x2, x2, xzr";
   "sbc x11, x11, xzr"; "lsl x12, x1, #32"; "extr x13, x2, x1, #32";
   "adds x14, x2, x12"; "adcs x15, x1, x13"; "extr x16, x11, x2, #32";
   "adcs x2, x2, x16"; "adc x17, x11, xzr"; "subs x1, x1, x12";
   "sbcs x12, x14, x13"; "sub x11, x16, x11"; "sbcs x11, x15, x11";
   "sbcs x2, x2, xzr"; "sbc x13, x17, xzr"; "adds x1, x7, x1";
   "adcs x7, x8, x12"; "adcs x3, x3, x11"; "adcs x2, x4, x2";
   "adcs x4, x5, x13"; "adcs x5, x6, xzr"; "csetm x8, cc";
   "and x9, x8, #0x00000000ffffffff"; "and x10, x8, #0xffffffff00000000";
   "and x11, x8, #0xfffffffffffffffe"; "adds x1, x1, x9"; "adcs x6, x7, x10";
   "adcs x3, x3, x11"; "adcs x2, x2, x8"; "adcs x4, x4, x8"; "adc x5, x5, x8";
   "stp x1, x6, [x28, #192]"; "stp x3, x2, [x28, #192+16]";
   "stp x4, x5, [x28, #192+32]"])]
 (replicate 0 220)
 []
 []
 [("g",("x28",192))];;
(* driver data of a kernel: node 22 of region A alone, 166 steps *)

let comb4_region_kern_sqr_A22 = comb4_mk_region "kern_sqr_A22" 0x0 166
 [(22, "G", "sqr", "0", ["Q2"], ["Q"], [("Q2",("x30",0)); ("Q",("x30",144))],
   (p384_comb4_runs [1,166]), ["ldp x3, x4, [x30, #144]";
   "ldp x5, x6, [x30, #144+16]"; "ldp x1, x7, [x30, #144+32]"; "mov x9, #1";
   "mul x10, x3, x5"; "umulh x11, x3, x4"; "mul x12, x3, x6";
   "umulh x13, x3, x5"; "mul x14, x3, x1"; "umulh x15, x3, x6";
   "umulh x16, x3, x1"; "mul x17, x4, x5"; "adds x10, x10, x11";
   "adcs x11, x12, x13"; "adcs x12, x14, x15"; "mul x13, x3, x7";
   "adcs x13, x13, x16"; "umulh x14, x3, x7"; "adc x14, x14, xzr";
   "mul x15, x4, x6"; "umulh x16, x4, x5"; "adds x11, x11, x17";
   "adcs x12, x12, x15"; "mul x15, x4, x1"; "adcs x13, x13, x15";
   "mul x15, x4, x7"; "adcs x14, x14, x15"; "adc x15, xzr, xzr";
   "umulh x17, x4, x6"; "umulh x19, x4, x1"; "umulh x20, x4, x7";
   "mul x21, x5, x6"; "adds x12, x12, x16"; "adcs x13, x13, x17";
   "adcs x14, x14, x19"; "adc x15, x15, x20"; "mul x16, x5, x1";
   "umulh x17, x5, x6"; "mul x19, x3, x4"; "mul x20, x5, x7";
   "adds x13, x13, x21"; "adcs x14, x14, x16"; "adcs x15, x15, x20";
   "adc x16, xzr, xzr"; "umulh x20, x5, x1"; "umulh x21, x3, x3";
   "umulh x22, x5, x7"; "mul x23, x6, x1"; "adds x14, x14, x17";
   "adcs x15, x15, x20"; "adc x16, x16, x22"; "mul x17, x4, x4";
   "umulh x4, x4, x4"; "adds x15, x15, x23"; "mul x20, x6, x7";
   "adcs x16, x16, x20"; "adc x20, xzr, xzr"; "umulh x22, x6, x1";
   "adds x16, x16, x22"; "umulh x22, x6, x7"; "adc x20, x20, x22";
   "mul x22, x1, x7"; "adds x20, x20, x22"; "adc x22, xzr, xzr";
   "adds x19, x19, x19"; "adcs x10, x10, x10"; "adcs x11, x11, x11";
   "adcs x12, x12, x12"; "adcs x13, x13, x13"; "adcs x14, x14, x14";
   "adcs x15, x15, x15"; "adcs x16, x16, x16"; "adcs x20, x20, x20";
   "umulh x23, x1, x7"; "add x22, x22, x23"; "adcs x22, x22, x22";
   "adc x23, xzr, xzr"; "adds x19, x19, x21"; "adcs x10, x10, x17";
   "adcs x4, x11, x4"; "mul x11, x5, x5"; "adcs x11, x12, x11";
   "umulh x5, x5, x5"; "adcs x5, x13, x5"; "mul x12, x6, x6";
   "adcs x12, x14, x12"; "umulh x6, x6, x6"; "adcs x6, x15, x6";
   "mul x13, x1, x1"; "adcs x13, x16, x13"; "umulh x1, x1, x1";
   "adcs x1, x20, x1"; "mul x14, x7, x7"; "adcs x14, x22, x14";
   "umulh x7, x7, x7"; "adc x7, x23, x7"; "mul x3, x3, x3";
   "lsl x15, x12, #32"; "extr x16, x6, x12, #32"; "extr x17, x13, x6, #32";
   "adds x3, x3, x12"; "adcs x19, x19, x6"; "adcs x10, x10, x13";
   "adcs x4, x4, x1"; "adcs x11, x11, x14"; "adcs x5, x5, x7";
   "adc x20, x9, xzr"; "subs x3, x3, x15"; "sbcs x19, x19, x16";
   "sbcs x10, x10, x17"; "extr x21, x1, x13, #32"; "sbcs x4, x4, x21";
   "extr x22, x14, x1, #32"; "sbcs x11, x11, x22"; "extr x23, x7, x14, #32";
   "sbcs x5, x5, x23"; "lsr x24, x7, #32"; "sbcs x20, x20, x24";
   "sbc x25, xzr, xzr"; "adds x12, x16, x12"; "adcs x6, x17, x6";
   "adcs x13, x21, x13"; "adcs x1, x22, x1"; "adcs x14, x23, x14";
   "adcs x7, x24, x7"; "adc x16, xzr, xzr"; "adds x15, x19, x15";
   "adcs x10, x10, x12"; "adcs x4, x4, x6"; "adcs x6, x11, x13";
   "adcs x1, x5, x1"; "adcs x5, x20, x14"; "adcs x7, x25, x7";
   "adc x11, x25, x16"; "lsl x12, x5, #32"; "extr x13, x7, x5, #32";
   "adds x14, x7, x12"; "adcs x16, x5, x13"; "extr x17, x11, x7, #32";
   "adcs x7, x7, x17"; "adc x19, x11, xzr"; "subs x5, x5, x12";
   "sbcs x12, x14, x13"; "sub x11, x17, x11"; "sbcs x11, x16, x11";
   "sbcs x7, x7, xzr"; "sbc x13, x19, xzr"; "adds x3, x3, x5";
   "adcs x5, x15, x12"; "adcs x10, x10, x11"; "adcs x4, x4, x7";
   "adcs x6, x6, x13"; "adcs x1, x1, xzr"; "csetm x8, cc";
   "and x9, x8, #0x00000000ffffffff"; "and x11, x8, #0xffffffff00000000";
   "and x12, x8, #0xfffffffffffffffe"; "adds x3, x3, x9"; "adcs x5, x5, x11";
   "adcs x7, x10, x12"; "adcs x4, x4, x8"; "adcs x6, x6, x8"; "adc x1, x1, x8";
   "stp x3, x5, [x30, #0]"; "stp x7, x4, [x30, #0+16]";
   "stp x6, x1, [x30, #0+32]"])]
 (replicate 0 166)
 []
 []
 [("Q2",("x30",0))];;
(* driver data of a kernel: node 12 of region A alone, 91 steps *)

let comb4_region_kern_red12_A12 = comb4_mk_region "kern_red12_A12" 0x0 91
 [(12, "G", "red12", "0", ["lA"], ["PB_lA"], [("lA",("x28",288));
   ("PB_lA",("sp",1648))], (p384_comb4_runs [1,91]), ["ldr x1, [sp, #1648]";
   "ldr x2, [sp, #1744]"; "ldr x3, [sp, #1760]"; "mov x4, #4294967295";
   "mov x5, #1"; "ldr x6, [sp, #1664]"; "ldr x7, [sp, #1680]";
   "ldr x8, [sp, #1776]"; "ldr x9, [sp, #1696]"; "ldr x10, [sp, #1792]";
   "ldr x11, [sp, #1808]"; "ldr x12, [sp, #1712]"; "ldr x13, [sp, #1728]";
   "ldr x14, [sp, #1824]"; "lsl x15, x2, #32"; "extr x16, x3, x2, #32";
   "adds x1, x1, x2"; "adcs x6, x6, x3"; "adcs x7, x7, x8"; "adcs x9, x9, x10";
   "adcs x12, x12, x11"; "adcs x13, x13, x14"; "adc x17, xzr, xzr";
   "extr x19, x8, x3, #32"; "adds x2, x16, x2"; "adcs x3, x19, x3";
   "extr x20, x10, x8, #32"; "adcs x8, x20, x8"; "extr x21, x11, x10, #32";
   "adcs x10, x21, x10"; "extr x22, x14, x11, #32"; "adcs x11, x22, x11";
   "lsr x23, x14, #32"; "adcs x14, x23, x14"; "adc x24, xzr, xzr";
   "adds x6, x6, x15"; "adcs x2, x7, x2"; "adcs x3, x9, x3";
   "adcs x7, x12, x8"; "adcs x8, x13, x10"; "adcs x9, x17, x11";
   "adcs x10, x14, xzr"; "adc x11, x24, xzr"; "subs x1, x1, x15";
   "sbcs x6, x6, x16"; "sbcs x2, x2, x19"; "sbcs x3, x3, x20";
   "sbcs x7, x7, x21"; "sbcs x8, x8, x22"; "sbcs x9, x9, x23";
   "sbcs x10, x10, xzr"; "sbc x11, x11, xzr"; "lsl x12, x9, #32";
   "extr x13, x10, x9, #32"; "adds x14, x10, x12"; "adcs x15, x9, x13";
   "extr x16, x11, x10, #32"; "adcs x10, x10, x16"; "adc x17, x11, xzr";
   "subs x9, x9, x12"; "sbcs x12, x14, x13"; "sub x11, x16, x11";
   "sbcs x11, x15, x11"; "sbcs x10, x10, xzr"; "sbc x13, x17, xzr";
   "subs x14, x9, x4"; "adcs x4, x12, x4"; "adcs x5, x11, x5";
   "adcs x15, x10, xzr"; "adc x16, x13, xzr"; "adds x9, x1, x9";
   "adcs x12, x6, x12"; "adcs x11, x2, x11"; "adcs x10, x3, x10";
   "adcs x13, x7, x13"; "adc x17, x8, xzr"; "adds x1, x1, x14";
   "adcs x4, x6, x4"; "adcs x2, x2, x5"; "adcs x3, x3, x15";
   "adcs x5, x7, x16"; "adcs x6, x8, xzr"; "csel x1, x1, x9, cs";
   "csel x4, x4, x12, cs"; "csel x2, x2, x11, cs"; "csel x3, x3, x10, cs";
   "csel x5, x5, x13, cs"; "csel x6, x6, x17, cs"; "stp x1, x4, [x28, #288]";
   "stp x2, x3, [x28, #304]"; "stp x5, x6, [x28, #320]"])]
 (replicate 0 91)
 []
 []
 [("lA",("x28",288))];;
(* driver data of a kernel: node 52 of region A alone, 92 steps *)

let comb4_region_kern_red13_A52 = comb4_mk_region "kern_red13_A52" 0x0 92
 [(52, "G", "red13", "0", ["yU"], ["PB_yU"], [("yU",("sp",48));
   ("PB_yU",("sp",1440))], (p384_comb4_runs [1,92]), ["ldr x1, [sp, #1440]";
   "ldr x2, [sp, #1536]"; "ldr x3, [sp, #1552]"; "mov x4, #4294967295";
   "mov x5, #1"; "ldr x6, [sp, #1456]"; "ldr x7, [sp, #1472]";
   "ldr x8, [sp, #1568]"; "ldr x9, [sp, #1488]"; "ldr x10, [sp, #1584]";
   "ldr x11, [sp, #1600]"; "ldr x12, [sp, #1504]"; "ldr x13, [sp, #1520]";
   "ldr x14, [sp, #1616]"; "ldr x15, [sp, #1632]"; "lsl x16, x2, #32";
   "extr x17, x3, x2, #32"; "adds x1, x2, x1"; "adcs x6, x3, x6";
   "adcs x7, x8, x7"; "adcs x9, x10, x9"; "adcs x12, x11, x12";
   "adcs x13, x14, x13"; "adcs x19, x15, xzr"; "extr x20, x8, x3, #32";
   "adds x2, x17, x2"; "adcs x3, x20, x3"; "extr x21, x10, x8, #32";
   "adcs x8, x21, x8"; "extr x22, x11, x10, #32"; "adcs x10, x22, x10";
   "extr x23, x14, x11, #32"; "adcs x11, x23, x11"; "extr x24, x15, x14, #32";
   "adcs x14, x24, x14"; "adcs x15, x15, xzr"; "adds x6, x6, x16";
   "adcs x2, x7, x2"; "adcs x3, x9, x3"; "adcs x7, x12, x8";
   "adcs x8, x13, x10"; "adcs x9, x19, x11"; "adcs x10, x14, xzr";
   "adc x11, x15, xzr"; "subs x1, x1, x16"; "sbcs x6, x6, x17";
   "sbcs x2, x2, x20"; "sbcs x3, x3, x21"; "sbcs x7, x7, x22";
   "sbcs x8, x8, x23"; "sbcs x9, x9, x24"; "sbcs x10, x10, xzr";
   "sbc x11, x11, xzr"; "lsl x12, x9, #32"; "extr x13, x10, x9, #32";
   "adds x14, x10, x12"; "adcs x15, x9, x13"; "extr x16, x11, x10, #32";
   "adcs x10, x10, x16"; "adc x17, x11, xzr"; "subs x9, x9, x12";
   "sbcs x12, x14, x13"; "sub x11, x16, x11"; "sbcs x11, x15, x11";
   "sbcs x10, x10, xzr"; "sbc x13, x17, xzr"; "subs x14, x9, x4";
   "adcs x4, x12, x4"; "adcs x5, x11, x5"; "adcs x15, x10, xzr";
   "adc x16, x13, xzr"; "adds x9, x1, x9"; "adcs x12, x6, x12";
   "adcs x11, x2, x11"; "adcs x10, x3, x10"; "adcs x13, x7, x13";
   "adc x17, x8, xzr"; "adds x1, x1, x14"; "adcs x4, x6, x4";
   "adcs x2, x2, x5"; "adcs x3, x3, x15"; "adcs x5, x7, x16";
   "adcs x6, x8, xzr"; "csel x1, x1, x9, cs"; "csel x4, x4, x12, cs";
   "csel x2, x2, x11, cs"; "csel x3, x3, x10, cs"; "csel x5, x5, x13, cs";
   "csel x6, x6, x17, cs"; "stp x1, x4, [sp, #48]"; "stp x2, x3, [sp, #64]";
   "stp x5, x6, [sp, #80]"])]
 (replicate 0 92)
 []
 []
 [("yU",("sp",48))];;
(* driver data of a kernel: node 50 of region loop alone, 408 steps *)

let comb4_region_kern_gdot_L50 = comb4_mk_region "kern_gdot_L50" 0x0 408
 [(50, "G", "gdot", "0", ["yR"], ["mR"; "xRt"; "f1"; "sY"], [("yR",("x30",0));
   ("mR",("x30",48)); ("xRt",("x28",240)); ("f1",("x30",288));
   ("sY",("x30",192))], (p384_comb4_runs [1,408]), ["ldp x1, x2, [x30, #48]";
   "ldp x3, x4, [x30, #64]"; "ldr x5, [x28, #240]"; "ldp x6, x7, [x30, #80]";
   "ldr x8, [x28, #248]"; "ldr x9, [x28, #256]"; "ldr x10, [x28, #264]";
   "ldr x11, [x28, #272]"; "ldr x12, [x28, #280]"; "mul x13, x2, x5";
   "umulh x14, x1, x5"; "mul x15, x3, x5"; "umulh x16, x2, x5";
   "umulh x17, x3, x5"; "mul x19, x1, x8"; "mul x20, x4, x5";
   "umulh x21, x4, x5"; "adds x13, x13, x14"; "adcs x14, x15, x16";
   "adcs x15, x20, x17"; "mul x16, x6, x5"; "adcs x16, x16, x21";
   "mul x17, x7, x5"; "umulh x20, x6, x5"; "adcs x17, x17, x20";
   "umulh x20, x7, x5"; "adc x20, x20, xzr"; "mul x21, x2, x8";
   "umulh x22, x1, x8"; "adds x13, x13, x19"; "adcs x14, x14, x21";
   "mul x19, x3, x8"; "adcs x15, x15, x19"; "mul x19, x4, x8";
   "adcs x16, x16, x19"; "mul x19, x6, x8"; "adcs x17, x17, x19";
   "mul x19, x7, x8"; "adcs x19, x20, x19"; "adc x20, xzr, xzr";
   "umulh x21, x2, x8"; "adds x14, x14, x22"; "adcs x15, x15, x21";
   "umulh x21, x3, x8"; "adcs x16, x16, x21"; "umulh x21, x4, x8";
   "adcs x17, x17, x21"; "umulh x21, x6, x8"; "adcs x19, x19, x21";
   "umulh x8, x7, x8"; "adc x8, x20, x8"; "mul x20, x1, x9"; "mul x21, x2, x9";
   "umulh x22, x1, x9"; "adds x14, x14, x20"; "adcs x15, x15, x21";
   "mul x20, x3, x9"; "adcs x16, x16, x20"; "mul x20, x4, x9";
   "adcs x17, x17, x20"; "mul x20, x6, x9"; "adcs x19, x19, x20";
   "mul x20, x7, x9"; "adcs x8, x8, x20"; "adc x20, xzr, xzr";
   "umulh x21, x2, x9"; "adds x15, x15, x22"; "adcs x16, x16, x21";
   "umulh x21, x3, x9"; "adcs x17, x17, x21"; "umulh x21, x4, x9";
   "adcs x19, x19, x21"; "umulh x21, x6, x9"; "adcs x8, x8, x21";
   "umulh x9, x7, x9"; "adc x9, x20, x9"; "mul x20, x2, x10";
   "mul x21, x1, x10"; "mul x22, x3, x10"; "mul x23, x4, x10";
   "umulh x24, x3, x10"; "adds x15, x15, x21"; "adcs x16, x16, x20";
   "adcs x17, x17, x22"; "adcs x19, x19, x23"; "mul x20, x6, x10";
   "adcs x8, x8, x20"; "mul x20, x7, x10"; "adcs x9, x9, x20";
   "adc x20, xzr, xzr"; "mul x5, x1, x5"; "mul x21, x1, x11";
   "stp x14, x15, [x30, #400]"; "umulh x14, x1, x10";
   "stp x5, x13, [x30, #384]"; "umulh x5, x2, x10"; "umulh x13, x4, x10";
   "mul x15, x2, x11"; "umulh x22, x1, x11"; "adds x14, x16, x14";
   "adcs x5, x17, x5"; "adcs x16, x19, x24"; "adcs x8, x8, x13";
   "umulh x13, x6, x10"; "adcs x9, x9, x13"; "umulh x10, x7, x10";
   "adc x10, x20, x10"; "adds x13, x14, x21"; "adcs x5, x5, x15";
   "mul x14, x3, x11"; "adcs x14, x16, x14"; "mul x15, x4, x11";
   "adcs x8, x8, x15"; "mul x15, x6, x11"; "adcs x9, x9, x15";
   "mul x15, x7, x11"; "adcs x10, x10, x15"; "adc x15, xzr, xzr";
   "umulh x16, x2, x11"; "umulh x17, x3, x11"; "mul x19, x1, x12";
   "umulh x20, x4, x11"; "adds x5, x5, x22"; "adcs x14, x14, x16";
   "adcs x8, x8, x17"; "adcs x9, x9, x20"; "umulh x16, x6, x11";
   "adcs x10, x10, x16"; "umulh x11, x7, x11"; "adc x11, x15, x11";
   "mul x15, x2, x12"; "umulh x1, x1, x12"; "adds x5, x5, x19";
   "adcs x14, x14, x15"; "mul x15, x3, x12"; "adcs x8, x8, x15";
   "mul x15, x4, x12"; "adcs x9, x9, x15"; "mul x15, x6, x12";
   "adcs x10, x10, x15"; "mul x15, x7, x12"; "adcs x11, x11, x15";
   "adc x15, xzr, xzr"; "umulh x2, x2, x12"; "stp x13, x5, [x30, #416]";
   "umulh x3, x3, x12"; "umulh x4, x4, x12"; "adds x1, x14, x1";
   "adcs x2, x8, x2"; "adcs x3, x9, x3"; "adcs x4, x10, x4";
   "umulh x5, x6, x12"; "adcs x5, x11, x5"; "umulh x6, x7, x12";
   "adc x6, x15, x6"; "stp x1, x2, [x30, #432]"; "stp x3, x4, [x30, #448]";
   "stp x5, x6, [x30, #464]"; "ldp x1, x2, [x30, #288]";
   "ldp x3, x4, [x30, #304]"; "ldr x5, [x30, #192]"; "mov x6, #4294967295";
   "mov x7, #1"; "ldp x8, x9, [x30, #320]"; "ldr x10, [x30, #200]";
   "ldr x11, [x30, #208]"; "ldr x12, [x30, #216]"; "ldr x13, [x30, #224]";
   "ldr x14, [x30, #232]"; "mul x15, x2, x5"; "umulh x16, x1, x5";
   "mul x17, x3, x5"; "umulh x19, x2, x5"; "umulh x20, x3, x5";
   "mul x21, x1, x10"; "mul x22, x2, x10"; "adds x15, x15, x16";
   "adcs x16, x17, x19"; "mul x17, x4, x5"; "adcs x17, x17, x20";
   "mul x19, x8, x5"; "umulh x20, x4, x5"; "adcs x19, x19, x20";
   "mul x20, x9, x5"; "umulh x23, x8, x5"; "adcs x20, x20, x23";
   "umulh x23, x9, x5"; "adc x23, x23, xzr"; "mul x24, x3, x10";
   "adds x15, x15, x21"; "adcs x16, x16, x22"; "adcs x17, x17, x24";
   "mul x21, x4, x10"; "adcs x19, x19, x21"; "mul x21, x8, x10";
   "adcs x20, x20, x21"; "mul x21, x9, x10"; "adcs x21, x23, x21";
   "adc x22, xzr, xzr"; "mul x23, x1, x11"; "mul x24, x2, x11";
   "umulh x25, x1, x10"; "adds x16, x16, x25"; "umulh x25, x2, x10";
   "adcs x17, x17, x25"; "umulh x25, x3, x10"; "adcs x19, x19, x25";
   "umulh x25, x4, x10"; "adcs x20, x20, x25"; "umulh x25, x8, x10";
   "adcs x21, x21, x25"; "umulh x10, x9, x10"; "adc x10, x22, x10";
   "adds x16, x16, x23"; "adcs x17, x17, x24"; "mul x22, x3, x11";
   "adcs x19, x19, x22"; "mul x22, x4, x11"; "adcs x20, x20, x22";
   "mul x22, x8, x11"; "adcs x21, x21, x22"; "mul x22, x9, x11";
   "adcs x10, x10, x22"; "adc x22, xzr, xzr"; "mul x23, x1, x12";
   "mul x5, x1, x5"; "umulh x24, x1, x11"; "adds x17, x17, x24";
   "umulh x24, x2, x11"; "adcs x19, x19, x24"; "umulh x24, x3, x11";
   "adcs x20, x20, x24"; "umulh x24, x4, x11"; "adcs x21, x21, x24";
   "umulh x24, x8, x11"; "adcs x10, x10, x24"; "umulh x11, x9, x11";
   "adc x11, x22, x11"; "adds x17, x17, x23"; "mul x22, x2, x12";
   "adcs x19, x19, x22"; "mul x22, x3, x12"; "adcs x20, x20, x22";
   "mul x22, x4, x12"; "adcs x21, x21, x22"; "mul x22, x8, x12";
   "adcs x10, x10, x22"; "mul x22, x9, x12"; "adcs x11, x11, x22";
   "adc x22, xzr, xzr"; "umulh x23, x1, x12"; "adds x19, x19, x23";
   "umulh x23, x2, x12"; "adcs x20, x20, x23"; "umulh x23, x3, x12";
   "adcs x21, x21, x23"; "umulh x23, x4, x12"; "adcs x10, x10, x23";
   "umulh x23, x8, x12"; "adcs x11, x11, x23"; "umulh x12, x9, x12";
   "adc x12, x22, x12"; "mul x22, x1, x13"; "adds x19, x19, x22";
   "mul x22, x2, x13"; "adcs x20, x20, x22"; "mul x22, x3, x13";
   "adcs x21, x21, x22"; "mul x22, x4, x13"; "adcs x10, x10, x22";
   "mul x22, x8, x13"; "adcs x11, x11, x22"; "mul x22, x9, x13";
   "adcs x12, x12, x22"; "adc x22, xzr, xzr"; "umulh x23, x1, x13";
   "adds x20, x20, x23"; "umulh x23, x2, x13"; "adcs x21, x21, x23";
   "umulh x23, x3, x13"; "adcs x10, x10, x23"; "umulh x23, x4, x13";
   "adcs x11, x11, x23"; "umulh x23, x8, x13"; "adcs x12, x12, x23";
   "umulh x13, x9, x13"; "adc x13, x22, x13"; "mul x22, x1, x14";
   "umulh x1, x1, x14"; "adds x20, x20, x22"; "mul x22, x2, x14";
   "adcs x21, x21, x22"; "mul x22, x3, x14"; "adcs x10, x10, x22";
   "mul x22, x4, x14"; "adcs x11, x11, x22"; "mul x22, x8, x14";
   "adcs x12, x12, x22"; "mul x22, x9, x14"; "adcs x13, x13, x22";
   "adc x22, xzr, xzr"; "ldp x23, x24, [x30, #384]"; "adds x1, x21, x1";
   "umulh x2, x2, x14"; "adcs x2, x10, x2"; "umulh x3, x3, x14";
   "adcs x3, x11, x3"; "umulh x4, x4, x14"; "adcs x4, x12, x4";
   "umulh x8, x8, x14"; "adcs x8, x13, x8"; "umulh x9, x9, x14";
   "adc x9, x22, x9"; "adds x5, x23, x5"; "adcs x10, x24, x15";
   "ldp x11, x12, [x30, #400]"; "adcs x11, x11, x16"; "adcs x12, x12, x17";
   "ldp x13, x14, [x30, #416]"; "adcs x13, x13, x19"; "adcs x14, x14, x20";
   "ldp x15, x16, [x30, #432]"; "adcs x1, x15, x1"; "adcs x2, x16, x2";
   "ldp x15, x16, [x30, #448]"; "adcs x3, x15, x3"; "adcs x4, x16, x4";
   "ldp x15, x16, [x30, #464]"; "adcs x8, x15, x8"; "adcs x9, x16, x9";
   "adc x15, xzr, xzr"; "lsl x16, x1, #32"; "adds x5, x1, x5";
   "adcs x10, x2, x10"; "adcs x11, x3, x11"; "adcs x12, x4, x12";
   "adcs x13, x8, x13"; "adcs x14, x9, x14"; "adcs x17, x15, xzr";
   "extr x19, x2, x1, #32"; "adds x1, x19, x1"; "extr x20, x3, x2, #32";
   "adcs x2, x20, x2"; "extr x21, x4, x3, #32"; "adcs x3, x21, x3";
   "extr x22, x8, x4, #32"; "adcs x4, x22, x4"; "extr x23, x9, x8, #32";
   "adcs x8, x23, x8"; "extr x24, x15, x9, #32"; "adcs x9, x24, x9";
   "adcs x15, x15, xzr"; "adds x10, x10, x16"; "adcs x1, x11, x1";
   "adcs x2, x12, x2"; "adcs x3, x13, x3"; "adcs x4, x14, x4";
   "adcs x8, x17, x8"; "adcs x9, x9, xzr"; "adc x11, x15, xzr";
   "subs x5, x5, x16"; "sbcs x10, x10, x19"; "sbcs x1, x1, x20";
   "sbcs x2, x2, x21"; "sbcs x3, x3, x22"; "sbcs x4, x4, x23";
   "sbcs x8, x8, x24"; "sbcs x9, x9, xzr"; "sbc x11, x11, xzr";
   "lsl x12, x8, #32"; "extr x13, x9, x8, #32"; "adds x14, x9, x12";
   "adcs x15, x8, x13"; "extr x16, x11, x9, #32"; "adcs x9, x9, x16";
   "adc x17, x11, xzr"; "subs x8, x8, x12"; "sbcs x12, x14, x13";
   "sub x11, x16, x11"; "sbcs x11, x15, x11"; "sbcs x9, x9, xzr";
   "sbc x13, x17, xzr"; "subs x14, x8, x6"; "adcs x6, x12, x6";
   "adcs x7, x11, x7"; "adcs x15, x9, xzr"; "adc x16, x13, xzr";
   "adds x8, x5, x8"; "adcs x12, x10, x12"; "adcs x11, x1, x11";
   "adcs x9, x2, x9"; "adcs x13, x3, x13"; "adc x17, x4, xzr";
   "adds x5, x5, x14"; "adcs x6, x10, x6"; "adcs x1, x1, x7";
   "adcs x2, x2, x15"; "adcs x3, x3, x16"; "adcs x4, x4, xzr";
   "csel x5, x5, x8, cs"; "csel x6, x6, x12, cs"; "csel x1, x1, x11, cs";
   "csel x2, x2, x9, cs"; "csel x3, x3, x13, cs"; "csel x4, x4, x17, cs";
   "stp x5, x6, [x30, #0]"; "stp x1, x2, [x30, #16]";
   "stp x3, x4, [x30, #32]"])]
 (replicate 0 408)
 []
 []
 [("yR",("x30",0))];;

(* the kernel of each G kind; comb4_make_templates opcs proves the templates *)
(* of the given kinds (running their kernels) unless they exist already      *)
let comb4_kernels =
  ["sub", "sub_A0", comb4_region_kern_sub_A0;
   "add", "add_A2", comb4_region_kern_add_A2;
   "half", "half_A24", comb4_region_kern_half_A24;
     "nadd", "nadd_L59", comb4_region_kern_nadd_L59;
   "red12", "red12_A12", comb4_region_kern_red12_A12;
   "red13", "red13_A52", comb4_region_kern_red13_A52;
   "mul", "mul_A8", comb4_region_kern_mul_A8;
     "sqr", "sqr_A22", comb4_region_kern_sqr_A22;
   "gdot", "gdot_L50", comb4_region_kern_gdot_L50];;

let comb4_make_templates opcs =
  List.iter (fun (opc, name, r) ->
      if mem opc opcs && not
        (exists (fun ((o', _), _) -> o' = opc) !comb4_templates)
      then ignore(comb4_run_kernel name r))
    comb4_kernels;;

(* ------------------------------------------------------------------------- *)
(* The regions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* the instruction texts of a G node: those of the kernel of its kind (the   *)
(* G mode reads only the mnemonics and the destination registers, which      *)
(* are the same in every node of a kind; checked by the generator)           *)
let p384_comb4_body opc =
  let _, _, r = find (fun (k, _, _) -> k = opc) comb4_kernels in
  Array.to_list (r.comb4r_nodes.(0)).comb4n_insns;;

(* driver data of region A: 6061 steps from pc offset 0x1d54 *)
(* (generated from the annotated assembly of the function) *)

let comb4_region_A = comb4_mk_region "A" 0x1d54 6061
 [(0, "G", "sub", "0", ["eA"], ["v1"; "v0"], [("eA",("x28",48));
   ("v1",("x26",240)); ("v0",("x26",192))], (p384_comb4_runs [185,11; 197,2;
   200,2; 203,3; 207,2; 210,2; 213,3; 217,2]), (p384_comb4_body "sub"));
  (1, "G", "sub", "0", ["eB"], ["v3"; "v2"], [("eB",("x28",0));
   ("v3",("x26",336)); ("v2",("x26",288))], (p384_comb4_runs [693,2; 696,2;
   699,2; 702,3; 706,2; 709,2; 712,3; 716,2; 719,2; 722,3; 726,2; 729,2]),
   (p384_comb4_body "sub"));
  (2, "G", "add", "0", ["sA0"], ["v0"; "v1"], [("sA0",("x28",336));
   ("v0",("x26",192)); ("v1",("x26",240))], (p384_comb4_runs [1037,1; 1039,2;
   1042,3; 1046,2; 1049,2; 1052,3; 1056,2; 1059,2; 1062,21]), (p384_comb4_body
   "add"));
  (3, "G", "sub", "0", ["sA"], ["sA0"; "H2"], [("sA",("x28",432));
   ("sA0",("x28",336)); ("H2",("sp",240))], (p384_comb4_runs [1121,27]),
   (p384_comb4_body "sub"));
  (4, "G", "add", "0", ["sB0"], ["v2"; "v3"], [("sB0",("x28",384));
   ("v2",("x26",288)); ("v3",("x26",336))], (p384_comb4_runs [1083,38]),
   (p384_comb4_body "add"));
  (5, "G", "sub", "0", ["sB"], ["sB0"; "H2"], [("sB",("x28",336));
   ("sB0",("x28",384)); ("H2",("sp",240))], (p384_comb4_runs [1305,27]),
   (p384_comb4_body "sub"));
  (6, "G", "sub", "0", ["d0"], ["x1"; "x0"], [("d0",("sp",288));
   ("x1",("x26",48)); ("x0",("x26",0))], (p384_comb4_runs [297,2; 300,2; 303,2;
   306,3; 310,2; 313,2; 316,3; 320,2; 323,2; 326,3; 330,2; 333,2]),
   (p384_comb4_body "sub"));
  (7, "G", "sub", "0", ["d1"], ["x3"; "x2"], [("d1",("sp",432));
   ("x3",("x26",144)); ("x2",("x26",96))], (p384_comb4_runs [104,27]),
   (p384_comb4_body "sub"));
  (8, "G", "mul", "0", ["g"], ["d0"; "d1"], [("g",("x28",192));
   ("d0",("sp",288)); ("d1",("sp",432))], [1332; 1333; 1334; 1335; 1336; 1337;
   1338; 1340; 1341; 1343; 1344; 1346; 1348; 1349; 1351; 1353; 1354; 1356;
   1357; 1359; 1361; 1362; 1364; 1366; 1367; 1369; 1370; 1372; 1374; 1375;
   1377; 1378; 1380; 1382; 1383; 1385; 1387; 1388; 1390; 1391; 1393; 1395;
   1396; 1398; 1400; 1401; 1403; 1404; 1406; 1408; 1409; 1411; 1413; 1414;
   1416; 1417; 1419; 1421; 1422; 1424; 1426; 1427; 1429; 1430; 1432; 1434;
   1435; 1437; 1439; 1440; 1442; 1443; 1445; 1447; 1448; 1450; 1451; 1453;
   1455; 1456; 1458; 1460; 1461; 1463; 1464; 1466; 1468; 1469; 1471; 1473;
   1474; 1476; 1477; 1479; 1481; 1482; 1484; 1486; 1487; 1489; 1490; 1492;
   1494; 1495; 1497; 1499; 1500; 1502; 1503; 1505; 1507; 1508; 1510; 1512;
   1513; 1515; 1516; 1518; 1520; 1521; 1523; 1524; 1526; 1528; 1529; 1531;
   1533; 1534; 1536; 1537; 1539; 1541; 1542; 1544; 1546; 1547; 1549; 1550;
   1552; 1554; 1555; 1557; 1559; 1560; 1562; 1563; 1565; 1567; 1568; 1570;
   1572; 1573; 1575; 1576; 1578; 1580; 1581; 1583; 1585; 1586; 1588; 1589;
   1591; 1593; 1594; 1596; 1597; 1599; 1601; 1602; 1604; 1606; 1607; 1609;
   1610; 1612; 1614; 1615; 1617; 1619; 1620; 1622; 1623; 1625; 1627; 1628;
   1630; 1632; 1633; 1635; 1636; 1638; 1640; 1641; 1643; 1645; 1646; 1648;
   1649; 1651; 1653; 1654; 1656; 1658; 1659; 1661; 1662; 1664; 1666; 1667;
   1669; 1670; 1672; 1674; 1675; 1677; 1679; 1680; 1682; 1683],
   (p384_comb4_body "mul"));
  (9, "G", "sub", "0", ["d"], ["xV"; "xU"], [("d",("x30",48));
   ("xV",("sp",96)); ("xU",("sp",0))], (p384_comb4_runs [1685,1; 1687,3;
   1691,2; 1694,2; 1697,3; 1701,2; 1704,3; 1708,2; 1711,2; 1714,3; 1718,2;
   1721,2]), (p384_comb4_body "sub"));
  (10, "G", "mul", "0", ["Z"], ["W"; "d"], [("Z",("x28",144));
   ("W",("sp",192)); ("d",("x30",48))], [2135; 2137; 2138; 2140; 2141; 2143;
   2145; 2146; 2148; 2150; 2151; 2153; 2154; 2156; 2158; 2159; 2161; 2163;
   2164; 2166; 2167; 2169; 2171; 2172; 2174; 2176; 2177; 2179; 2180; 2182;
   2184; 2185; 2187; 2189; 2190; 2192; 2193; 2195; 2197; 2198; 2200; 2202;
   2203; 2205; 2206; 2208; 2210; 2211; 2213; 2214; 2216; 2218; 2219; 2221;
   2223; 2224; 2226; 2227; 2229; 2231; 2232; 2234; 2236; 2237; 2239; 2240;
   2242; 2244; 2245; 2247; 2249; 2250; 2252; 2253; 2255; 2257; 2258; 2260;
   2262; 2263; 2265; 2266; 2268; 2270; 2271; 2273; 2275; 2276; 2278; 2279;
   2281; 2283; 2284; 2286; 2287; 2289; 2291; 2292; 2294; 2296; 2297; 2299;
   2300; 2302; 2304; 2305; 2307; 2309; 2310; 2312; 2313; 2315; 2317; 2318;
   2320; 2322; 2323; 2325; 2326; 2328; 2330; 2331; 2333; 2335; 2336; 2338;
   2339; 2341; 2343; 2344; 2346; 2348; 2349; 2351; 2352; 2354; 2356; 2357;
   2359; 2360; 2362; 2364; 2365; 2367; 2369; 2370; 2372; 2373; 2375; 2377;
   2378; 2380; 2382; 2383; 2385; 2386; 2388; 2390; 2391; 2393; 2395; 2396;
   2398; 2399; 2401; 2403; 2404; 2406; 2408; 2409; 2411; 2412; 2414; 2416;
   2417; 2419; 2421; 2422; 2423; 2424; 2425; 2426; 2427; 2428; 2429; 2430;
   2431; 2432; 2433; 2434; 2435; 2436; 2437; 2438; 2439; 2440; 2441; 2442;
   2443; 2444; 2445; 2446; 2447; 2448; 2449; 2450; 2451; 2452; 2453; 2454;
   2455; 2456; 2457; 2458; 2459; 2460; 2461; 2462; 2463; 2464],
   (p384_comb4_body "mul"));
  (11, "N", "nmul2", "0", ["PB_lA"], ["d1"; "Z"; "d0"; "Z"],
   [("PB_lA",("sp",1648)); ("d1",("sp",432)); ("Z",("x28",144));
   ("d0",("sp",288))], [2505; 2508; 2511; 2513; 2516; 2518; 2521; 2524; 2526;
   2529; 2532; 2534; 2537; 2540; 2542; 2545; 2548; 2550; 2553; 2555; 2558;
   2561; 2563; 2566; 2569; 2571; 2574; 2577; 2579; 2582; 2585; 2587; 2590;
   2592; 2595; 2598; 2600; 2603; 2606; 2608; 2611; 2614; 2616; 2619; 2622;
   2624; 2627; 2629; 2632; 2635; 2637; 2640; 2643; 2645; 2648; 2651; 2653;
   2656; 2659; 2661; 2664; 2666; 2669; 2672; 2674; 2677; 2680; 2682; 2685;
   2688; 2690; 2693; 2696; 2698; 2701; 2703; 2706; 2709; 2712; 2715; 2717;
   2720; 2723; 2726; 2729; 2732; 2734; 2737; 2740; 2743; 2746; 2749; 2752;
   2754; 2757; 2760; 2763; 2766; 2769; 2772; 2774; 2777; 2780; 2783; 2786;
   2789; 2792; 2794; 2797; 2800; 2803; 2806; 2809; 2811; 2814; 2817; 2820;
   2823; 2826; 2829; 2831; 2834; 2837; 2840; 2843; 2846; 2849; 2851; 2854;
   2857; 2860; 2863; 2865; 2868; 2871; 2874; 2877; 2880; 2882; 2885; 2888;
   2890; 2893; 2896; 2898; 2901; 2903; 2906; 2909; 2911; 2914; 2916; 2919;
   2922; 2924; 2927; 2929; 2932; 2935; 2937; 2940; 2943; 2945; 2948; 2950;
   2953; 2956; 2958; 2961; 2963; 2966; 2969; 2971; 2974; 2976; 2979; 2982;
   2984; 2987; 2989; 2992; 2995; 2997; 3000; 3002; 3005; 3008; 3010; 3013;
   3015; 3018; 3021; 3023; 3026; 3028; 3031; 3034; 3036; 3039; 3041; 3044;
   3047; 3049; 3052; 3054; 3057; 3060; 3062; 3065; 3067; 3070; 3073; 3075;
   3078; 3080; 3083; 3086; 3088; 3091; 3093; 3096; 3099; 3101; 3104; 3106;
   3109; 3112; 3114; 3117; 3119; 3122; 3125; 3127; 3130; 3132; 3135; 3138;
   3140; 3143; 3145; 3148; 3151; 3153; 3156; 3158; 3161; 3164; 3166; 3169;
   3171; 3174; 3177; 3179; 3182; 3184; 3187; 3190; 3192; 3195; 3197; 3200;
   3203; 3205; 3208; 3210; 3213; 3216; 3218; 3221; 3223; 3226; 3229; 3231;
   3234; 3236; 3239; 3242; 3244; 3247; 3250; 3253; 3256; 3258; 3261; 3264;
   3267; 3270; 3273; 3275; 3278; 3281; 3284; 3287; 3290; 3293; 3295; 3298;
   3301; 3304; 3307; 3310; 3313; 3315; 3318; 3321; 3324; 3327; 3330; 3333;
   3335; 3338; 3341; 3344; 3347; 3350; 3352; 3355; 3358; 3361; 3364; 3367;
   3370; 3372; 3375; 3378; 3381; 3384; 3387; 3389; 3392; 3395; 3397; 3400;
   3403; 3405; 3408; 3410; 3413; 3416; 3418; 3421; 3424; 3426; 3429; 3432;
   3434; 3437; 3440; 3442; 3445; 3447; 3450; 3453; 3455; 3458; 3461; 3463;
   3466; 3469; 3471], []);
  (12, "G", "red12", "0", ["lA"], ["PB_lA"], [("lA",("x28",288));
   ("PB_lA",("sp",1648))], [4136; 4138; 4139; 4141; 4142; 4144; 4145; 4147;
   4148; 4150; 4151; 4153; 4154; 4156; 4157; 4159; 4160; 4162; 4164; 4165;
   4167; 4168; 4170; 4171; 4173; 4174; 4176; 4177; 4179; 4180; 4182; 4183;
   4185; 4186; 4188; 4190; 4191; 4193; 4194; 4196; 4197; 4199; 4200; 4202;
   4203; 4205; 4206; 4208; 4209; 4211; 4212; 4214; 4215; 4217; 4219; 4220;
   4222; 4223; 4225; 4226; 4228; 4229; 4231; 4232; 4234; 4235; 4237; 4238;
   4240; 4241; 4243; 4245; 4246; 4248; 4249; 4251; 4252; 4254; 4255; 4257;
   4258; 4260; 4261; 4263; 4264; 4266; 4267; 4269; 4270; 4272; 4274],
   (p384_comb4_body "red12"));
  (13, "G", "red12", "1", ["lB"], ["PB_lA"], [("lB",("sp",432));
   ("PB_lA",("sp",1648))], (p384_comb4_runs [3650,21; 3672,2; 3675,2; 3678,2;
   3681,2; 3684,2; 3687,2; 3690,1; 3692,2; 3695,2; 3698,2; 3701,2; 3704,2;
   3707,2; 3710,2; 3713,2; 3716,2; 3719,1; 3721,2; 3724,2; 3727,2; 3730,2;
   3733,2; 3736,2; 3739,2; 3742,2; 3745,1; 3747,2; 3750,2; 3753,2; 3756,2;
   3759,2; 3762,2; 3765,2; 3768,2; 3771,2; 3774,1; 3776,2]), (p384_comb4_body
   "red12"));
  (14, "G", "mul", "0", ["mA"], ["lA"; "eA"], [("mA",("x30",96));
   ("lA",("x28",288)); ("eA",("x28",48))], [4632; 4633; 4635; 4636; 4638; 4640;
   4641; 4643; 4644; 4646; 4648; 4649; 4651; 4653; 4654; 4656; 4657; 4659;
   4661; 4662; 4664; 4666; 4667; 4669; 4670; 4672; 4674; 4675; 4677; 4679;
   4680; 4682; 4683; 4685; 4687; 4688; 4690; 4692; 4693; 4695; 4696; 4698;
   4700; 4701; 4703; 4705; 4706; 4708; 4709; 4711; 4713; 4714; 4716; 4718;
   4719; 4721; 4722; 4724; 4726; 4727; 4729; 4731; 4732; 4734; 4735; 4737;
   4739; 4740; 4742; 4744; 4745; 4747; 4748; 4750; 4752; 4753; 4755; 4756;
   4758; 4760; 4761; 4763; 4765; 4766; 4768; 4769; 4771; 4773; 4774; 4776;
   4778; 4779; 4781; 4782; 4784; 4786; 4787; 4789; 4791; 4792; 4794; 4795;
   4797; 4799; 4800; 4802; 4804; 4805; 4807; 4808; 4810; 4812; 4813; 4815;
   4817; 4818; 4820; 4821; 4823; 4825; 4826; 4828; 4830; 4831; 4833; 4834;
   4836; 4838; 4839; 4841; 4843; 4844; 4846; 4847; 4849; 4851; 4852; 4854;
   4856; 4857; 4859; 4860; 4862; 4864; 4865; 4867; 4869; 4870; 4872; 4873;
   4875; 4877; 4878; 4880; 4881; 4883; 4885; 4886; 4888; 4890; 4891; 4893;
   4894; 4896; 4898; 4899; 4901; 4903; 4904; 4906; 4907; 4909; 4911; 4912;
   4914; 4916; 4917; 4919; 4920; 4922; 4924; 4925; 4927; 4929; 4930; 4932;
   4933; 4935; 4937; 4938; 4940; 4942; 4943; 4945; 4946; 4948; 4950; 4951;
   4953; 4955; 4956; 4958; 4959; 4961; 4963; 4964; 4966; 4968; 4969; 4971;
   4972; 4974; 4976; 4977; 4979; 4981; 4982; 4984; 4985; 4987],
   (p384_comb4_body "mul"));
  (15, "N", "nmul2", "0", ["PB_mB"], ["lB"; "eB"; "Q"; "f0"],
   [("PB_mB",("sp",1648)); ("lB",("sp",432)); ("eB",("x28",0));
   ("Q",("x30",144)); ("f0",("x28",240))], [4634; 4637; 4639; 4642; 4645; 4647;
   4650; 4652; 4655; 4658; 4660; 4663; 4665; 4668; 4671; 4673; 4676; 4678;
   4681; 4684; 4686; 4689; 4691; 4694; 4697; 4699; 4702; 4704; 4707; 4710;
   4712; 4715; 4717; 4720; 4723; 4725; 4728; 4730; 4733; 4736; 4738; 4741;
   4743; 4746; 4749; 4751; 4754; 4757; 4759; 4762; 4764; 4767; 4770; 4772;
   4775; 4777; 4780; 4783; 4785; 4788; 4790; 4793; 4796; 4798; 4801; 4803;
   4806; 4809; 4811; 4814; 4816; 4819; 4822; 4824; 4827; 4829; 4832; 4835;
   4837; 4840; 4842; 4845; 4848; 4850; 4853; 4855; 4858; 4861; 4863; 4866;
   4868; 4871; 4874; 4876; 4879; 4882; 4884; 4887; 4889; 4892; 4895; 4897;
   4900; 4902; 4905; 4908; 4910; 4913; 4915; 4918; 4921; 4923; 4926; 4928;
   4931; 4934; 4936; 4939; 4941; 4944; 4947; 4949; 4952; 4954; 4957; 4960;
   4962; 4965; 4967; 4970; 4973; 4975; 4978; 4980; 4983; 4986; 4988; 4991;
   4994; 4997; 5000; 5003; 5006; 5009; 5011; 5014; 5017; 5020; 5023; 5026;
   5029; 5032; 5035; 5038; 5040; 5043; 5046; 5049; 5052; 5055; 5058; 5061;
   5064; 5067; 5069; 5072; 5075; 5078; 5081; 5084; 5087; 5090; 5093; 5096;
   5098; 5101; 5104; 5107; 5110; 5113; 5116; 5119; 5122; 5125; 5127; 5130;
   5133; 5135; 5138; 5141; 5143; 5146; 5149; 5151; 5154; 5157; 5159; 5162;
   5164; 5167; 5170; 5172; 5175; 5178; 5180; 5183; 5186; 5188; 5191; 5194;
   5196; 5199; 5202; 5204; 5207; 5209; 5212; 5215; 5217; 5220; 5223; 5225;
   5228; 5231; 5233; 5236; 5239; 5241; 5244; 5247; 5249; 5252; 5254; 5257;
   5260; 5262; 5265; 5268; 5270; 5273; 5276; 5278; 5281; 5284; 5286; 5289;
   5292; 5294; 5297; 5299; 5302; 5305; 5307; 5310; 5313; 5315; 5318; 5321;
   5323; 5326; 5329; 5331; 5334; 5337; 5339; 5342; 5344; 5347; 5350; 5352;
   5355; 5358; 5360; 5363; 5366; 5368; 5371; 5374; 5376; 5379; 5382; 5384;
   5387; 5389; 5392; 5395; 5397; 5400; 5403; 5405; 5408; 5410; 5413; 5416;
   5418; 5421; 5423; 5426; 5429; 5431; 5434; 5436; 5439; 5442; 5444; 5447;
   5449; 5452; 5455; 5457; 5460; 5462; 5465; 5468; 5470; 5473; 5476; 5478;
   5481; 5483; 5486; 5489; 5491; 5494; 5496; 5499; 5502; 5504; 5507; 5509;
   5512; 5515; 5517; 5520; 5522; 5525; 5528; 5530; 5533; 5535; 5538; 5541;
   5543; 5546; 5548; 5551; 5554; 5556; 5559; 5561; 5564; 5567; 5569; 5572;
   5574; 5577; 5580; 5582; 5585; 5587; 5590; 5593; 5595; 5598; 5601; 5603;
   5606; 5608; 5611; 5614; 5616; 5619; 5621; 5624; 5627; 5629; 5632; 5634;
   5637], []);
  (16, "G", "red12", "0", ["mB"], ["PB_mB"], [("mB",("x30",240));
   ("PB_mB",("sp",1648))], (p384_comb4_runs [5853,91]), (p384_comb4_body
   "red12"));
  (17, "G", "red12", "1", ["f1"], ["PB_mB"], [("f1",("x30",288));
   ("PB_mB",("sp",1648))], (p384_comb4_runs [5735,91]), (p384_comb4_body
   "red12"));
  (18, "G", "mul", "0", ["Q"], ["d"; "g"], [("Q",("x30",144));
   ("d",("x30",48)); ("g",("x28",192))], [1778; 1780; 1781; 1783; 1785; 1786;
   1788; 1789; 1791; 1793; 1794; 1796; 1798; 1799; 1801; 1802; 1804; 1806;
   1807; 1809; 1811; 1812; 1814; 1815; 1817; 1819; 1820; 1822; 1824; 1825;
   1827; 1828; 1830; 1832; 1833; 1835; 1837; 1838; 1840; 1841; 1843; 1845;
   1846; 1848; 1849; 1851; 1853; 1854; 1856; 1858; 1859; 1861; 1862; 1864;
   1866; 1867; 1869; 1871; 1872; 1874; 1875; 1877; 1879; 1880; 1882; 1884;
   1885; 1887; 1888; 1890; 1892; 1893; 1895; 1897; 1898; 1900; 1901; 1903;
   1905; 1906; 1908; 1910; 1911; 1913; 1914; 1916; 1918; 1919; 1921; 1922;
   1924; 1926; 1927; 1929; 1931; 1932; 1934; 1935; 1937; 1939; 1940; 1942;
   1944; 1945; 1947; 1948; 1950; 1952; 1953; 1955; 1957; 1958; 1960; 1961;
   1963; 1965; 1966; 1968; 1970; 1971; 1973; 1974; 1976; 1978; 1979; 1981;
   1983; 1984; 1986; 1987; 1989; 1991; 1992; 1994; 1995; 1997; 1999; 2000;
   2002; 2004; 2005; 2007; 2008; 2010; 2012; 2013; 2015; 2017; 2018; 2020;
   2021; 2023; 2025; 2026; 2028; 2030; 2031; 2033; 2034; 2036; 2038; 2039;
   2041; 2043; 2044; 2046; 2047; 2049; 2051; 2052; 2054; 2056; 2057; 2059;
   2060; 2062; 2064; 2065; 2067; 2068; 2070; 2072; 2073; 2075; 2077; 2078;
   2080; 2081; 2083; 2085; 2086; 2088; 2090; 2091; 2093; 2094; 2096; 2098;
   2099; 2101; 2103; 2104; 2106; 2107; 2109; 2111; 2112; 2114; 2116; 2117;
   2119; 2120; 2122; 2124; 2125; 2127; 2129; 2130; 2132; 2133],
   (p384_comb4_body "mul"));
  (19, "G", "sub", "0", ["ee"], ["yV"; "yU"], [("ee",("sp",288));
   ("yV",("sp",144)); ("yU",("sp",48))], (p384_comb4_runs [3585,27]),
   (p384_comb4_body "sub"));
  (20, "G", "mul", "0", ["mR"], ["ee"; "g"], [("mR",("x30",48));
   ("ee",("sp",288)); ("g",("x28",192))], [4275; 4277; 4278; 4280; 4282; 4283;
   4285; 4286; 4288; 4290; 4291; 4293; 4295; 4296; 4298; 4299; 4301; 4303;
   4304; 4306; 4308; 4309; 4311; 4312; 4314; 4316; 4317; 4319; 4321; 4322;
   4324; 4325; 4327; 4329; 4330; 4332; 4334; 4335; 4337; 4338; 4340; 4342;
   4343; 4345; 4347; 4348; 4350; 4351; 4353; 4355; 4356; 4358; 4360; 4361;
   4363; 4364; 4366; 4368; 4369; 4371; 4373; 4374; 4376; 4377; 4379; 4381;
   4382; 4384; 4386; 4387; 4389; 4390; 4392; 4394; 4395; 4397; 4399; 4400;
   4402; 4403; 4405; 4407; 4408; 4410; 4412; 4413; 4415; 4416; 4418; 4420;
   4421; 4423; 4425; 4426; 4428; 4429; 4431; 4433; 4434; 4436; 4438; 4439;
   4441; 4442; 4444; 4446; 4447; 4449; 4451; 4452; 4454; 4455; 4457; 4459;
   4460; 4462; 4464; 4465; 4467; 4468; 4470; 4472; 4473; 4475; 4477; 4478;
   4480; 4481; 4483; 4485; 4486; 4488; 4490; 4491; 4493; 4494; 4496; 4498;
   4499; 4501; 4503; 4504; 4506; 4507; 4509; 4511; 4512; 4514; 4516; 4517;
   4519; 4520; 4522; 4524; 4525; 4527; 4529; 4530; 4532; 4533; 4535; 4537;
   4538; 4540; 4542; 4543; 4545; 4546; 4548; 4550; 4551; 4553; 4555; 4556;
   4558; 4559; 4561; 4563; 4564; 4566; 4568; 4569; 4571; 4572; 4574; 4576;
   4577; 4579; 4581; 4582; 4584; 4585; 4587; 4589; 4590; 4592; 4594; 4595;
   4597; 4598; 4600; 4602; 4603; 4605; 4607; 4608; 4610; 4611; 4613; 4615;
   4616; 4618; 4620; 4621; 4623; 4624; 4626; 4628; 4629; 4631],
   (p384_comb4_body "mul"));
  (21, "G", "mul", "0", ["W"], ["W"; "Q"], [("W",("sp",192));
   ("Q",("x30",144))], [2887; 2889; 2891; 2892; 2894; 2895; 2897; 2899; 2900;
   2902; 2904; 2905; 2907; 2908; 2910; 2912; 2913; 2915; 2917; 2918; 2920;
   2921; 2923; 2925; 2926; 2928; 2930; 2931; 2933; 2934; 2936; 2938; 2939;
   2941; 2942; 2944; 2946; 2947; 2949; 2951; 2952; 2954; 2955; 2957; 2959;
   2960; 2962; 2964; 2965; 2967; 2968; 2970; 2972; 2973; 2975; 2977; 2978;
   2980; 2981; 2983; 2985; 2986; 2988; 2990; 2991; 2993; 2994; 2996; 2998;
   2999; 3001; 3003; 3004; 3006; 3007; 3009; 3011; 3012; 3014; 3016; 3017;
   3019; 3020; 3022; 3024; 3025; 3027; 3029; 3030; 3032; 3033; 3035; 3037;
   3038; 3040; 3042; 3043; 3045; 3046; 3048; 3050; 3051; 3053; 3055; 3056;
   3058; 3059; 3061; 3063; 3064; 3066; 3068; 3069; 3071; 3072; 3074; 3076;
   3077; 3079; 3081; 3082; 3084; 3085; 3087; 3089; 3090; 3092; 3094; 3095;
   3097; 3098; 3100; 3102; 3103; 3105; 3107; 3108; 3110; 3111; 3113; 3115;
   3116; 3118; 3120; 3121; 3123; 3124; 3126; 3128; 3129; 3131; 3133; 3134;
   3136; 3137; 3139; 3141; 3142; 3144; 3146; 3147; 3149; 3150; 3152; 3154;
   3155; 3157; 3159; 3160; 3162; 3163; 3165; 3167; 3168; 3170; 3172; 3173;
   3175; 3176; 3178; 3180; 3181; 3183; 3185; 3186; 3188; 3189; 3191; 3193;
   3194; 3196; 3198; 3199; 3201; 3202; 3204; 3206; 3207; 3209; 3211; 3212;
   3214; 3215; 3217; 3219; 3220; 3222; 3224; 3225; 3227; 3228; 3230; 3232;
   3233; 3235; 3237; 3238; 3240; 3241; 3243], (p384_comb4_body "mul"));
  (22, "G", "sqr", "0", ["Q2"], ["Q"], [("Q2",("x30",0)); ("Q",("x30",144))],
   (p384_comb4_runs [2465,40; 2506,2; 2509,2; 2512,1; 2514,2; 2517,1; 2519,2;
   2522,2; 2525,1; 2527,2; 2530,2; 2533,1; 2535,2; 2538,2; 2541,1; 2543,2;
   2546,2; 2549,1; 2551,2; 2554,1; 2556,2; 2559,2; 2562,1; 2564,2; 2567,2;
   2570,1; 2572,2; 2575,2; 2578,1; 2580,2; 2583,2; 2586,1; 2588,2; 2591,1;
   2593,2; 2596,2; 2599,1; 2601,2; 2604,2; 2607,1; 2609,2; 2612,2; 2615,1;
   2617,2; 2620,2; 2623,1; 2625,2; 2628,1; 2630,2; 2633,2; 2636,1; 2638,2;
   2641,2; 2644,1; 2646,2; 2649,2; 2652,1; 2654,2; 2657,2; 2660,1; 2662,2;
   2665,1; 2667,2; 2670,2; 2673,1; 2675,2; 2678,2; 2681,1; 2683,2; 2686,2;
   2689,1; 2691,2; 2694,2; 2697,1; 2699,2; 2702,1; 2704,2; 2707,1]),
   (p384_comb4_body "sqr"));
  (23, "G", "sqr", "0", ["W2"], ["W"], [("W2",("x28",96)); ("W",("sp",192))],
   (p384_comb4_runs [3386,1; 3388,1; 3390,2; 3393,2; 3396,1; 3398,2; 3401,2;
   3404,1; 3406,2; 3409,1; 3411,2; 3414,2; 3417,1; 3419,2; 3422,2; 3425,1;
   3427,2; 3430,2; 3433,1; 3435,2; 3438,2; 3441,1; 3443,2; 3446,1; 3448,2;
   3451,2; 3454,1; 3456,2; 3459,2; 3462,1; 3464,2; 3467,2; 3470,1; 3472,113]),
   (p384_comb4_body "sqr"));
  (24, "G", "half", "0", ["f0"], ["Q2"], [("f0",("x28",240));
   ("Q2",("x30",0))], [2850; 2852; 2853; 2855; 2856; 2858; 2859; 2861; 2862;
   2864; 2866; 2867; 2869; 2870; 2872; 2873; 2875; 2876; 2878; 2879; 2881;
   2883; 2884; 2886], (p384_comb4_body "half"));
  (25, "G", "add", "0", ["sU"], ["xU"; "xV"], [("sU",("x28",288));
   ("xU",("sp",0)); ("xV",("sp",96))], (p384_comb4_runs [1724,3; 1728,2;
   1731,2; 1734,2; 1737,3; 1741,2; 1744,2; 1747,3; 1751,2; 1754,2; 1757,3;
   1761,2; 1764,2; 1767,2; 1770,3; 1774,2; 1777,1]), (p384_comb4_body "add"));
  (26, "G", "mul", "0", ["tR1"], ["sU"; "f0"], [("tR1",("x28",384));
   ("sU",("x28",288)); ("f0",("x28",240))], [3779; 3780; 3782; 3783; 3785;
   3787; 3788; 3790; 3792; 3793; 3795; 3796; 3798; 3800; 3801; 3803; 3805;
   3806; 3808; 3809; 3811; 3813; 3814; 3816; 3818; 3819; 3821; 3822; 3824;
   3826; 3827; 3829; 3831; 3832; 3834; 3835; 3837; 3839; 3840; 3842; 3844;
   3845; 3847; 3848; 3850; 3852; 3853; 3855; 3857; 3858; 3860; 3861; 3863;
   3865; 3866; 3868; 3870; 3871; 3873; 3874; 3876; 3878; 3879; 3881; 3883;
   3884; 3886; 3887; 3889; 3891; 3892; 3894; 3896; 3897; 3899; 3900; 3902;
   3904; 3905; 3907; 3909; 3910; 3912; 3913; 3915; 3917; 3918; 3920; 3922;
   3923; 3925; 3926; 3928; 3930; 3931; 3933; 3935; 3936; 3938; 3939; 3941;
   3943; 3944; 3946; 3948; 3949; 3951; 3952; 3954; 3956; 3957; 3959; 3961;
   3962; 3964; 3965; 3967; 3969; 3970; 3972; 3974; 3975; 3977; 3978; 3980;
   3982; 3983; 3985; 3987; 3988; 3990; 3991; 3993; 3995; 3996; 3998; 4000;
   4001; 4003; 4004; 4006; 4008; 4009; 4011; 4013; 4014; 4016; 4017; 4019;
   4021; 4022; 4024; 4026; 4027; 4029; 4030; 4032; 4034; 4035; 4037; 4039;
   4040; 4042; 4043; 4045; 4047; 4048; 4050; 4052; 4053; 4055; 4056; 4058;
   4060; 4061; 4063; 4065; 4066; 4068; 4069; 4071; 4073; 4074; 4076; 4078;
   4079; 4081; 4082; 4084; 4086; 4087; 4089; 4091; 4092; 4094; 4095; 4097;
   4099; 4100; 4102; 4104; 4105; 4107; 4108; 4110; 4112; 4113; 4115; 4117;
   4118; 4120; 4121; 4123; 4125; 4126; 4128; 4130; 4131; 4133; 4134],
   (p384_comb4_body "mul"));
  (27, "G", "mul", "0", ["W3"], ["W"; "W2"], [("W3",("x28",144));
   ("W",("sp",192)); ("W2",("x28",96))], (p384_comb4_runs [5394,1; 5396,1;
   5398,2; 5401,2; 5404,1; 5406,2; 5409,1; 5411,2; 5414,2; 5417,1; 5419,2;
   5422,1; 5424,2; 5427,2; 5430,1; 5432,2; 5435,1; 5437,2; 5440,2; 5443,1;
   5445,2; 5448,1; 5450,2; 5453,2; 5456,1; 5458,2; 5461,1; 5463,2; 5466,2;
   5469,1; 5471,2; 5474,2; 5477,1; 5479,2; 5482,1; 5484,2; 5487,2; 5490,1;
   5492,2; 5495,1; 5497,2; 5500,2; 5503,1; 5505,2; 5508,1; 5510,2; 5513,2;
   5516,1; 5518,2; 5521,1; 5523,2; 5526,2; 5529,1; 5531,2; 5534,1; 5536,2;
   5539,2; 5542,1; 5544,2; 5547,1; 5549,2; 5552,2; 5555,1; 5557,2; 5560,1;
   5562,2; 5565,2; 5568,1; 5570,2; 5573,1; 5575,2; 5578,2; 5581,1; 5583,2;
   5586,1; 5588,2; 5591,2; 5594,1; 5596,2; 5599,2; 5602,1; 5604,2; 5607,1;
   5609,2; 5612,2; 5615,1; 5617,2; 5620,1; 5622,2; 5625,2; 5628,1; 5630,2;
   5633,1; 5635,2; 5638,70]), (p384_comb4_body "mul"));
  (28, "G", "add", "0", ["x01"], ["x0"; "x1"], [("x01",("sp",336));
   ("x0",("x26",0)); ("x1",("x26",48))], (p384_comb4_runs [1240,38]),
   (p384_comb4_body "add"));
  (29, "N", "nmul2", "0", ["PB_tA"], ["x01"; "W2"; "x23"; "W2"],
   [("PB_tA",("sp",1440)); ("x01",("sp",336)); ("W2",("x28",96));
   ("x23",("sp",384))], [3671; 3674; 3677; 3680; 3683; 3686; 3689; 3691; 3694;
   3697; 3700; 3703; 3706; 3709; 3712; 3715; 3718; 3720; 3723; 3726; 3729;
   3732; 3735; 3738; 3741; 3744; 3746; 3749; 3752; 3755; 3758; 3761; 3764;
   3767; 3770; 3773; 3775; 3778; 3781; 3784; 3786; 3789; 3791; 3794; 3797;
   3799; 3802; 3804; 3807; 3810; 3812; 3815; 3817; 3820; 3823; 3825; 3828;
   3830; 3833; 3836; 3838; 3841; 3843; 3846; 3849; 3851; 3854; 3856; 3859;
   3862; 3864; 3867; 3869; 3872; 3875; 3877; 3880; 3882; 3885; 3888; 3890;
   3893; 3895; 3898; 3901; 3903; 3906; 3908; 3911; 3914; 3916; 3919; 3921;
   3924; 3927; 3929; 3932; 3934; 3937; 3940; 3942; 3945; 3947; 3950; 3953;
   3955; 3958; 3960; 3963; 3966; 3968; 3971; 3973; 3976; 3979; 3981; 3984;
   3986; 3989; 3992; 3994; 3997; 3999; 4002; 4005; 4007; 4010; 4012; 4015;
   4018; 4020; 4023; 4025; 4028; 4031; 4033; 4036; 4038; 4041; 4044; 4046;
   4049; 4051; 4054; 4057; 4059; 4062; 4064; 4067; 4070; 4072; 4075; 4077;
   4080; 4083; 4085; 4088; 4090; 4093; 4096; 4098; 4101; 4103; 4106; 4109;
   4111; 4114; 4116; 4119; 4122; 4124; 4127; 4129; 4132; 4135; 4137; 4140;
   4143; 4146; 4149; 4152; 4155; 4158; 4161; 4163; 4166; 4169; 4172; 4175;
   4178; 4181; 4184; 4187; 4189; 4192; 4195; 4198; 4201; 4204; 4207; 4210;
   4213; 4216; 4218; 4221; 4224; 4227; 4230; 4233; 4236; 4239; 4242; 4244;
   4247; 4250; 4253; 4256; 4259; 4262; 4265; 4268; 4271; 4273; 4276; 4279;
   4281; 4284; 4287; 4289; 4292; 4294; 4297; 4300; 4302; 4305; 4307; 4310;
   4313; 4315; 4318; 4320; 4323; 4326; 4328; 4331; 4333; 4336; 4339; 4341;
   4344; 4346; 4349; 4352; 4354; 4357; 4359; 4362; 4365; 4367; 4370; 4372;
   4375; 4378; 4380; 4383; 4385; 4388; 4391; 4393; 4396; 4398; 4401; 4404;
   4406; 4409; 4411; 4414; 4417; 4419; 4422; 4424; 4427; 4430; 4432; 4435;
   4437; 4440; 4443; 4445; 4448; 4450; 4453; 4456; 4458; 4461; 4463; 4466;
   4469; 4471; 4474; 4476; 4479; 4482; 4484; 4487; 4489; 4492; 4495; 4497;
   4500; 4502; 4505; 4508; 4510; 4513; 4515; 4518; 4521; 4523; 4526; 4528;
   4531; 4534; 4536; 4539; 4541; 4544; 4547; 4549; 4552; 4554; 4557; 4560;
   4562; 4565; 4567; 4570; 4573; 4575; 4578; 4580; 4583; 4586; 4588; 4591;
   4593; 4596; 4599; 4601; 4604; 4606; 4609; 4612; 4614; 4617; 4619; 4622;
   4625; 4627; 4630], []);
  (30, "G", "red12", "0", ["tA"], ["PB_tA"], [("tA",("sp",288));
   ("PB_tA",("sp",1440))], [4989; 4990; 4992; 4993; 4995; 4996; 4998; 4999;
   5001; 5002; 5004; 5005; 5007; 5008; 5010; 5012; 5013; 5015; 5016; 5018;
   5019; 5021; 5022; 5024; 5025; 5027; 5028; 5030; 5031; 5033; 5034; 5036;
   5037; 5039; 5041; 5042; 5044; 5045; 5047; 5048; 5050; 5051; 5053; 5054;
   5056; 5057; 5059; 5060; 5062; 5063; 5065; 5066; 5068; 5070; 5071; 5073;
   5074; 5076; 5077; 5079; 5080; 5082; 5083; 5085; 5086; 5088; 5089; 5091;
   5092; 5094; 5095; 5097; 5099; 5100; 5102; 5103; 5105; 5106; 5108; 5109;
   5111; 5112; 5114; 5115; 5117; 5118; 5120; 5121; 5123; 5124; 5126],
   (p384_comb4_body "red12"));
  (31, "G", "red12", "1", ["tB"], ["PB_tA"], [("tB",("x28",96));
   ("PB_tA",("sp",1440))], (p384_comb4_runs [5944,91]), (p384_comb4_body
   "red12"));
  (32, "G", "add", "0", ["x23"], ["x2"; "x3"], [("x23",("sp",384));
   ("x2",("x26",96)); ("x3",("x26",144))], (p384_comb4_runs [1175,38]),
   (p384_comb4_body "add"));
  (33, "G", "sqr", "0", ["mA2"], ["mA"], [("mA2",("sp",336));
   ("mA",("x30",96))], [5128; 5129; 5131; 5132; 5134; 5136; 5137; 5139; 5140;
   5142; 5144; 5145; 5147; 5148; 5150; 5152; 5153; 5155; 5156; 5158; 5160;
   5161; 5163; 5165; 5166; 5168; 5169; 5171; 5173; 5174; 5176; 5177; 5179;
   5181; 5182; 5184; 5185; 5187; 5189; 5190; 5192; 5193; 5195; 5197; 5198;
   5200; 5201; 5203; 5205; 5206; 5208; 5210; 5211; 5213; 5214; 5216; 5218;
   5219; 5221; 5222; 5224; 5226; 5227; 5229; 5230; 5232; 5234; 5235; 5237;
   5238; 5240; 5242; 5243; 5245; 5246; 5248; 5250; 5251; 5253; 5255; 5256;
   5258; 5259; 5261; 5263; 5264; 5266; 5267; 5269; 5271; 5272; 5274; 5275;
   5277; 5279; 5280; 5282; 5283; 5285; 5287; 5288; 5290; 5291; 5293; 5295;
   5296; 5298; 5300; 5301; 5303; 5304; 5306; 5308; 5309; 5311; 5312; 5314;
   5316; 5317; 5319; 5320; 5322; 5324; 5325; 5327; 5328; 5330; 5332; 5333;
   5335; 5336; 5338; 5340; 5341; 5343; 5345; 5346; 5348; 5349; 5351; 5353;
   5354; 5356; 5357; 5359; 5361; 5362; 5364; 5365; 5367; 5369; 5370; 5372;
   5373; 5375; 5377; 5378; 5380; 5381; 5383; 5385; 5386; 5388; 5390; 5391;
   5393], (p384_comb4_body "sqr"));
  (34, "G", "sub", "0", ["xA0"], ["mA2"; "tA"], [("xA0",("sp",384));
   ("mA2",("sp",336)); ("tA",("sp",288))], (p384_comb4_runs [5708,27]),
   (p384_comb4_body "sub"));
  (35, "G", "sub", "0", ["xA"], ["xA0"; "tA"], [("xA",("x30",0));
   ("xA0",("sp",384)); ("tA",("sp",288))], (p384_comb4_runs [5826,27]),
   (p384_comb4_body "sub"));
  (36, "G", "sub", "0", ["xAt"], ["xA"; "tA"], [("xAt",("x30",144));
   ("xA",("x30",0)); ("tA",("sp",288))], (p384_comb4_runs [6035,27]),
   (p384_comb4_body "sub"));
  (37, "G", "add", "0", ["sY"], ["yU"; "yV"], [("sY",("x30",192));
   ("yU",("sp",48)); ("yV",("sp",144))], (p384_comb4_runs [3612,38]),
   (p384_comb4_body "add"));
  (38, "G", "sub", "0", ["b_eB"], ["b_v3"; "b_v2"], [("b_eB",("x28",336));
   ("b_v3",("x27",336)); ("b_v2",("x27",288))], (p384_comb4_runs [220,2; 223,3;
   227,2; 230,2; 233,2; 236,3; 240,2; 243,2; 246,3; 250,2; 253,2; 256,2]),
   (p384_comb4_body "sub"));
  (39, "G", "add", "0", ["b_sA0"], ["b_v0"; "b_v1"], [("b_sA0",("sp",432));
   ("b_v0",("x27",192)); ("b_v1",("x27",240))], (p384_comb4_runs [1,38]),
   (p384_comb4_body "add"));
  (40, "G", "sub", "0", ["b_sA"], ["b_sA0"; "H2"], [("b_sA",("x28",192));
   ("b_sA0",("sp",432)); ("H2",("sp",240))], (p384_comb4_runs [77,27]),
   (p384_comb4_body "sub"));
  (41, "G", "add", "0", ["b_sB0"], ["b_v2"; "b_v3"], [("b_sB0",("x28",0));
   ("b_v2",("x27",288)); ("b_v3",("x27",336))], (p384_comb4_runs [39,38]),
   (p384_comb4_body "add"));
  (42, "G", "sub", "0", ["b_sB"], ["b_sB0"; "H2"], [("b_sB",("x28",288));
   ("b_sB0",("x28",0)); ("H2",("sp",240))], (p384_comb4_runs [131,27]),
   (p384_comb4_body "sub"));
  (43, "G", "mul", "0", ["b_mB"], ["b_lB"; "b_eB"], [("b_mB",("x30",0));
   ("b_lB",("sp",336)); ("b_eB",("x28",336))], [336; 337; 339; 340; 342; 344;
   345; 347; 349; 350; 352; 353; 355; 357; 358; 360; 362; 363; 365; 366; 368;
   370; 371; 373; 375; 376; 378; 379; 381; 383; 384; 386; 388; 389; 391; 392;
   394; 396; 397; 399; 401; 402; 404; 405; 407; 409; 410; 412; 414; 415; 417;
   418; 420; 422; 423; 425; 427; 428; 430; 431; 433; 435; 436; 438; 440; 441;
   443; 444; 446; 448; 449; 451; 453; 454; 456; 457; 459; 461; 462; 464; 466;
   467; 469; 470; 472; 474; 475; 477; 479; 480; 482; 483; 485; 487; 488; 490;
   492; 493; 495; 496; 498; 500; 501; 503; 505; 506; 508; 509; 511; 513; 514;
   516; 518; 519; 521; 522; 524; 526; 527; 529; 531; 532; 534; 535; 537; 539;
   540; 542; 544; 545; 547; 548; 550; 552; 553; 555; 557; 558; 560; 561; 563;
   565; 566; 568; 570; 571; 573; 574; 576; 578; 579; 581; 583; 584; 586; 587;
   589; 591; 592; 594; 596; 597; 599; 600; 602; 604; 605; 607; 609; 610; 612;
   613; 615; 617; 618; 620; 622; 623; 625; 626; 628; 630; 631; 633; 635; 636;
   638; 639; 641; 643; 644; 646; 648; 649; 651; 652; 654; 656; 657; 659; 661;
   662; 664; 665; 667; 669; 670; 672; 674; 675; 677; 678; 680; 682; 683; 685;
   687; 688; 690; 691], (p384_comb4_body "mul"));
  (44, "G", "sub", "0", ["b_xA0"], ["b_mA2"; "b_tA"], [("b_xA0",("x28",0));
   ("b_mA2",("sp",288)); ("b_tA",("sp",384))], (p384_comb4_runs [158,27]),
   (p384_comb4_body "sub"));
  (45, "G", "sub", "0", ["xU"], ["b_xA0"; "b_tA"], [("xU",("sp",0));
   ("b_xA0",("x28",0)); ("b_tA",("sp",384))], (p384_comb4_runs [258,1; 260,2;
   263,2; 266,3; 270,2; 273,2; 276,3; 280,2; 283,2; 286,3; 290,2; 293,2;
   296,1]), (p384_comb4_body "sub"));
  (46, "G", "sqr", "0", ["b_mB2"], ["b_mB"], [("b_mB2",("sp",336));
   ("b_mB",("x30",0))], [770; 772; 773; 775; 777; 778; 780; 781; 783; 785; 786;
   788; 790; 791; 793; 794; 796; 798; 799; 801; 802; 804; 806; 807; 809; 810;
   812; 814; 815; 817; 818; 820; 822; 823; 825; 826; 828; 830; 831; 833; 835;
   836; 838; 839; 841; 843; 844; 846; 847; 849; 851; 852; 854; 855; 857; 859;
   860; 862; 863; 865; 867; 868; 870; 872; 873; 875; 876; 878; 880; 881; 883;
   884; 886; 888; 889; 891; 892; 894; 896; 897; 899; 900; 902; 904; 905; 907;
   909; 910; 912; 913; 915; 917; 918; 920; 921; 923; 925; 926; 928; 929; 931;
   933; 934; 936; 937; 939; 941; 942; 944; 946; 947; 949; 950; 952; 954; 955;
   957; 958; 960; 962; 963; 965; 966; 968; 970; 971; 973; 974; 976; 978; 979;
   981; 983; 984; 986; 987; 989; 991; 992; 994; 995; 997; 999; 1000; 1002;
   1003; 1005; 1007; 1008; 1010; 1011; 1013; 1015; 1016; 1018; 1020; 1021;
   1023; 1024; 1026; 1028; 1029; 1031; 1032; 1034; 1036], (p384_comb4_body
   "sqr"));
  (47, "G", "sub", "0", ["b_xB0"], ["b_mB2"; "b_tB"], [("b_xB0",("x28",96));
   ("b_mB2",("sp",336)); ("b_tB",("x28",144))], (p384_comb4_runs [1148,27]),
   (p384_comb4_body "sub"));
  (48, "G", "sub", "0", ["xV"], ["b_xB0"; "b_tB"], [("xV",("sp",96));
   ("b_xB0",("x28",96)); ("b_tB",("x28",144))], (p384_comb4_runs [1213,27]),
   (p384_comb4_body "sub"));
  (49, "G", "sub", "0", ["b_xAt"], ["xU"; "b_tA"], [("b_xAt",("x30",96));
   ("xU",("sp",0)); ("b_tA",("sp",384))], (p384_comb4_runs [732,3; 736,2;
   739,2; 742,3; 746,2; 749,2; 752,3; 756,2; 759,2; 762,3; 766,2; 769,1]),
   (p384_comb4_body "sub"));
  (50, "N", "nph1", "mul", ["CB_yU"], ["b_sA"; "b_W3"; "b_sB"; "b_W3"],
   [("CB_yU",("sp",8688)); ("b_sA",("x28",192)); ("b_W3",("x28",96));
   ("b_sB",("x28",288))], [196; 199; 202; 206; 209; 212; 216; 219; 222; 226;
   229; 232; 235; 239; 242; 245; 249; 252; 255; 259; 262; 265; 269; 272; 275;
   279; 282; 285; 289; 292; 295; 299; 302; 305; 309; 312; 315; 319; 322; 325;
   329; 332; 335; 338; 341; 343; 346; 348; 351; 354; 356; 359; 361; 364; 367;
   369; 372; 374; 377; 380; 382; 385; 387; 390; 393; 395; 398; 400; 403; 406;
   408; 411; 413; 416; 419; 421; 424; 426; 429; 432; 434; 437; 439; 442; 445;
   447; 450; 452; 455; 458; 460; 463; 465; 468; 471; 473; 476; 478; 481; 484;
   486; 489; 491; 494; 497; 499; 502; 504; 507; 510; 512; 515; 517; 520; 523;
   525; 528; 530; 533; 536; 538; 541; 543; 546; 549; 551; 554; 556; 559; 562;
   564; 567; 569; 572; 575; 577; 580; 582; 585; 588; 590; 593; 595; 598; 601;
   603; 606; 608; 611; 614; 616; 619; 621; 624; 627; 629; 632; 634; 637; 640;
   642; 645; 647; 650; 653; 655; 658; 660; 663; 666; 668; 671; 673; 676; 679;
   681; 684; 686; 689; 692; 695; 698; 701; 705; 708; 711; 715; 718; 721; 725;
   728; 731; 735; 738; 741; 745; 748; 751; 755; 758; 761; 765; 768; 771; 774;
   776; 779; 782; 784; 787; 789; 792; 795; 797; 800; 803; 805; 808; 811; 813;
   816; 819; 821; 824; 827; 829; 832; 834; 837; 840; 842; 845; 848; 850; 853;
   856; 858; 861; 864; 866; 869; 871; 874; 877; 879; 882; 885; 887; 890; 893;
   895; 898; 901; 903; 906; 908; 911; 914; 916; 919; 922; 924; 927; 930; 932;
   935; 938; 940; 943; 945; 948; 951; 953; 956; 959; 961; 964; 967; 969; 972;
   975; 977; 980; 982; 985; 988; 990; 993; 996; 998; 1001; 1004; 1006; 1009;
   1012; 1014; 1017; 1019; 1022; 1025; 1027; 1030; 1033; 1035; 1038; 1041;
   1045; 1048; 1051; 1055; 1058; 1061], []);
  (51, "N", "nph2", "mul", ["PB_yU"], ["CB_yU"; "b_mA"; "b_xAt"; "b_mB";
   "b_xBt"], [("PB_yU",("sp",1440)); ("CB_yU",("sp",8688));
   ("b_mA",("x28",240)); ("b_xAt",("x30",96)); ("b_mB",("x30",0));
   ("b_xBt",("x28",96))], [1339; 1342; 1345; 1347; 1350; 1352; 1355; 1358;
   1360; 1363; 1365; 1368; 1371; 1373; 1376; 1379; 1381; 1384; 1386; 1389;
   1392; 1394; 1397; 1399; 1402; 1405; 1407; 1410; 1412; 1415; 1418; 1420;
   1423; 1425; 1428; 1431; 1433; 1436; 1438; 1441; 1444; 1446; 1449; 1452;
   1454; 1457; 1459; 1462; 1465; 1467; 1470; 1472; 1475; 1478; 1480; 1483;
   1485; 1488; 1491; 1493; 1496; 1498; 1501; 1504; 1506; 1509; 1511; 1514;
   1517; 1519; 1522; 1525; 1527; 1530; 1532; 1535; 1538; 1540; 1543; 1545;
   1548; 1551; 1553; 1556; 1558; 1561; 1564; 1566; 1569; 1571; 1574; 1577;
   1579; 1582; 1584; 1587; 1590; 1592; 1595; 1598; 1600; 1603; 1605; 1608;
   1611; 1613; 1616; 1618; 1621; 1624; 1626; 1629; 1631; 1634; 1637; 1639;
   1642; 1644; 1647; 1650; 1652; 1655; 1657; 1660; 1663; 1665; 1668; 1671;
   1673; 1676; 1678; 1681; 1684; 1686; 1690; 1693; 1696; 1700; 1703; 1707;
   1710; 1713; 1717; 1720; 1723; 1727; 1730; 1733; 1736; 1740; 1743; 1746;
   1750; 1753; 1756; 1760; 1763; 1766; 1769; 1773; 1776; 1779; 1782; 1784;
   1787; 1790; 1792; 1795; 1797; 1800; 1803; 1805; 1808; 1810; 1813; 1816;
   1818; 1821; 1823; 1826; 1829; 1831; 1834; 1836; 1839; 1842; 1844; 1847;
   1850; 1852; 1855; 1857; 1860; 1863; 1865; 1868; 1870; 1873; 1876; 1878;
   1881; 1883; 1886; 1889; 1891; 1894; 1896; 1899; 1902; 1904; 1907; 1909;
   1912; 1915; 1917; 1920; 1923; 1925; 1928; 1930; 1933; 1936; 1938; 1941;
   1943; 1946; 1949; 1951; 1954; 1956; 1959; 1962; 1964; 1967; 1969; 1972;
   1975; 1977; 1980; 1982; 1985; 1988; 1990; 1993; 1996; 1998; 2001; 2003;
   2006; 2009; 2011; 2014; 2016; 2019; 2022; 2024; 2027; 2029; 2032; 2035;
   2037; 2040; 2042; 2045; 2048; 2050; 2053; 2055; 2058; 2061; 2063; 2066;
   2069; 2071; 2074; 2076; 2079; 2082; 2084; 2087; 2089; 2092; 2095; 2097;
   2100; 2102; 2105; 2108; 2110; 2113; 2115; 2118; 2121; 2123; 2126; 2128;
   2131; 2134; 2136; 2139; 2142; 2144; 2147; 2149; 2152; 2155; 2157; 2160;
   2162; 2165; 2168; 2170; 2173; 2175; 2178; 2181; 2183; 2186; 2188; 2191;
   2194; 2196; 2199; 2201; 2204; 2207; 2209; 2212; 2215; 2217; 2220; 2222;
   2225; 2228; 2230; 2233; 2235; 2238; 2241; 2243; 2246; 2248; 2251; 2254;
   2256; 2259; 2261; 2264; 2267; 2269; 2272; 2274; 2277; 2280; 2282; 2285;
   2288; 2290; 2293; 2295; 2298; 2301; 2303; 2306; 2308; 2311; 2314; 2316;
   2319; 2321; 2324; 2327; 2329; 2332; 2334; 2337; 2340; 2342; 2345; 2347;
   2350; 2353; 2355; 2358; 2361; 2363; 2366; 2368; 2371; 2374; 2376; 2379;
   2381; 2384; 2387; 2389; 2392; 2394; 2397; 2400; 2402; 2405; 2407; 2410;
   2413; 2415; 2418; 2420], []);
  (52, "G", "red13", "0", ["yU"], ["PB_yU"], [("yU",("sp",48));
   ("PB_yU",("sp",1440))], [2708; 2710; 2711; 2713; 2714; 2716; 2718; 2719;
   2721; 2722; 2724; 2725; 2727; 2728; 2730; 2731; 2733; 2735; 2736; 2738;
   2739; 2741; 2742; 2744; 2745; 2747; 2748; 2750; 2751; 2753; 2755; 2756;
   2758; 2759; 2761; 2762; 2764; 2765; 2767; 2768; 2770; 2771; 2773; 2775;
   2776; 2778; 2779; 2781; 2782; 2784; 2785; 2787; 2788; 2790; 2791; 2793;
   2795; 2796; 2798; 2799; 2801; 2802; 2804; 2805; 2807; 2808; 2810; 2812;
   2813; 2815; 2816; 2818; 2819; 2821; 2822; 2824; 2825; 2827; 2828; 2830;
   2832; 2833; 2835; 2836; 2838; 2839; 2841; 2842; 2844; 2845; 2847; 2848],
   (p384_comb4_body "red13"));
  (53, "G", "red13", "1", ["yV"], ["PB_yU"], [("yV",("sp",144));
   ("PB_yU",("sp",1440))], [3245; 3246; 3248; 3249; 3251; 3252; 3254; 3255;
   3257; 3259; 3260; 3262; 3263; 3265; 3266; 3268; 3269; 3271; 3272; 3274;
   3276; 3277; 3279; 3280; 3282; 3283; 3285; 3286; 3288; 3289; 3291; 3292;
   3294; 3296; 3297; 3299; 3300; 3302; 3303; 3305; 3306; 3308; 3309; 3311;
   3312; 3314; 3316; 3317; 3319; 3320; 3322; 3323; 3325; 3326; 3328; 3329;
   3331; 3332; 3334; 3336; 3337; 3339; 3340; 3342; 3343; 3345; 3346; 3348;
   3349; 3351; 3353; 3354; 3356; 3357; 3359; 3360; 3362; 3363; 3365; 3366;
   3368; 3369; 3371; 3373; 3374; 3376; 3377; 3379; 3380; 3382; 3383; 3385],
   (p384_comb4_body "red13"));
  (54, "G", "sub", "0", ["b_xBt"], ["xV"; "b_tB"], [("b_xBt",("x28",96));
   ("xV",("sp",96)); ("b_tB",("x28",144))], (p384_comb4_runs [1278,27]),
   (p384_comb4_body "sub"))]
 (replicate 0 6061)
 [(2,[("x26",240,6,8); ("x26",192,6,8)]); (3,[("x28",336,6,8)]);
  (4,[("x26",336,6,8); ("x26",288,6,8)]); (5,[("x28",384,6,8)]);
  (10,[("x30",48,6,8)]); (11,[("sp",432,6,8); ("sp",288,6,8);
  ("x28",144,6,8)]); (12,[("sp",1648,12,16); ("sp",1656,12,16)]);
  (14,[("x28",48,6,8); ("x28",288,6,8)]); (15,[("x28",0,6,8); ("x30",144,6,8);
  ("x28",240,6,8); ("sp",432,6,8)]); (16,[("sp",1648,12,16);
  ("sp",1656,12,16)]); (20,[("x28",192,6,8); ("sp",288,6,8)]);
  (24,[("x30",0,6,8)]); (25,[("sp",0,6,8); ("sp",96,6,8)]);
  (26,[("x28",288,6,8)]); (27,[("x28",96,6,8)]); (28,[("x26",48,6,8);
  ("x26",0,6,8)]); (29,[("sp",384,6,8); ("sp",336,6,8)]);
  (31,[("sp",1440,12,16); ("sp",1448,12,16)]); (32,[("x26",144,6,8);
  ("x26",96,6,8)]); (34,[("sp",336,6,8)]); (35,[("sp",384,6,8)]);
  (36,[("sp",288,6,8)]); (37,[("sp",48,6,8); ("sp",144,6,8)]);
  (38,[("x27",288,6,8); ("x27",336,6,8)]); (39,[("x27",192,6,8);
  ("x27",240,6,8)]); (40,[("sp",432,6,8)]); (42,[("x28",0,6,8)]);
  (43,[("x28",336,6,8); ("sp",336,6,8)]); (44,[("sp",288,6,8)]);
  (45,[("x28",0,6,8)]); (47,[("sp",336,6,8)]); (48,[("x28",96,6,8)]);
  (49,[("sp",384,6,8)]); (50,[("x28",192,6,8); ("x28",288,6,8);
  ("x28",96,6,8)]); (51,[("x30",0,6,8); ("x30",96,6,8); ("sp",8688,54,8);
  ("x28",96,6,8); ("x28",240,6,8)]); (53,[("sp",1440,13,16);
  ("sp",1448,13,16)]); (54,[("x28",144,6,8)])]
 []
 [("W",("sp",192)); ("W3",("x28",144)); ("f1",("x30",288)); ("mA",("x30",96));
  ("mB",("x30",240)); ("mR",("x30",48)); ("sA",("x28",432));
  ("sB",("x28",336)); ("sY",("x30",192)); ("tB",("x28",96));
  ("tR1",("x28",384)); ("xA",("x30",0)); ("xAt",("x30",144));
  ("H2",("sp",240))];;

(* driver data of region loop: 9748 steps from pc offset 0x7c10 *)
(* (generated from the annotated assembly of the function) *)

let comb4_region_loop = comb4_mk_region "loop" 0x7c10 9748
 [(0, "G", "sub", "0", ["eA"], ["v1"; "v0"], [("eA",("x28",48));
   ("v1",("x26",240)); ("v0",("x26",192))], (p384_comb4_runs [2766,2; 2769,2;
   2772,3; 2776,2; 2779,2; 2782,3; 2786,2; 2789,2; 2792,3; 2796,2; 2799,2;
   2802,2]), (p384_comb4_body "sub"));
  (1, "G", "sub", "0", ["eB"], ["v3"; "v2"], [("eB",("x28",0));
   ("v3",("x26",336)); ("v2",("x26",288))], (p384_comb4_runs [1490,1; 1492,2;
   1495,3; 1499,2; 1502,2; 1505,3; 1509,2; 1512,2; 1515,3; 1519,2; 1522,2;
   1525,3]), (p384_comb4_body "sub"));
  (2, "G", "add", "0", ["sA0"], ["v0"; "v1"], [("sA0",("x28",336));
   ("v0",("x26",192)); ("v1",("x26",240))], (p384_comb4_runs [4549,2; 4552,3;
   4556,2; 4559,2; 4562,3; 4566,2; 4569,2; 4572,2; 4575,3; 4579,2; 4582,2;
   4585,3; 4589,2; 4592,2; 4595,2; 4598,3; 4602,1]), (p384_comb4_body "add"));
  (3, "G", "sub", "0", ["sA"], ["sA0"; "H2"], [("sA",("x28",432));
   ("sA0",("x28",336)); ("H2",("sp",240))], (p384_comb4_runs [4657,2; 4660,2;
   4663,3; 4667,2; 4670,2; 4673,3; 4677,2; 4680,2; 4683,3; 4687,2; 4690,2;
   4693,2]), (p384_comb4_body "sub"));
  (4, "G", "add", "0", ["sB0"], ["v2"; "v3"], [("sB0",("x28",384));
   ("v2",("x26",288)); ("v3",("x26",336))], (p384_comb4_runs [4603,1; 4605,2;
   4608,3; 4612,2; 4615,2; 4618,3; 4622,2; 4625,2; 4628,2; 4631,3; 4635,2;
   4638,2; 4641,3; 4645,4; 4650,3; 4654,2]), (p384_comb4_body "add"));
  (5, "G", "sub", "0", ["sB"], ["sB0"; "H2"], [("sB",("x28",336));
   ("sB0",("x28",384)); ("H2",("sp",240))], (p384_comb4_runs [4699,2; 4702,3;
   4706,2; 4709,2; 4712,3; 4716,2; 4719,2; 4722,3; 4726,2; 4729,2; 4732,3;
   4736,1]), (p384_comb4_body "sub"));
  (6, "G", "sub", "0", ["d0"], ["x1"; "x0"], [("d0",("sp",288));
   ("x1",("x26",48)); ("x0",("x26",0))], (p384_comb4_runs [573,1; 575,3; 579,2;
   582,2; 585,3; 589,2; 592,2; 595,3; 599,2; 602,2; 605,3; 609,2]),
   (p384_comb4_body "sub"));
  (7, "G", "sub", "0", ["d1"], ["x3"; "x2"], [("d1",("sp",432));
   ("x3",("x26",144)); ("x2",("x26",96))], (p384_comb4_runs [612,2; 615,3;
   619,2; 622,2; 625,3; 629,2; 632,2; 635,3; 639,2; 642,2; 645,3; 649,1]),
   (p384_comb4_body "sub"));
  (8, "G", "mul", "0", ["g"], ["d0"; "d1"], [("g",("x28",192));
   ("d0",("sp",288)); ("d1",("sp",432))], [3696; 3698; 3699; 3701; 3702; 3704;
   3706; 3707; 3709; 3711; 3712; 3714; 3715; 3717; 3719; 3720; 3722; 3724;
   3725; 3727; 3728; 3730; 3732; 3733; 3735; 3737; 3738; 3740; 3741; 3743;
   3745; 3746; 3748; 3750; 3751; 3753; 3754; 3756; 3758; 3759; 3761; 3763;
   3764; 3766; 3767; 3769; 3771; 3772; 3774; 3776; 3777; 3779; 3780; 3782;
   3784; 3785; 3787; 3789; 3790; 3792; 3793; 3795; 3797; 3798; 3800; 3802;
   3803; 3805; 3806; 3808; 3810; 3811; 3813; 3815; 3816; 3818; 3819; 3821;
   3823; 3824; 3826; 3828; 3829; 3831; 3832; 3834; 3836; 3837; 3839; 3841;
   3842; 3844; 3845; 3847; 3849; 3850; 3852; 3854; 3855; 3857; 3858; 3860;
   3862; 3863; 3864; 3866; 3867; 3869; 3870; 3872; 3874; 3875; 3877; 3879;
   3880; 3882; 3883; 3885; 3887; 3888; 3890; 3892; 3893; 3895; 3896; 3898;
   3900; 3901; 3903; 3905; 3906; 3908; 3909; 3911; 3913; 3914; 3916; 3917;
   3919; 3921; 3922; 3924; 3926; 3927; 3929; 3930; 3932; 3934; 3935; 3937;
   3939; 3940; 3942; 3943; 3945; 3947; 3948; 3950; 3952; 3953; 3955; 3956;
   3958; 3960; 3961; 3963; 3965; 3966; 3968; 3969; 3971; 3973; 3974; 3976;
   3978; 3979; 3981; 3982; 3984; 3986; 3987; 3989; 3991; 3992; 3994; 3995;
   3997; 3999; 4000; 4002; 4004; 4005; 4007; 4008; 4010; 4012; 4013; 4015;
   4017; 4018; 4020; 4021; 4023; 4025; 4026; 4028; 4030; 4031; 4033; 4034;
   4036; 4038; 4039; 4041; 4043; 4044; 4046; 4047; 4049; 4051],
   (p384_comb4_body "mul"));
  (9, "G", "sub", "0", ["d"], ["xV"; "xU"], [("d",("x30",48));
   ("xV",("sp",96)); ("xU",("sp",0))], (p384_comb4_runs [5085,1; 5087,2;
   5090,3; 5094,2; 5097,2; 5100,3; 5104,2; 5107,2; 5110,3; 5114,2; 5117,2;
   5120,3]), (p384_comb4_body "sub"));
  (10, "G", "mul", "0", ["Z"], ["W"; "d"], [("Z",("x28",144));
   ("W",("sp",192)); ("d",("x30",48))], [5573; 5575; 5576; 5578; 5579; 5581;
   5583; 5584; 5586; 5588; 5589; 5591; 5592; 5594; 5596; 5597; 5599; 5601;
   5602; 5604; 5605; 5607; 5609; 5610; 5612; 5614; 5615; 5617; 5618; 5620;
   5622; 5623; 5625; 5627; 5628; 5630; 5631; 5633; 5635; 5636; 5638; 5639;
   5641; 5643; 5644; 5646; 5648; 5649; 5651; 5652; 5654; 5656; 5657; 5659;
   5661; 5662; 5664; 5665; 5667; 5669; 5670; 5672; 5674; 5675; 5677; 5678;
   5680; 5682; 5683; 5685; 5687; 5688; 5690; 5691; 5693; 5695; 5696; 5698;
   5700; 5701; 5703; 5704; 5706; 5708; 5709; 5711; 5712; 5714; 5716; 5717;
   5719; 5721; 5722; 5724; 5725; 5727; 5729; 5730; 5732; 5734; 5735; 5737;
   5738; 5740; 5742; 5743; 5745; 5747; 5748; 5750; 5751; 5753; 5755; 5756;
   5758; 5760; 5761; 5763; 5764; 5766; 5768; 5769; 5771; 5773; 5774; 5776;
   5777; 5779; 5781; 5782; 5784; 5785; 5787; 5789; 5790; 5792; 5794; 5795;
   5797; 5798; 5800; 5802; 5803; 5805; 5807; 5808; 5810; 5811; 5813; 5815;
   5816; 5818; 5820; 5821; 5823; 5824; 5826; 5828; 5829; 5831; 5833; 5834;
   5836; 5837; 5839; 5841; 5842; 5844; 5846; 5847; 5849; 5850; 5852; 5854;
   5855; 5857; 5858; 5860; 5862; 5863; 5865; 5867; 5868; 5870; 5871; 5873;
   5875; 5876; 5878; 5880; 5881; 5883; 5884; 5886; 5888; 5889; 5891; 5893;
   5894; 5896; 5897; 5899; 5901; 5902; 5904; 5906; 5907; 5909; 5910; 5912;
   5914; 5915; 5917; 5919; 5920; 5922; 5923; 5925; 5927; 5928],
   (p384_comb4_body "mul"));
  (11, "N", "nmul2", "0", ["PB_lA"], ["d1"; "Z"; "d0"; "Z"],
   [("PB_lA",("sp",1648)); ("d1",("sp",432)); ("Z",("x28",144));
   ("d0",("sp",288))], [6516; 6518; 6521; 6524; 6526; 6529; 6532; 6534; 6537;
   6539; 6542; 6545; 6547; 6550; 6553; 6555; 6558; 6561; 6563; 6566; 6569;
   6571; 6574; 6576; 6579; 6582; 6584; 6587; 6590; 6592; 6595; 6598; 6600;
   6603; 6606; 6608; 6611; 6613; 6616; 6619; 6621; 6624; 6627; 6629; 6632;
   6635; 6637; 6640; 6643; 6645; 6648; 6650; 6653; 6656; 6658; 6661; 6664;
   6666; 6669; 6672; 6674; 6677; 6680; 6682; 6685; 6687; 6690; 6693; 6695;
   6698; 6701; 6703; 6706; 6709; 6711; 6714; 6717; 6719; 6722; 6724; 6727;
   6730; 6732; 6735; 6738; 6740; 6743; 6746; 6748; 6751; 6754; 6756; 6759;
   6761; 6764; 6767; 6769; 6772; 6775; 6777; 6780; 6783; 6785; 6788; 6791;
   6793; 6796; 6798; 6801; 6804; 6806; 6809; 6812; 6814; 6817; 6820; 6822;
   6825; 6828; 6831; 6834; 6837; 6839; 6842; 6845; 6848; 6851; 6853; 6856;
   6859; 6862; 6865; 6868; 6870; 6873; 6876; 6879; 6882; 6885; 6888; 6890;
   6893; 6896; 6899; 6902; 6905; 6908; 6910; 6913; 6916; 6919; 6922; 6925;
   6927; 6930; 6933; 6936; 6939; 6942; 6945; 6947; 6950; 6953; 6956; 6959;
   6962; 6965; 6967; 6970; 6973; 6976; 6979; 6982; 6985; 6987; 6990; 6993;
   6996; 6999; 7002; 7004; 7007; 7010; 7013; 7016; 7019; 7022; 7024; 7027;
   7030; 7033; 7036; 7039; 7042; 7044; 7047; 7050; 7053; 7056; 7059; 7062;
   7064; 7067; 7070; 7073; 7076; 7079; 7081; 7084; 7087; 7090; 7093; 7096;
   7099; 7101; 7104; 7107; 7110; 7113; 7116; 7119; 7121; 7124; 7127; 7130;
   7133; 7136; 7139; 7141; 7144; 7146; 7149; 7152; 7154; 7157; 7159; 7162;
   7165; 7167; 7170; 7172; 7175; 7178; 7180; 7183; 7185; 7188; 7191; 7193;
   7196; 7198; 7201; 7204; 7206; 7209; 7211; 7214; 7217; 7219; 7222; 7224;
   7227; 7230; 7232; 7235; 7237; 7240; 7243; 7245; 7248; 7250; 7253; 7256;
   7258; 7261; 7263; 7266; 7269; 7271; 7274; 7276; 7279; 7282; 7284; 7287;
   7290; 7292; 7295; 7297; 7300; 7303; 7305; 7308; 7310; 7313; 7316; 7318;
   7321; 7323; 7326; 7329; 7331; 7334; 7336; 7339; 7342; 7344; 7347; 7349;
   7352; 7355; 7357; 7360; 7362; 7365; 7368; 7370; 7373; 7375; 7378; 7381;
   7383; 7386; 7388; 7391; 7394; 7396; 7399; 7401; 7404; 7407; 7409; 7412;
   7414; 7417; 7420; 7422; 7425; 7427; 7430; 7433; 7435; 7438; 7440; 7443;
   7446; 7448; 7451; 7453; 7456; 7459; 7461; 7464; 7466; 7469; 7472; 7474;
   7477; 7479; 7482], []);
  (12, "G", "red12", "0", ["lA"], ["PB_lA"], [("lA",("x28",288));
   ("PB_lA",("sp",1648))], [8032; 8033; 8035; 8036; 8038; 8039; 8041; 8042;
   8044; 8045; 8047; 8048; 8050; 8051; 8053; 8054; 8056; 8057; 8059; 8061;
   8062; 8064; 8065; 8067; 8068; 8070; 8071; 8073; 8074; 8076; 8077; 8079;
   8080; 8082; 8083; 8085; 8087; 8088; 8090; 8091; 8093; 8094; 8096; 8097;
   8099; 8100; 8102; 8103; 8105; 8106; 8108; 8109; 8111; 8112; 8114; 8116;
   8117; 8119; 8120; 8122; 8123; 8125; 8126; 8128; 8129; 8131; 8132; 8134;
   8135; 8137; 8138; 8140; 8142; 8143; 8145; 8146; 8148; 8149; 8151; 8152;
   8154; 8155; 8157; 8158; 8160; 8161; 8163; 8164; 8166; 8167; 8169],
   (p384_comb4_body "red12"));
  (13, "G", "red12", "1", ["lB"], ["PB_lA"], [("lB",("sp",432));
   ("PB_lA",("sp",1648))], [7893; 7894; 7896; 7897; 7899; 7900; 7902; 7903;
   7905; 7906; 7908; 7909; 7911; 7912; 7914; 7915; 7917; 7918; 7920; 7922;
   7923; 7925; 7926; 7928; 7929; 7931; 7932; 7934; 7935; 7937; 7938; 7940;
   7941; 7943; 7944; 7946; 7948; 7949; 7951; 7952; 7954; 7955; 7957; 7958;
   7960; 7961; 7963; 7964; 7966; 7967; 7969; 7970; 7972; 7973; 7975; 7977;
   7978; 7980; 7981; 7983; 7984; 7986; 7987; 7989; 7990; 7992; 7993; 7995;
   7996; 7998; 7999; 8001; 8003; 8004; 8006; 8007; 8009; 8010; 8012; 8013;
   8015; 8016; 8018; 8019; 8021; 8022; 8024; 8025; 8027; 8028; 8030],
   (p384_comb4_body "red12"));
  (14, "G", "mul", "0", ["mA"], ["lA"; "eA"], [("mA",("x30",96));
   ("lA",("x28",288)); ("eA",("x28",48))], [8527; 8529; 8530; 8532; 8533; 8535;
   8537; 8538; 8540; 8542; 8543; 8545; 8546; 8548; 8550; 8551; 8553; 8555;
   8556; 8558; 8559; 8561; 8563; 8564; 8566; 8568; 8569; 8571; 8572; 8574;
   8576; 8577; 8579; 8581; 8582; 8584; 8585; 8587; 8589; 8590; 8592; 8593;
   8595; 8597; 8598; 8600; 8602; 8603; 8605; 8606; 8608; 8610; 8611; 8613;
   8615; 8616; 8618; 8619; 8621; 8623; 8624; 8626; 8628; 8629; 8631; 8632;
   8634; 8636; 8637; 8639; 8641; 8642; 8644; 8645; 8647; 8649; 8650; 8652;
   8654; 8655; 8657; 8658; 8660; 8662; 8663; 8665; 8667; 8668; 8670; 8671;
   8673; 8675; 8676; 8678; 8680; 8681; 8683; 8684; 8686; 8688; 8689; 8691;
   8693; 8694; 8696; 8697; 8699; 8701; 8702; 8704; 8705; 8707; 8709; 8710;
   8712; 8714; 8715; 8717; 8718; 8720; 8722; 8723; 8725; 8727; 8728; 8730;
   8731; 8733; 8735; 8736; 8738; 8740; 8741; 8743; 8744; 8746; 8748; 8749;
   8751; 8753; 8754; 8756; 8757; 8759; 8761; 8762; 8764; 8766; 8767; 8769;
   8770; 8772; 8774; 8775; 8777; 8779; 8780; 8782; 8783; 8785; 8787; 8788;
   8790; 8792; 8793; 8795; 8796; 8798; 8800; 8801; 8803; 8805; 8806; 8808;
   8809; 8811; 8813; 8814; 8816; 8818; 8819; 8821; 8822; 8824; 8826; 8827;
   8829; 8830; 8832; 8834; 8835; 8837; 8839; 8840; 8842; 8843; 8845; 8847;
   8848; 8850; 8852; 8853; 8855; 8856; 8858; 8860; 8861; 8863; 8865; 8866;
   8868; 8869; 8871; 8873; 8874; 8876; 8878; 8879; 8881; 8882],
   (p384_comb4_body "mul"));
  (15, "N", "nmul2", "0", ["PB_mB"], ["lB"; "eB"; "Q"; "f0"],
   [("PB_mB",("sp",1648)); ("lB",("sp",432)); ("eB",("x28",0));
   ("Q",("x30",144)); ("f0",("x28",240))], [8461; 8463; 8466; 8469; 8471; 8474;
   8476; 8479; 8482; 8484; 8487; 8489; 8492; 8495; 8497; 8500; 8502; 8505;
   8508; 8510; 8513; 8515; 8518; 8521; 8523; 8526; 8528; 8531; 8534; 8536;
   8539; 8541; 8544; 8547; 8549; 8552; 8554; 8557; 8560; 8562; 8565; 8567;
   8570; 8573; 8575; 8578; 8580; 8583; 8586; 8588; 8591; 8594; 8596; 8599;
   8601; 8604; 8607; 8609; 8612; 8614; 8617; 8620; 8622; 8625; 8627; 8630;
   8633; 8635; 8638; 8640; 8643; 8646; 8648; 8651; 8653; 8656; 8659; 8661;
   8664; 8666; 8669; 8672; 8674; 8677; 8679; 8682; 8685; 8687; 8690; 8692;
   8695; 8698; 8700; 8703; 8706; 8708; 8711; 8713; 8716; 8719; 8721; 8724;
   8726; 8729; 8732; 8734; 8737; 8739; 8742; 8745; 8747; 8750; 8752; 8755;
   8758; 8760; 8763; 8765; 8768; 8771; 8773; 8776; 8778; 8781; 8784; 8786;
   8789; 8791; 8794; 8797; 8799; 8802; 8804; 8807; 8810; 8812; 8815; 8817;
   8820; 8823; 8825; 8828; 8831; 8833; 8836; 8838; 8841; 8844; 8846; 8849;
   8851; 8854; 8857; 8859; 8862; 8864; 8867; 8870; 8872; 8875; 8877; 8880;
   8883; 8885; 8888; 8891; 8894; 8897; 8900; 8903; 8906; 8909; 8911; 8914;
   8917; 8920; 8923; 8926; 8929; 8932; 8935; 8938; 8940; 8943; 8946; 8949;
   8952; 8955; 8958; 8961; 8964; 8967; 8969; 8972; 8975; 8978; 8981; 8984;
   8987; 8990; 8993; 8995; 8998; 9001; 9004; 9007; 9010; 9013; 9016; 9019;
   9022; 9024; 9027; 9030; 9032; 9035; 9038; 9040; 9043; 9046; 9048; 9051;
   9053; 9056; 9059; 9061; 9064; 9067; 9069; 9072; 9075; 9077; 9080; 9083;
   9085; 9088; 9091; 9093; 9096; 9098; 9101; 9104; 9106; 9109; 9112; 9114;
   9117; 9120; 9122; 9125; 9128; 9130; 9133; 9136; 9138; 9141; 9143; 9146;
   9149; 9151; 9154; 9157; 9159; 9162; 9165; 9167; 9170; 9173; 9175; 9178;
   9181; 9183; 9186; 9188; 9191; 9194; 9196; 9199; 9202; 9204; 9207; 9210;
   9212; 9215; 9218; 9220; 9223; 9226; 9228; 9231; 9233; 9236; 9239; 9241;
   9244; 9247; 9249; 9252; 9255; 9257; 9260; 9263; 9265; 9268; 9271; 9273;
   9276; 9278; 9281; 9284; 9286; 9289; 9292; 9295; 9298; 9301; 9304; 9306;
   9309; 9312; 9315; 9318; 9321; 9324; 9327; 9330; 9332; 9335; 9338; 9341;
   9344; 9347; 9350; 9353; 9356; 9359; 9361; 9364; 9367; 9370; 9373; 9376;
   9379; 9382; 9385; 9388; 9390; 9393; 9396; 9399; 9402; 9405; 9408; 9411;
   9414; 9417; 9419; 9422; 9425; 9428; 9431; 9435; 9438; 9441; 9445; 9448;
   9451; 9455; 9458; 9461; 9465; 9468; 9471; 9475; 9478; 9481; 9485; 9488;
   9491], []);
  (16, "G", "red12", "0", ["mB"], ["PB_mB"], [("mB",("x30",240));
   ("PB_mB",("sp",1648))], (p384_comb4_runs [9567,91]), (p384_comb4_body
   "red12"));
  (17, "G", "red12", "1", ["f1"], ["PB_mB"], [("f1",("x30",288));
   ("PB_mB",("sp",1648))], (p384_comb4_runs [9658,91]), (p384_comb4_body
   "red12"));
  (18, "G", "mul", "0", ["Q"], ["d"; "g"], [("Q",("x30",144));
   ("d",("x30",48)); ("g",("x28",192))], [5217; 5219; 5220; 5222; 5223; 5225;
   5227; 5228; 5230; 5232; 5233; 5235; 5236; 5238; 5240; 5241; 5243; 5245;
   5246; 5248; 5249; 5251; 5253; 5254; 5256; 5258; 5259; 5261; 5262; 5264;
   5266; 5267; 5269; 5271; 5272; 5274; 5275; 5277; 5279; 5280; 5282; 5284;
   5285; 5287; 5288; 5290; 5292; 5293; 5295; 5296; 5298; 5300; 5301; 5303;
   5305; 5306; 5308; 5309; 5311; 5313; 5314; 5316; 5318; 5319; 5321; 5322;
   5324; 5326; 5327; 5329; 5331; 5332; 5334; 5335; 5337; 5339; 5340; 5342;
   5344; 5345; 5347; 5348; 5350; 5352; 5353; 5355; 5357; 5358; 5360; 5361;
   5363; 5365; 5366; 5368; 5370; 5371; 5373; 5374; 5376; 5378; 5379; 5381;
   5383; 5384; 5386; 5387; 5389; 5391; 5392; 5394; 5396; 5397; 5399; 5400;
   5402; 5404; 5405; 5407; 5408; 5410; 5412; 5413; 5415; 5417; 5418; 5420;
   5421; 5423; 5425; 5426; 5428; 5430; 5431; 5433; 5434; 5436; 5438; 5439;
   5441; 5443; 5444; 5445; 5446; 5448; 5450; 5451; 5453; 5455; 5456; 5458;
   5459; 5461; 5463; 5464; 5466; 5468; 5469; 5471; 5472; 5474; 5476; 5477;
   5479; 5481; 5482; 5484; 5485; 5487; 5489; 5490; 5492; 5493; 5495; 5497;
   5498; 5500; 5502; 5503; 5505; 5506; 5508; 5510; 5511; 5513; 5515; 5516;
   5518; 5519; 5521; 5523; 5524; 5526; 5528; 5529; 5531; 5532; 5534; 5536;
   5537; 5539; 5541; 5542; 5544; 5545; 5547; 5549; 5550; 5552; 5554; 5555;
   5557; 5558; 5560; 5562; 5563; 5565; 5566; 5568; 5570; 5571],
   (p384_comb4_body "mul"));
  (19, "G", "sub", "0", ["ee"], ["yV"; "yU"], [("ee",("sp",288));
   ("yV",("sp",144)); ("yU",("sp",48))], (p384_comb4_runs [7496,1; 7498,2;
   7501,2; 7504,3; 7508,2; 7511,2; 7514,3; 7518,2; 7521,2; 7524,3; 7528,2;
   7531,2; 7534,1]), (p384_comb4_body "sub"));
  (20, "G", "mul", "0", ["mR"], ["ee"; "g"], [("mR",("x30",48));
   ("ee",("sp",288)); ("g",("x28",192))], [8171; 8172; 8174; 8175; 8177; 8179;
   8180; 8182; 8184; 8185; 8187; 8188; 8190; 8192; 8193; 8195; 8197; 8198;
   8200; 8201; 8203; 8205; 8206; 8208; 8210; 8211; 8213; 8214; 8216; 8218;
   8219; 8221; 8223; 8224; 8226; 8227; 8229; 8231; 8232; 8234; 8236; 8237;
   8239; 8240; 8242; 8244; 8245; 8247; 8249; 8250; 8252; 8253; 8255; 8257;
   8258; 8260; 8262; 8263; 8265; 8266; 8268; 8270; 8271; 8273; 8275; 8276;
   8278; 8279; 8281; 8283; 8284; 8286; 8288; 8289; 8291; 8292; 8294; 8296;
   8297; 8299; 8301; 8302; 8304; 8305; 8307; 8309; 8310; 8312; 8314; 8315;
   8317; 8318; 8320; 8322; 8323; 8325; 8327; 8328; 8330; 8331; 8333; 8335;
   8336; 8338; 8340; 8341; 8343; 8344; 8346; 8348; 8349; 8351; 8353; 8354;
   8356; 8357; 8359; 8361; 8362; 8364; 8366; 8367; 8369; 8370; 8372; 8374;
   8375; 8377; 8379; 8380; 8382; 8383; 8385; 8387; 8388; 8390; 8392; 8393;
   8395; 8396; 8398; 8400; 8401; 8403; 8405; 8406; 8408; 8409; 8411; 8413;
   8414; 8416; 8418; 8419; 8421; 8422; 8424; 8426; 8427; 8429; 8431; 8432;
   8434; 8435; 8437; 8439; 8440; 8442; 8444; 8445; 8447; 8448; 8450; 8452;
   8453; 8455; 8457; 8458; 8459; 8460; 8462; 8464; 8465; 8467; 8468; 8470;
   8472; 8473; 8475; 8477; 8478; 8480; 8481; 8483; 8485; 8486; 8488; 8490;
   8491; 8493; 8494; 8496; 8498; 8499; 8501; 8503; 8504; 8506; 8507; 8509;
   8511; 8512; 8514; 8516; 8517; 8519; 8520; 8522; 8524; 8525],
   (p384_comb4_body "mul"));
  (21, "G", "mul", "0", ["W"], ["W"; "Q"], [("W",("sp",192));
   ("Q",("x30",144))], [5930; 5931; 5933; 5935; 5936; 5938; 5940; 5941; 5943;
   5944; 5946; 5948; 5949; 5951; 5953; 5954; 5956; 5957; 5959; 5961; 5962;
   5964; 5966; 5967; 5969; 5970; 5972; 5974; 5975; 5977; 5979; 5980; 5982;
   5983; 5985; 5987; 5988; 5990; 5992; 5993; 5995; 5996; 5998; 6000; 6001;
   6003; 6004; 6006; 6008; 6009; 6011; 6013; 6014; 6016; 6017; 6019; 6021;
   6022; 6024; 6026; 6027; 6029; 6030; 6032; 6034; 6035; 6037; 6039; 6040;
   6042; 6043; 6045; 6047; 6048; 6050; 6052; 6053; 6055; 6056; 6058; 6060;
   6061; 6063; 6065; 6066; 6068; 6069; 6071; 6073; 6074; 6076; 6077; 6079;
   6081; 6082; 6084; 6086; 6087; 6089; 6090; 6092; 6094; 6095; 6097; 6099;
   6100; 6102; 6103; 6105; 6107; 6108; 6110; 6112; 6113; 6115; 6116; 6118;
   6120; 6121; 6123; 6125; 6126; 6128; 6129; 6131; 6133; 6134; 6136; 6137;
   6139; 6141; 6142; 6144; 6146; 6147; 6149; 6150; 6152; 6154; 6155; 6157;
   6159; 6160; 6162; 6163; 6165; 6167; 6168; 6170; 6172; 6173; 6175; 6176;
   6178; 6180; 6181; 6183; 6185; 6186; 6188; 6189; 6191; 6193; 6194; 6196;
   6198; 6199; 6201; 6202; 6204; 6206; 6207; 6209; 6210; 6212; 6214; 6215;
   6217; 6219; 6220; 6222; 6223; 6225; 6227; 6228; 6230; 6232; 6233; 6235;
   6236; 6238; 6240; 6241; 6243; 6245; 6246; 6248; 6249; 6251; 6253; 6254;
   6256; 6258; 6259; 6261; 6262; 6264; 6266; 6267; 6269; 6271; 6272; 6274;
   6275; 6277; 6279; 6280; 6282; 6283; 6285], (p384_comb4_body "mul"));
  (22, "G", "sqr", "0", ["Q2"], ["Q"], [("Q2",("x30",0)); ("Q",("x30",144))],
   [6287; 6288; 6290; 6292; 6293; 6295; 6296; 6298; 6300; 6301; 6303; 6304;
   6306; 6308; 6309; 6311; 6312; 6314; 6316; 6317; 6319; 6320; 6322; 6324;
   6325; 6327; 6328; 6330; 6332; 6333; 6335; 6337; 6338; 6340; 6341; 6343;
   6345; 6346; 6348; 6349; 6351; 6353; 6354; 6356; 6357; 6359; 6361; 6362;
   6364; 6365; 6367; 6369; 6370; 6372; 6373; 6375; 6377; 6378; 6380; 6381;
   6383; 6385; 6386; 6388; 6390; 6391; 6393; 6394; 6396; 6398; 6399; 6401;
   6402; 6404; 6406; 6407; 6409; 6410; 6412; 6414; 6415; 6417; 6418; 6420;
   6422; 6423; 6425; 6426; 6428; 6430; 6431; 6433; 6434; 6436; 6438; 6439;
   6441; 6443; 6444; 6446; 6447; 6449; 6451; 6452; 6454; 6455; 6457; 6459;
   6460; 6462; 6463; 6465; 6467; 6468; 6470; 6471; 6473; 6475; 6476; 6478;
   6479; 6481; 6483; 6484; 6486; 6487; 6489; 6491; 6492; 6494; 6496; 6497;
   6499; 6500; 6502; 6504; 6505; 6507; 6508; 6510; 6512; 6513; 6514; 6515;
   6517; 6519; 6520; 6522; 6523; 6525; 6527; 6528; 6530; 6531; 6533; 6535;
   6536; 6538; 6540; 6541; 6543; 6544; 6546; 6548; 6549; 6551],
   (p384_comb4_body "sqr"));
  (23, "G", "sqr", "0", ["W2"], ["W"], [("W2",("x28",96)); ("W",("sp",192))],
   [6552; 6554; 6556; 6557; 6559; 6560; 6562; 6564; 6565; 6567; 6568; 6570;
   6572; 6573; 6575; 6577; 6578; 6580; 6581; 6583; 6585; 6586; 6588; 6589;
   6591; 6593; 6594; 6596; 6597; 6599; 6601; 6602; 6604; 6605; 6607; 6609;
   6610; 6612; 6614; 6615; 6617; 6618; 6620; 6622; 6623; 6625; 6626; 6628;
   6630; 6631; 6633; 6634; 6636; 6638; 6639; 6641; 6642; 6644; 6646; 6647;
   6649; 6651; 6652; 6654; 6655; 6657; 6659; 6660; 6662; 6663; 6665; 6667;
   6668; 6670; 6671; 6673; 6675; 6676; 6678; 6679; 6681; 6683; 6684; 6686;
   6688; 6689; 6691; 6692; 6694; 6696; 6697; 6699; 6700; 6702; 6704; 6705;
   6707; 6708; 6710; 6712; 6713; 6715; 6716; 6718; 6720; 6721; 6723; 6725;
   6726; 6728; 6729; 6731; 6733; 6734; 6736; 6737; 6739; 6741; 6742; 6744;
   6745; 6747; 6749; 6750; 6752; 6753; 6755; 6757; 6758; 6760; 6762; 6763;
   6765; 6766; 6768; 6770; 6771; 6773; 6774; 6776; 6778; 6779; 6781; 6782;
   6784; 6786; 6787; 6789; 6790; 6792; 6794; 6795; 6797; 6799; 6800; 6802;
   6803; 6805; 6807; 6808; 6810; 6811; 6813; 6815; 6816; 6818],
   (p384_comb4_body "sqr"));
  (24, "G", "half", "0", ["f0"], ["Q2"], [("f0",("x28",240));
   ("Q2",("x30",0))], [6819; 6821; 6823; 6824; 6826; 6827; 6829; 6830; 6832;
   6833; 6835; 6836; 6838; 6840; 6841; 6843; 6844; 6846; 6847; 6849; 6850;
   6852; 6854; 6855], (p384_comb4_body "half"));
  (25, "G", "add", "0", ["sU"], ["xU"; "xV"], [("sU",("x28",288));
   ("xU",("sp",0)); ("xV",("sp",96))], (p384_comb4_runs [5162,1; 5164,2;
   5167,2; 5170,3; 5174,2; 5177,2; 5180,2; 5183,3; 5187,2; 5190,2; 5193,3;
   5197,2; 5200,2; 5203,3; 5207,2; 5210,2; 5213,2; 5216,1]), (p384_comb4_body
   "add"));
  (26, "G", "mul", "0", ["tR1"], ["sU"; "f0"], [("tR1",("x28",384));
   ("sU",("x28",288)); ("f0",("x28",240))], [7140; 7142; 7143; 7145; 7147;
   7148; 7150; 7151; 7153; 7155; 7156; 7158; 7160; 7161; 7163; 7164; 7166;
   7168; 7169; 7171; 7173; 7174; 7176; 7177; 7179; 7181; 7182; 7184; 7186;
   7187; 7189; 7190; 7192; 7194; 7195; 7197; 7199; 7200; 7202; 7203; 7205;
   7207; 7208; 7210; 7212; 7213; 7215; 7216; 7218; 7220; 7221; 7223; 7225;
   7226; 7228; 7229; 7231; 7233; 7234; 7236; 7238; 7239; 7241; 7242; 7244;
   7246; 7247; 7249; 7251; 7252; 7254; 7255; 7257; 7259; 7260; 7262; 7264;
   7265; 7267; 7268; 7270; 7272; 7273; 7275; 7277; 7278; 7280; 7281; 7283;
   7285; 7286; 7288; 7289; 7291; 7293; 7294; 7296; 7298; 7299; 7301; 7302;
   7304; 7306; 7307; 7309; 7311; 7312; 7314; 7315; 7317; 7319; 7320; 7322;
   7324; 7325; 7327; 7328; 7330; 7332; 7333; 7335; 7337; 7338; 7340; 7341;
   7343; 7345; 7346; 7348; 7350; 7351; 7353; 7354; 7356; 7358; 7359; 7361;
   7363; 7364; 7366; 7367; 7369; 7371; 7372; 7374; 7376; 7377; 7379; 7380;
   7382; 7384; 7385; 7387; 7389; 7390; 7392; 7393; 7395; 7397; 7398; 7400;
   7402; 7403; 7405; 7406; 7408; 7410; 7411; 7413; 7415; 7416; 7418; 7419;
   7421; 7423; 7424; 7426; 7428; 7429; 7431; 7432; 7434; 7436; 7437; 7439;
   7441; 7442; 7444; 7445; 7447; 7449; 7450; 7452; 7454; 7455; 7457; 7458;
   7460; 7462; 7463; 7465; 7467; 7468; 7470; 7471; 7473; 7475; 7476; 7478;
   7480; 7481; 7483; 7484; 7485; 7487; 7488; 7490; 7492; 7493; 7495],
   (p384_comb4_body "mul"));
  (27, "G", "mul", "0", ["W3"], ["W"; "W2"], [("W3",("x28",144));
   ("W",("sp",192)); ("W2",("x28",96))], [7535; 7537; 7538; 7540; 7542; 7543;
   7545; 7546; 7548; 7550; 7551; 7553; 7555; 7556; 7558; 7559; 7561; 7563;
   7564; 7566; 7568; 7569; 7571; 7572; 7574; 7576; 7577; 7579; 7581; 7582;
   7584; 7585; 7587; 7589; 7590; 7592; 7594; 7595; 7597; 7598; 7600; 7602;
   7603; 7605; 7607; 7608; 7610; 7611; 7613; 7615; 7616; 7618; 7620; 7621;
   7623; 7624; 7626; 7628; 7629; 7631; 7633; 7634; 7636; 7637; 7639; 7641;
   7642; 7644; 7646; 7647; 7649; 7650; 7652; 7654; 7655; 7657; 7659; 7660;
   7662; 7663; 7665; 7667; 7668; 7670; 7672; 7673; 7675; 7676; 7678; 7680;
   7681; 7683; 7685; 7686; 7688; 7689; 7691; 7693; 7694; 7696; 7698; 7699;
   7701; 7702; 7704; 7706; 7707; 7709; 7711; 7712; 7714; 7715; 7717; 7719;
   7720; 7722; 7724; 7725; 7727; 7728; 7730; 7732; 7733; 7735; 7737; 7738;
   7740; 7741; 7743; 7745; 7746; 7748; 7750; 7751; 7753; 7754; 7756; 7758;
   7759; 7761; 7763; 7764; 7766; 7767; 7769; 7771; 7772; 7774; 7776; 7777;
   7779; 7780; 7782; 7784; 7785; 7787; 7789; 7790; 7792; 7793; 7795; 7797;
   7798; 7800; 7802; 7803; 7805; 7806; 7808; 7810; 7811; 7813; 7815; 7816;
   7818; 7819; 7821; 7823; 7824; 7826; 7828; 7829; 7831; 7832; 7834; 7836;
   7837; 7839; 7841; 7842; 7844; 7845; 7847; 7849; 7850; 7852; 7854; 7855;
   7857; 7858; 7860; 7862; 7863; 7865; 7867; 7868; 7870; 7871; 7873; 7875;
   7876; 7878; 7880; 7881; 7883; 7884; 7886; 7888; 7889; 7891],
   (p384_comb4_body "mul"));
  (28, "G", "add", "0", ["x01"], ["x0"; "x1"], [("x01",("sp",336));
   ("x0",("x26",0)); ("x1",("x26",48))], (p384_comb4_runs [728,3; 732,2; 735,2;
   738,3; 742,2; 745,2; 748,3; 752,2; 755,2; 758,2; 761,3; 765,2; 768,2; 771,3;
   775,2; 778,2; 781,1]), (p384_comb4_body "add"));
  (29, "N", "nmul2", "0", ["PB_tA"], ["x01"; "W2"; "x23"; "W2"],
   [("PB_tA",("sp",1440)); ("x01",("sp",336)); ("W2",("x28",96));
   ("x23",("sp",384))], [7486; 7489; 7491; 7494; 7497; 7500; 7503; 7507; 7510;
   7513; 7517; 7520; 7523; 7527; 7530; 7533; 7536; 7539; 7541; 7544; 7547;
   7549; 7552; 7554; 7557; 7560; 7562; 7565; 7567; 7570; 7573; 7575; 7578;
   7580; 7583; 7586; 7588; 7591; 7593; 7596; 7599; 7601; 7604; 7606; 7609;
   7612; 7614; 7617; 7619; 7622; 7625; 7627; 7630; 7632; 7635; 7638; 7640;
   7643; 7645; 7648; 7651; 7653; 7656; 7658; 7661; 7664; 7666; 7669; 7671;
   7674; 7677; 7679; 7682; 7684; 7687; 7690; 7692; 7695; 7697; 7700; 7703;
   7705; 7708; 7710; 7713; 7716; 7718; 7721; 7723; 7726; 7729; 7731; 7734;
   7736; 7739; 7742; 7744; 7747; 7749; 7752; 7755; 7757; 7760; 7762; 7765;
   7768; 7770; 7773; 7775; 7778; 7781; 7783; 7786; 7788; 7791; 7794; 7796;
   7799; 7801; 7804; 7807; 7809; 7812; 7814; 7817; 7820; 7822; 7825; 7827;
   7830; 7833; 7835; 7838; 7840; 7843; 7846; 7848; 7851; 7853; 7856; 7859;
   7861; 7864; 7866; 7869; 7872; 7874; 7877; 7879; 7882; 7885; 7887; 7890;
   7892; 7895; 7898; 7901; 7904; 7907; 7910; 7913; 7916; 7919; 7921; 7924;
   7927; 7930; 7933; 7936; 7939; 7942; 7945; 7947; 7950; 7953; 7956; 7959;
   7962; 7965; 7968; 7971; 7974; 7976; 7979; 7982; 7985; 7988; 7991; 7994;
   7997; 8000; 8002; 8005; 8008; 8011; 8014; 8017; 8020; 8023; 8026; 8029;
   8031; 8034; 8037; 8040; 8043; 8046; 8049; 8052; 8055; 8058; 8060; 8063;
   8066; 8069; 8072; 8075; 8078; 8081; 8084; 8086; 8089; 8092; 8095; 8098;
   8101; 8104; 8107; 8110; 8113; 8115; 8118; 8121; 8124; 8127; 8130; 8133;
   8136; 8139; 8141; 8144; 8147; 8150; 8153; 8156; 8159; 8162; 8165; 8168;
   8170; 8173; 8176; 8178; 8181; 8183; 8186; 8189; 8191; 8194; 8196; 8199;
   8202; 8204; 8207; 8209; 8212; 8215; 8217; 8220; 8222; 8225; 8228; 8230;
   8233; 8235; 8238; 8241; 8243; 8246; 8248; 8251; 8254; 8256; 8259; 8261;
   8264; 8267; 8269; 8272; 8274; 8277; 8280; 8282; 8285; 8287; 8290; 8293;
   8295; 8298; 8300; 8303; 8306; 8308; 8311; 8313; 8316; 8319; 8321; 8324;
   8326; 8329; 8332; 8334; 8337; 8339; 8342; 8345; 8347; 8350; 8352; 8355;
   8358; 8360; 8363; 8365; 8368; 8371; 8373; 8376; 8378; 8381; 8384; 8386;
   8389; 8391; 8394; 8397; 8399; 8402; 8404; 8407; 8410; 8412; 8415; 8417;
   8420; 8423; 8425; 8428; 8430; 8433; 8436; 8438; 8441; 8443; 8446; 8449;
   8451; 8454; 8456], []);
  (30, "G", "red12", "0", ["tA"], ["PB_tA"], [("tA",("sp",288));
   ("PB_tA",("sp",1440))], [8884; 8886; 8887; 8889; 8890; 8892; 8893; 8895;
   8896; 8898; 8899; 8901; 8902; 8904; 8905; 8907; 8908; 8910; 8912; 8913;
   8915; 8916; 8918; 8919; 8921; 8922; 8924; 8925; 8927; 8928; 8930; 8931;
   8933; 8934; 8936; 8937; 8939; 8941; 8942; 8944; 8945; 8947; 8948; 8950;
   8951; 8953; 8954; 8956; 8957; 8959; 8960; 8962; 8963; 8965; 8966; 8968;
   8970; 8971; 8973; 8974; 8976; 8977; 8979; 8980; 8982; 8983; 8985; 8986;
   8988; 8989; 8991; 8992; 8994; 8996; 8997; 8999; 9000; 9002; 9003; 9005;
   9006; 9008; 9009; 9011; 9012; 9014; 9015; 9017; 9018; 9020; 9021],
   (p384_comb4_body "red12"));
  (31, "G", "red12", "1", ["tB"], ["PB_tA"], [("tB",("x28",96));
   ("PB_tA",("sp",1440))], [9290; 9291; 9293; 9294; 9296; 9297; 9299; 9300;
   9302; 9303; 9305; 9307; 9308; 9310; 9311; 9313; 9314; 9316; 9317; 9319;
   9320; 9322; 9323; 9325; 9326; 9328; 9329; 9331; 9333; 9334; 9336; 9337;
   9339; 9340; 9342; 9343; 9345; 9346; 9348; 9349; 9351; 9352; 9354; 9355;
   9357; 9358; 9360; 9362; 9363; 9365; 9366; 9368; 9369; 9371; 9372; 9374;
   9375; 9377; 9378; 9380; 9381; 9383; 9384; 9386; 9387; 9389; 9391; 9392;
   9394; 9395; 9397; 9398; 9400; 9401; 9403; 9404; 9406; 9407; 9409; 9410;
   9412; 9413; 9415; 9416; 9418; 9420; 9421; 9423; 9424; 9426; 9427],
   (p384_comb4_body "red12"));
  (32, "G", "add", "0", ["x23"], ["x2"; "x3"], [("x23",("sp",384));
   ("x2",("x26",96)); ("x3",("x26",144))], (p384_comb4_runs [859,1; 861,2;
   864,3; 868,2; 871,2; 874,3; 878,2; 881,2; 884,2; 887,3; 891,2; 894,2; 897,3;
   901,4; 906,3; 910,2]), (p384_comb4_body "add"));
  (33, "G", "sqr", "0", ["mA2"], ["mA"], [("mA2",("sp",336));
   ("mA",("x30",96))], [9023; 9025; 9026; 9028; 9029; 9031; 9033; 9034; 9036;
   9037; 9039; 9041; 9042; 9044; 9045; 9047; 9049; 9050; 9052; 9054; 9055;
   9057; 9058; 9060; 9062; 9063; 9065; 9066; 9068; 9070; 9071; 9073; 9074;
   9076; 9078; 9079; 9081; 9082; 9084; 9086; 9087; 9089; 9090; 9092; 9094;
   9095; 9097; 9099; 9100; 9102; 9103; 9105; 9107; 9108; 9110; 9111; 9113;
   9115; 9116; 9118; 9119; 9121; 9123; 9124; 9126; 9127; 9129; 9131; 9132;
   9134; 9135; 9137; 9139; 9140; 9142; 9144; 9145; 9147; 9148; 9150; 9152;
   9153; 9155; 9156; 9158; 9160; 9161; 9163; 9164; 9166; 9168; 9169; 9171;
   9172; 9174; 9176; 9177; 9179; 9180; 9182; 9184; 9185; 9187; 9189; 9190;
   9192; 9193; 9195; 9197; 9198; 9200; 9201; 9203; 9205; 9206; 9208; 9209;
   9211; 9213; 9214; 9216; 9217; 9219; 9221; 9222; 9224; 9225; 9227; 9229;
   9230; 9232; 9234; 9235; 9237; 9238; 9240; 9242; 9243; 9245; 9246; 9248;
   9250; 9251; 9253; 9254; 9256; 9258; 9259; 9261; 9262; 9264; 9266; 9267;
   9269; 9270; 9272; 9274; 9275; 9277; 9279; 9280; 9282; 9283; 9285; 9287;
   9288], (p384_comb4_body "sqr"));
  (34, "G", "sub", "0", ["xA0"], ["mA2"; "tA"], [("xA0",("sp",384));
   ("mA2",("sp",336)); ("tA",("sp",288))], (p384_comb4_runs [9429,2; 9432,3;
   9436,2; 9439,2; 9442,3; 9446,2; 9449,2; 9452,3; 9456,2; 9459,2; 9462,3;
   9466,1]), (p384_comb4_body "sub"));
  (35, "G", "sub", "0", ["xA"], ["xA0"; "tA"], [("xA",("x30",0));
   ("xA0",("sp",384)); ("tA",("sp",288))], (p384_comb4_runs [9513,27]),
   (p384_comb4_body "sub"));
  (36, "G", "sqr", "0", ["mB2"], ["mB"], [("mB2",("sp",288));
   ("mB",("x30",240))], [1; 2; 4; 5; 7; 9; 10; 12; 13; 15; 17; 18; 20; 21; 23;
   25; 26; 28; 29; 31; 33; 34; 36; 37; 39; 41; 42; 44; 46; 47; 49; 50; 52; 54;
   55; 57; 58; 60; 62; 63; 65; 66; 68; 70; 71; 73; 74; 76; 78; 79; 81; 83; 84;
   86; 87; 89; 91; 92; 94; 95; 97; 99; 100; 102; 103; 105; 107; 108; 110; 111;
   113; 115; 116; 118; 120; 121; 123; 124; 126; 128; 129; 131; 132; 134; 136;
   137; 139; 140; 142; 144; 145; 147; 148; 150; 152; 153; 155; 157; 158; 160;
   161; 163; 165; 166; 168; 169; 171; 173; 174; 176; 177; 179; 181; 182; 184;
   185; 187; 189; 190; 192; 194; 195; 197; 198; 200; 202; 203; 205; 206; 208;
   210; 211; 213; 214; 216; 218; 219; 221; 222; 224; 226; 227; 229; 231; 232;
   234; 235; 237; 239; 240; 242; 243; 245; 247; 248; 250; 251; 253; 255; 256;
   258; 259; 261; 263; 264; 266], (p384_comb4_body "sqr"));
  (37, "G", "sub", "0", ["xB0"], ["mB2"; "tB"], [("xB0",("sp",384));
   ("mB2",("sp",288)); ("tB",("x28",96))], (p384_comb4_runs [535,3; 539,2;
   542,2; 545,3; 549,2; 552,2; 555,3; 559,2; 562,2; 565,3; 569,2; 572,1]),
   (p384_comb4_body "sub"));
  (38, "G", "sub", "0", ["xB"], ["xB0"; "tB"], [("xB",("x28",0));
   ("xB0",("sp",384)); ("tB",("x28",96))], (p384_comb4_runs [650,1; 652,2;
   655,3; 659,2; 662,2; 665,3; 669,2; 672,2; 675,3; 679,2; 682,2; 685,3]),
   (p384_comb4_body "sub"));
  (39, "G", "sub", "0", ["xAt"], ["xA"; "tA"], [("xAt",("x30",144));
   ("xA",("x30",0)); ("tA",("sp",288))], (p384_comb4_runs [9540,27]),
   (p384_comb4_body "sub"));
  (40, "N", "nph1", "mul", ["CB_yA"], ["sA"; "W3"; "sB"; "W3"],
   [("CB_yA",("sp",8688)); ("sA",("x28",432)); ("W3",("x28",144));
   ("sB",("x28",336))], [3; 6; 8; 11; 14; 16; 19; 22; 24; 27; 30; 32; 35; 38;
   40; 43; 45; 48; 51; 53; 56; 59; 61; 64; 67; 69; 72; 75; 77; 80; 82; 85; 88;
   90; 93; 96; 98; 101; 104; 106; 109; 112; 114; 117; 119; 122; 125; 127; 130;
   133; 135; 138; 141; 143; 146; 149; 151; 154; 156; 159; 162; 164; 167; 170;
   172; 175; 178; 180; 183; 186; 188; 191; 193; 196; 199; 201; 204; 207; 209;
   212; 215; 217; 220; 223; 225; 228; 230; 233; 236; 238; 241; 244; 246; 249;
   252; 254; 257; 260; 262; 265; 267; 270; 273; 275; 278; 281; 283; 286; 289;
   291; 294; 297; 299; 302; 304; 307; 310; 312; 315; 318; 320; 323; 326; 328;
   331; 334; 336; 339; 341; 344; 347; 349; 352; 355; 357; 360; 363; 365; 368;
   371; 373; 376; 378; 381; 384; 386; 389; 392; 394; 397; 400; 402; 405; 408;
   410; 413; 415; 418; 421; 423; 426; 429; 431; 434; 437; 439; 442; 445; 447;
   450; 452; 455; 458; 460; 463; 466; 468; 471; 474; 476; 479; 482; 484; 487;
   489; 492; 495; 497; 500; 503; 505; 508; 511; 513; 516; 519; 521; 524; 527;
   529; 532; 534; 538; 541; 544; 548; 551; 554; 558; 561; 564; 568; 571; 574;
   578; 581; 584; 588; 591; 594; 598; 601; 604; 608; 611; 614; 618; 621; 624;
   628; 631; 634; 638; 641; 644; 648; 651; 654; 658; 661; 664; 668; 671; 674;
   678; 681; 684; 688; 691; 694; 698; 701; 704; 708; 711; 714; 718; 721; 724;
   727; 731; 734; 737; 741; 744; 747; 751; 754; 757; 760; 764; 767; 770; 774;
   777; 780; 784; 787; 790; 793; 797; 800; 803; 807; 810; 813; 817; 820; 823;
   827; 830; 833; 837; 840; 843; 847; 850; 853; 857; 860; 863; 867; 870; 873;
   877; 880; 883; 886; 890; 893; 896; 900], []);
  (41, "N", "nph2", "mul", ["PB_yA"], ["CB_yA"; "mA"; "xAt"; "mB"; "xBt"],
   [("PB_yA",("sp",1440)); ("CB_yA",("sp",8688)); ("mA",("x30",96));
   ("xAt",("x30",144)); ("mB",("x30",240)); ("xBt",("x28",48))], [905; 909;
   912; 915; 918; 922; 925; 928; 932; 935; 939; 942; 945; 949; 952; 955; 959;
   962; 965; 969; 972; 975; 979; 982; 985; 989; 992; 995; 999; 1002; 1005;
   1009; 1012; 1015; 1019; 1022; 1025; 1029; 1032; 1035; 1038; 1041; 1045;
   1048; 1051; 1054; 1057; 1060; 1064; 1067; 1070; 1073; 1076; 1080; 1082;
   1085; 1088; 1090; 1093; 1095; 1098; 1101; 1103; 1106; 1108; 1111; 1114;
   1116; 1119; 1122; 1124; 1127; 1129; 1132; 1135; 1137; 1140; 1142; 1145;
   1148; 1150; 1153; 1155; 1158; 1161; 1163; 1166; 1168; 1171; 1174; 1176;
   1179; 1182; 1184; 1187; 1189; 1192; 1195; 1197; 1200; 1202; 1205; 1208;
   1210; 1213; 1215; 1218; 1221; 1223; 1226; 1228; 1231; 1234; 1236; 1239;
   1241; 1244; 1247; 1249; 1252; 1255; 1257; 1260; 1262; 1265; 1268; 1270;
   1273; 1275; 1278; 1281; 1283; 1286; 1288; 1291; 1294; 1296; 1299; 1301;
   1304; 1307; 1309; 1312; 1314; 1317; 1320; 1322; 1325; 1328; 1330; 1333;
   1335; 1338; 1341; 1343; 1346; 1348; 1351; 1354; 1356; 1359; 1361; 1364;
   1367; 1369; 1372; 1374; 1377; 1380; 1382; 1385; 1387; 1390; 1393; 1395;
   1398; 1401; 1403; 1406; 1408; 1411; 1414; 1416; 1419; 1421; 1424; 1427;
   1429; 1432; 1434; 1437; 1440; 1443; 1446; 1450; 1453; 1456; 1459; 1462;
   1465; 1469; 1472; 1475; 1478; 1481; 1485; 1488; 1491; 1494; 1498; 1501;
   1504; 1508; 1511; 1514; 1518; 1521; 1524; 1528; 1531; 1533; 1536; 1539;
   1541; 1544; 1546; 1549; 1552; 1554; 1557; 1560; 1562; 1565; 1568; 1570;
   1573; 1576; 1578; 1581; 1584; 1586; 1589; 1592; 1594; 1597; 1599; 1602;
   1605; 1607; 1610; 1613; 1615; 1618; 1621; 1623; 1626; 1629; 1631; 1634;
   1637; 1639; 1642; 1645; 1647; 1650; 1652; 1655; 1658; 1660; 1663; 1666;
   1668; 1671; 1674; 1676; 1679; 1682; 1684; 1687; 1690; 1692; 1695; 1698;
   1700; 1703; 1705; 1708; 1711; 1713; 1716; 1719; 1721; 1724; 1727; 1729;
   1732; 1735; 1737; 1740; 1743; 1745; 1748; 1751; 1753; 1756; 1758; 1761;
   1764; 1766; 1769; 1772; 1774; 1777; 1780; 1782; 1785; 1788; 1790; 1793;
   1796; 1798; 1801; 1804; 1806; 1809; 1812; 1814; 1817; 1820; 1823; 1825;
   1828; 1831; 1833; 1836; 1839; 1841; 1844; 1847; 1849; 1852; 1855; 1858;
   1860; 1863; 1866; 1868; 1871; 1874; 1876; 1879; 1882; 1885; 1887; 1890;
   1893; 1895; 1898; 1901; 1903; 1906; 1909; 1911; 1914; 1917; 1920; 1922;
   1925; 1928; 1930; 1933; 1936; 1938; 1941; 1944; 1946; 1949; 1952; 1955;
   1957; 1960; 1963; 1965; 1968; 1971; 1973; 1976; 1979; 1982; 1984; 1987;
   1990; 1992; 1995; 1998; 2000; 2003; 2006; 2008; 2011; 2014; 2017; 2019;
   2022; 2025; 2027; 2030; 2033], []);
  (42, "G", "red13", "0", ["yA"], ["PB_yA"], [("yA",("x28",48));
   ("PB_yA",("sp",1440))], [2444; 2445; 2447; 2448; 2450; 2452; 2453; 2455;
   2456; 2458; 2459; 2461; 2462; 2464; 2465; 2467; 2468; 2470; 2472; 2473;
   2475; 2476; 2478; 2479; 2481; 2482; 2484; 2485; 2487; 2489; 2490; 2492;
   2493; 2495; 2496; 2498; 2499; 2501; 2502; 2504; 2505; 2507; 2509; 2510;
   2512; 2513; 2515; 2516; 2518; 2519; 2521; 2522; 2524; 2525; 2527; 2529;
   2530; 2532; 2533; 2535; 2536; 2538; 2539; 2541; 2542; 2544; 2545; 2547;
   2549; 2550; 2552; 2553; 2555; 2556; 2558; 2559; 2561; 2562; 2564; 2566;
   2567; 2569; 2570; 2572; 2573; 2575; 2576; 2578; 2579; 2581; 2582; 2584],
   (p384_comb4_body "red13"));
  (43, "G", "red13", "1", ["yB"], ["PB_yA"], [("yB",("x28",240));
   ("PB_yA",("sp",1440))], [2586; 2587; 2589; 2590; 2592; 2593; 2595; 2596;
   2598; 2599; 2601; 2602; 2604; 2606; 2607; 2609; 2610; 2612; 2613; 2615;
   2616; 2618; 2619; 2621; 2622; 2624; 2626; 2627; 2629; 2630; 2632; 2633;
   2635; 2636; 2638; 2639; 2641; 2643; 2644; 2646; 2647; 2649; 2650; 2652;
   2653; 2655; 2656; 2658; 2659; 2661; 2663; 2664; 2666; 2667; 2669; 2670;
   2672; 2673; 2675; 2676; 2678; 2679; 2681; 2683; 2684; 2686; 2687; 2689;
   2690; 2692; 2693; 2695; 2696; 2698; 2699; 2701; 2703; 2704; 2706; 2707;
   2709; 2710; 2712; 2713; 2715; 2716; 2718; 2720; 2721; 2723; 2724; 2726],
   (p384_comb4_body "red13"));
  (44, "G", "sub", "0", ["xBt"], ["xB"; "tB"], [("xBt",("x28",48));
   ("xB",("x28",0)); ("tB",("x28",96))], (p384_comb4_runs [782,2; 785,2; 788,2;
   791,2; 794,3; 798,2; 801,2; 804,3; 808,2; 811,2; 814,3; 818,2]),
   (p384_comb4_body "sub"));
  (45, "G", "sqr", "0", ["mR2"], ["mR"], [("mR2",("sp",336));
   ("mR",("x30",48))], [268; 269; 271; 272; 274; 276; 277; 279; 280; 282; 284;
   285; 287; 288; 290; 292; 293; 295; 296; 298; 300; 301; 303; 305; 306; 308;
   309; 311; 313; 314; 316; 317; 319; 321; 322; 324; 325; 327; 329; 330; 332;
   333; 335; 337; 338; 340; 342; 343; 345; 346; 348; 350; 351; 353; 354; 356;
   358; 359; 361; 362; 364; 366; 367; 369; 370; 372; 374; 375; 377; 379; 380;
   382; 383; 385; 387; 388; 390; 391; 393; 395; 396; 398; 399; 401; 403; 404;
   406; 407; 409; 411; 412; 414; 416; 417; 419; 420; 422; 424; 425; 427; 428;
   430; 432; 433; 435; 436; 438; 440; 441; 443; 444; 446; 448; 449; 451; 453;
   454; 456; 457; 459; 461; 462; 464; 465; 467; 469; 470; 472; 473; 475; 477;
   478; 480; 481; 483; 485; 486; 488; 490; 491; 493; 494; 496; 498; 499; 501;
   502; 504; 506; 507; 509; 510; 512; 514; 515; 517; 518; 520; 522; 523; 525;
   526; 528; 530; 531; 533], (p384_comb4_body "sqr"));
  (46, "G", "sub", "0", ["xR0"], ["mR2"; "tR1"], [("xR0",("sp",384));
   ("mR2",("sp",336)); ("tR1",("x28",384))], (p384_comb4_runs [689,2; 692,2;
   695,3; 699,2; 702,2; 705,3; 709,2; 712,2; 715,3; 719,2; 722,2; 725,2]),
   (p384_comb4_body "sub"));
  (47, "G", "sub", "0", ["xR"], ["xR0"; "tR1"], [("xR",("x28",96));
   ("xR0",("sp",384)); ("tR1",("x28",384))], (p384_comb4_runs [821,2; 824,3;
   828,2; 831,2; 834,3; 838,2; 841,2; 844,3; 848,2; 851,2; 854,3; 858,1]),
   (p384_comb4_body "sub"));
  (48, "G", "add", "0", ["sY"], ["yU"; "yV"], [("sY",("x30",192));
   ("yU",("sp",48)); ("yV",("sp",144))], (p384_comb4_runs [9467,1; 9469,2;
   9472,3; 9476,2; 9479,2; 9482,3; 9486,2; 9489,2; 9492,21]), (p384_comb4_body
   "add"));
  (49, "G", "sub", "0", ["xRt"], ["xR"; "tR1"], [("xRt",("x28",240));
   ("xR",("x28",96)); ("tR1",("x28",384))], (p384_comb4_runs [990,2; 993,2;
   996,3; 1000,2; 1003,2; 1006,3; 1010,2; 1013,2; 1016,3; 1020,2; 1023,2;
   1026,2]), (p384_comb4_body "sub"));
  (50, "G", "gdot", "0", ["yR"], ["mR"; "xRt"; "f1"; "sY"], [("yR",("x30",0));
   ("mR",("x30",48)); ("xRt",("x28",240)); ("f1",("x30",288));
   ("sY",("x30",192))], [1795; 1797; 1799; 1800; 1802; 1803; 1805; 1807; 1808;
   1810; 1811; 1813; 1815; 1816; 1818; 1819; 1821; 1822; 1824; 1826; 1827;
   1829; 1830; 1832; 1834; 1835; 1837; 1838; 1840; 1842; 1843; 1845; 1846;
   1848; 1850; 1851; 1853; 1854; 1856; 1857; 1859; 1861; 1862; 1864; 1865;
   1867; 1869; 1870; 1872; 1873; 1875; 1877; 1878; 1880; 1881; 1883; 1884;
   1886; 1888; 1889; 1891; 1892; 1894; 1896; 1897; 1899; 1900; 1902; 1904;
   1905; 1907; 1908; 1910; 1912; 1913; 1915; 1916; 1918; 1919; 1921; 1923;
   1924; 1926; 1927; 1929; 1931; 1932; 1934; 1935; 1937; 1939; 1940; 1942;
   1943; 1945; 1947; 1948; 1950; 1951; 1953; 1954; 1956; 1958; 1959; 1961;
   1962; 1964; 1966; 1967; 1969; 1970; 1972; 1974; 1975; 1977; 1978; 1980;
   1981; 1983; 1985; 1986; 1988; 1989; 1991; 1993; 1994; 1996; 1997; 1999;
   2001; 2002; 2004; 2005; 2007; 2009; 2010; 2012; 2013; 2015; 2016; 2018;
   2020; 2021; 2023; 2024; 2026; 2028; 2029; 2031; 2032; 2034; 2035; 2036;
   2038; 2039; 2041; 2043; 2044; 2046; 2047; 2049; 2050; 2052; 2054; 2055;
   2057; 2058; 2060; 2062; 2063; 2065; 2066; 2068; 2070; 2071; 2073; 2074;
   2076; 2078; 2079; 2081; 2082; 2084; 2086; 2087; 2089; 2090; 2092; 2093;
   2095; 2097; 2098; 2100; 2101; 2103; 2105; 2106; 2108; 2109; 2111; 2113;
   2114; 2116; 2117; 2119; 2121; 2122; 2124; 2125; 2127; 2129; 2130; 2132;
   2133; 2135; 2136; 2138; 2140; 2141; 2143; 2144; 2146; 2148; 2149; 2151;
   2152; 2154; 2156; 2157; 2159; 2160; 2162; 2164; 2165; 2167; 2168; 2170;
   2172; 2173; 2175; 2176; 2178; 2179; 2181; 2183; 2184; 2186; 2187; 2189;
   2191; 2192; 2194; 2195; 2197; 2199; 2200; 2202; 2203; 2205; 2207; 2208;
   2210; 2211; 2213; 2215; 2216; 2218; 2219; 2221; 2222; 2224; 2226; 2227;
   2229; 2230; 2232; 2234; 2235; 2237; 2238; 2240; 2242; 2243; 2245; 2246;
   2248; 2250; 2251; 2253; 2254; 2256; 2258; 2259; 2261; 2262; 2264; 2265;
   2267; 2269; 2270; 2272; 2273; 2275; 2277; 2278; 2280; 2281; 2283; 2285;
   2286; 2288; 2289; 2291; 2293; 2294; 2296; 2297; 2299; 2301; 2302; 2304;
   2305; 2307; 2308; 2310; 2312; 2313; 2315; 2316; 2318; 2320; 2321; 2323;
   2324; 2326; 2328; 2329; 2331; 2332; 2334; 2336; 2337; 2339; 2340; 2342;
   2344; 2345; 2347; 2348; 2350; 2351; 2353; 2355; 2356; 2358; 2359; 2361;
   2363; 2364; 2366; 2367; 2369; 2371; 2372; 2374; 2375; 2377; 2379; 2380;
   2382; 2383; 2385; 2387; 2388; 2390; 2391; 2393; 2394; 2396; 2398; 2399;
   2401; 2402; 2404; 2406; 2407; 2409; 2410; 2412; 2414; 2415; 2417; 2418;
   2420; 2422; 2423; 2425; 2426; 2428; 2430; 2431; 2433; 2434; 2436; 2437;
   2439; 2441; 2442], (p384_comb4_body "gdot"));
  (51, "G", "sub", "0", ["a"], ["xA"; "xR"], [("a",("x28",192));
   ("xA",("x30",0)); ("xR",("x28",96))], (p384_comb4_runs [951,1; 953,2; 956,3;
   960,2; 963,2; 966,3; 970,2; 973,2; 976,3; 980,2; 983,2; 986,3]),
   (p384_comb4_body "sub"));
  (52, "G", "sub", "0", ["b"], ["xB"; "xR"], [("b",("x28",144));
   ("xB",("x28",0)); ("xR",("x28",96))], (p384_comb4_runs [913,2; 916,2; 919,3;
   923,2; 926,2; 929,3; 933,2; 936,3; 940,2; 943,2; 946,3; 950,1]),
   (p384_comb4_body "sub"));
  (53, "G", "mul", "0", ["PP"], ["a"; "b"], [("PP",("x28",336));
   ("a",("x28",192)); ("b",("x28",144))], [1081; 1083; 1084; 1086; 1087; 1089;
   1091; 1092; 1094; 1096; 1097; 1099; 1100; 1102; 1104; 1105; 1107; 1109;
   1110; 1112; 1113; 1115; 1117; 1118; 1120; 1121; 1123; 1125; 1126; 1128;
   1130; 1131; 1133; 1134; 1136; 1138; 1139; 1141; 1143; 1144; 1146; 1147;
   1149; 1151; 1152; 1154; 1156; 1157; 1159; 1160; 1162; 1164; 1165; 1167;
   1169; 1170; 1172; 1173; 1175; 1177; 1178; 1180; 1181; 1183; 1185; 1186;
   1188; 1190; 1191; 1193; 1194; 1196; 1198; 1199; 1201; 1203; 1204; 1206;
   1207; 1209; 1211; 1212; 1214; 1216; 1217; 1219; 1220; 1222; 1224; 1225;
   1227; 1229; 1230; 1232; 1233; 1235; 1237; 1238; 1240; 1242; 1243; 1245;
   1246; 1248; 1250; 1251; 1253; 1254; 1256; 1258; 1259; 1261; 1263; 1264;
   1266; 1267; 1269; 1271; 1272; 1274; 1276; 1277; 1279; 1280; 1282; 1284;
   1285; 1287; 1289; 1290; 1292; 1293; 1295; 1297; 1298; 1300; 1302; 1303;
   1305; 1306; 1308; 1310; 1311; 1313; 1315; 1316; 1318; 1319; 1321; 1323;
   1324; 1326; 1327; 1329; 1331; 1332; 1334; 1336; 1337; 1339; 1340; 1342;
   1344; 1345; 1347; 1349; 1350; 1352; 1353; 1355; 1357; 1358; 1360; 1362;
   1363; 1365; 1366; 1368; 1370; 1371; 1373; 1375; 1376; 1378; 1379; 1381;
   1383; 1384; 1386; 1388; 1389; 1391; 1392; 1394; 1396; 1397; 1399; 1400;
   1402; 1404; 1405; 1407; 1409; 1410; 1412; 1413; 1415; 1417; 1418; 1420;
   1422; 1423; 1425; 1426; 1428; 1430; 1431; 1433; 1435; 1436],
   (p384_comb4_body "mul"));
  (54, "G", "sub", "0", ["dA"], ["yR"; "yA"], [("dA",("x30",48));
   ("yR",("x30",0)); ("yA",("x28",48))], (p384_comb4_runs [2727,1; 2729,3;
   2733,2; 2736,2; 2739,3; 2743,2; 2746,2; 2749,2; 2752,3; 2756,2; 2759,2;
   2762,3]), (p384_comb4_body "sub"));
  (55, "G", "mul", "0", ["mU"], ["dA"; "b"], [("mU",("x28",240));
   ("dA",("x30",48)); ("b",("x28",144))], [2843; 2845; 2846; 2848; 2849; 2851;
   2853; 2854; 2856; 2858; 2859; 2861; 2862; 2864; 2866; 2867; 2869; 2871;
   2872; 2874; 2875; 2877; 2879; 2880; 2882; 2884; 2885; 2887; 2888; 2890;
   2892; 2893; 2895; 2897; 2898; 2900; 2901; 2903; 2905; 2906; 2908; 2910;
   2911; 2913; 2914; 2916; 2918; 2919; 2921; 2923; 2924; 2926; 2927; 2929;
   2931; 2932; 2934; 2936; 2937; 2939; 2940; 2942; 2944; 2945; 2947; 2949;
   2950; 2952; 2953; 2955; 2957; 2958; 2960; 2962; 2963; 2965; 2966; 2968;
   2970; 2971; 2973; 2975; 2976; 2978; 2979; 2981; 2983; 2984; 2986; 2988;
   2989; 2991; 2992; 2994; 2996; 2997; 2999; 3001; 3002; 3004; 3005; 3007;
   3009; 3010; 3012; 3014; 3015; 3017; 3018; 3020; 3022; 3023; 3025; 3027;
   3028; 3030; 3031; 3033; 3035; 3036; 3037; 3039; 3040; 3042; 3043; 3045;
   3047; 3048; 3050; 3052; 3053; 3055; 3056; 3058; 3060; 3061; 3063; 3065;
   3066; 3068; 3069; 3071; 3073; 3074; 3076; 3078; 3079; 3081; 3082; 3084;
   3086; 3087; 3089; 3091; 3092; 3094; 3095; 3097; 3099; 3100; 3102; 3104;
   3105; 3107; 3108; 3110; 3112; 3113; 3115; 3117; 3118; 3120; 3121; 3123;
   3125; 3126; 3128; 3130; 3131; 3133; 3134; 3136; 3138; 3139; 3141; 3143;
   3144; 3146; 3147; 3149; 3151; 3152; 3154; 3156; 3157; 3159; 3160; 3162;
   3164; 3165; 3167; 3169; 3170; 3172; 3173; 3175; 3177; 3178; 3180; 3182;
   3183; 3185; 3186; 3188; 3190; 3191; 3193; 3195; 3196; 3198],
   (p384_comb4_body "mul"));
  (56, "G", "sub", "0", ["dB"], ["yR"; "yB"], [("dB",("x30",96));
   ("yR",("x30",0)); ("yB",("x28",240))], (p384_comb4_runs [2804,1; 2806,2;
   2809,2; 2812,3; 2816,2; 2819,2; 2822,3; 2826,2; 2829,2; 2832,3; 2836,2;
   2839,2; 2842,1]), (p384_comb4_body "sub"));
  (57, "G", "mul", "0", ["mV"], ["dB"; "a"], [("mV",("x28",96));
   ("dB",("x30",96)); ("a",("x28",192))], [3199; 3201; 3203; 3204; 3206; 3208;
   3209; 3211; 3212; 3214; 3216; 3217; 3219; 3221; 3222; 3224; 3225; 3227;
   3229; 3230; 3232; 3234; 3235; 3237; 3238; 3240; 3242; 3243; 3245; 3247;
   3248; 3250; 3251; 3253; 3255; 3256; 3258; 3260; 3261; 3263; 3264; 3266;
   3268; 3269; 3271; 3273; 3274; 3276; 3277; 3279; 3281; 3282; 3284; 3286;
   3287; 3289; 3290; 3292; 3294; 3295; 3297; 3299; 3300; 3302; 3303; 3305;
   3307; 3308; 3310; 3312; 3313; 3315; 3316; 3318; 3320; 3321; 3323; 3325;
   3326; 3328; 3329; 3331; 3333; 3334; 3336; 3338; 3339; 3341; 3342; 3344;
   3346; 3347; 3349; 3351; 3352; 3354; 3355; 3357; 3359; 3360; 3362; 3364;
   3365; 3367; 3368; 3370; 3372; 3373; 3375; 3377; 3378; 3380; 3381; 3383;
   3385; 3386; 3388; 3390; 3391; 3393; 3394; 3396; 3398; 3399; 3401; 3403;
   3404; 3406; 3407; 3409; 3411; 3412; 3414; 3416; 3417; 3419; 3420; 3422;
   3424; 3425; 3427; 3429; 3430; 3432; 3433; 3435; 3437; 3438; 3440; 3442;
   3443; 3445; 3446; 3448; 3450; 3451; 3453; 3455; 3456; 3458; 3459; 3461;
   3463; 3464; 3466; 3468; 3469; 3471; 3472; 3474; 3476; 3477; 3479; 3481;
   3482; 3484; 3485; 3487; 3489; 3490; 3492; 3494; 3495; 3497; 3498; 3500;
   3502; 3503; 3505; 3507; 3508; 3510; 3511; 3513; 3515; 3516; 3518; 3520;
   3521; 3523; 3524; 3526; 3528; 3529; 3531; 3533; 3534; 3536; 3537; 3539;
   3541; 3542; 3544; 3546; 3547; 3549; 3550; 3552; 3554; 3555],
   (p384_comb4_body "mul"));
  (58, "G", "sqr", "0", ["f1n"], ["PP"], [("f1n",("x28",432));
   ("PP",("x28",336))], [1529; 1530; 1532; 1534; 1535; 1537; 1538; 1540; 1542;
   1543; 1545; 1547; 1548; 1550; 1551; 1553; 1555; 1556; 1558; 1559; 1561;
   1563; 1564; 1566; 1567; 1569; 1571; 1572; 1574; 1575; 1577; 1579; 1580;
   1582; 1583; 1585; 1587; 1588; 1590; 1591; 1593; 1595; 1596; 1598; 1600;
   1601; 1603; 1604; 1606; 1608; 1609; 1611; 1612; 1614; 1616; 1617; 1619;
   1620; 1622; 1624; 1625; 1627; 1628; 1630; 1632; 1633; 1635; 1636; 1638;
   1640; 1641; 1643; 1644; 1646; 1648; 1649; 1651; 1653; 1654; 1656; 1657;
   1659; 1661; 1662; 1664; 1665; 1667; 1669; 1670; 1672; 1673; 1675; 1677;
   1678; 1680; 1681; 1683; 1685; 1686; 1688; 1689; 1691; 1693; 1694; 1696;
   1697; 1699; 1701; 1702; 1704; 1706; 1707; 1709; 1710; 1712; 1714; 1715;
   1717; 1718; 1720; 1722; 1723; 1725; 1726; 1728; 1730; 1731; 1733; 1734;
   1736; 1738; 1739; 1741; 1742; 1744; 1746; 1747; 1749; 1750; 1752; 1754;
   1755; 1757; 1759; 1760; 1762; 1763; 1765; 1767; 1768; 1770; 1771; 1773;
   1775; 1776; 1778; 1779; 1781; 1783; 1784; 1786; 1787; 1789; 1791; 1792;
   1794], (p384_comb4_body "sqr"));
  (59, "G", "nadd", "0", ["nAR"], ["xA"; "xR"], [("nAR",("x28",288));
   ("xA",("x30",0)); ("xR",("x28",96))], (p384_comb4_runs [1028,1; 1030,2;
   1033,2; 1036,2; 1039,2; 1042,3; 1046,2; 1049,2; 1052,2; 1055,2; 1058,2;
   1061,3; 1065,2; 1068,2; 1071,2; 1074,2; 1077,3]), (p384_comb4_body "nadd"));
  (60, "G", "nadd", "0", ["nBR"], ["xB"; "xR"], [("nBR",("x28",384));
   ("xB",("x28",0)); ("xR",("x28",96))], (p384_comb4_runs [1438,2; 1441,2;
   1444,2; 1447,3; 1451,2; 1454,2; 1457,2; 1460,2; 1463,2; 1466,3; 1470,2;
   1473,2; 1476,2; 1479,2; 1482,3; 1486,2; 1489,1]), (p384_comb4_body "nadd"));
  (61, "G", "mul", "0", ["W"], ["W"; "PP"], [("W",("sp",192));
   ("PP",("x28",336))], [4052; 4054; 4056; 4057; 4059; 4060; 4062; 4064; 4065;
   4067; 4069; 4070; 4072; 4073; 4075; 4077; 4078; 4080; 4082; 4083; 4085;
   4086; 4088; 4090; 4091; 4093; 4095; 4096; 4098; 4099; 4101; 4103; 4104;
   4106; 4108; 4109; 4111; 4112; 4114; 4116; 4117; 4119; 4121; 4122; 4124;
   4125; 4127; 4129; 4130; 4132; 4134; 4135; 4137; 4138; 4140; 4142; 4143;
   4145; 4147; 4148; 4150; 4151; 4153; 4155; 4156; 4158; 4160; 4161; 4163;
   4164; 4166; 4168; 4169; 4171; 4173; 4174; 4176; 4177; 4179; 4181; 4182;
   4184; 4186; 4187; 4189; 4190; 4192; 4194; 4195; 4197; 4199; 4200; 4202;
   4203; 4205; 4207; 4208; 4210; 4212; 4213; 4215; 4216; 4218; 4220; 4221;
   4223; 4225; 4226; 4228; 4229; 4231; 4233; 4234; 4236; 4238; 4239; 4241;
   4242; 4244; 4246; 4247; 4249; 4251; 4252; 4254; 4255; 4257; 4259; 4260;
   4262; 4264; 4265; 4267; 4268; 4270; 4272; 4273; 4275; 4277; 4278; 4280;
   4281; 4283; 4285; 4286; 4288; 4289; 4291; 4293; 4294; 4296; 4298; 4299;
   4301; 4302; 4304; 4306; 4307; 4309; 4311; 4312; 4314; 4315; 4317; 4319;
   4320; 4322; 4324; 4325; 4327; 4328; 4330; 4332; 4333; 4335; 4337; 4338;
   4340; 4341; 4343; 4345; 4346; 4348; 4350; 4351; 4353; 4354; 4356; 4358;
   4359; 4361; 4363; 4364; 4366; 4367; 4369; 4371; 4372; 4374; 4376; 4377;
   4379; 4380; 4382; 4384; 4385; 4387; 4389; 4390; 4392; 4393; 4395; 4397;
   4398; 4400; 4402; 4403; 4405; 4406; 4408], (p384_comb4_body "mul"));
  (62, "N", "nmul2", "0", ["PB_n1"], ["xR"; "f1n"; "PP"; "f1n"],
   [("PB_n1",("sp",1648)); ("xR",("x28",96)); ("f1n",("x28",432));
   ("PP",("x28",336))], [2037; 2040; 2042; 2045; 2048; 2051; 2053; 2056; 2059;
   2061; 2064; 2067; 2069; 2072; 2075; 2077; 2080; 2083; 2085; 2088; 2091;
   2094; 2096; 2099; 2102; 2104; 2107; 2110; 2112; 2115; 2118; 2120; 2123;
   2126; 2128; 2131; 2134; 2137; 2139; 2142; 2145; 2147; 2150; 2153; 2155;
   2158; 2161; 2163; 2166; 2169; 2171; 2174; 2177; 2180; 2182; 2185; 2188;
   2190; 2193; 2196; 2198; 2201; 2204; 2206; 2209; 2212; 2214; 2217; 2220;
   2223; 2225; 2228; 2231; 2233; 2236; 2239; 2241; 2244; 2247; 2249; 2252;
   2255; 2257; 2260; 2263; 2266; 2268; 2271; 2274; 2276; 2279; 2282; 2284;
   2287; 2290; 2292; 2295; 2298; 2300; 2303; 2306; 2309; 2311; 2314; 2317;
   2319; 2322; 2325; 2327; 2330; 2333; 2335; 2338; 2341; 2343; 2346; 2349;
   2352; 2354; 2357; 2360; 2362; 2365; 2368; 2370; 2373; 2376; 2378; 2381;
   2384; 2386; 2389; 2392; 2395; 2397; 2400; 2403; 2405; 2408; 2411; 2413;
   2416; 2419; 2421; 2424; 2427; 2429; 2432; 2435; 2438; 2440; 2443; 2446;
   2449; 2451; 2454; 2457; 2460; 2463; 2466; 2469; 2471; 2474; 2477; 2480;
   2483; 2486; 2488; 2491; 2494; 2497; 2500; 2503; 2506; 2508; 2511; 2514;
   2517; 2520; 2523; 2526; 2528; 2531; 2534; 2537; 2540; 2543; 2546; 2548;
   2551; 2554; 2557; 2560; 2563; 2565; 2568; 2571; 2574; 2577; 2580; 2583;
   2585; 2588; 2591; 2594; 2597; 2600; 2603; 2605; 2608; 2611; 2614; 2617;
   2620; 2623; 2625; 2628; 2631; 2634; 2637; 2640; 2642; 2645; 2648; 2651;
   2654; 2657; 2660; 2662; 2665; 2668; 2671; 2674; 2677; 2680; 2682; 2685;
   2688; 2691; 2694; 2697; 2700; 2702; 2705; 2708; 2711; 2714; 2717; 2719;
   2722; 2725; 2728; 2732; 2735; 2738; 2742; 2745; 2748; 2751; 2755; 2758;
   2761; 2765; 2768; 2771; 2775; 2778; 2781; 2785; 2788; 2791; 2795; 2798;
   2801; 2805; 2808; 2811; 2815; 2818; 2821; 2825; 2828; 2831; 2835; 2838;
   2841; 2844; 2847; 2850; 2852; 2855; 2857; 2860; 2863; 2865; 2868; 2870;
   2873; 2876; 2878; 2881; 2883; 2886; 2889; 2891; 2894; 2896; 2899; 2902;
   2904; 2907; 2909; 2912; 2915; 2917; 2920; 2922; 2925; 2928; 2930; 2933;
   2935; 2938; 2941; 2943; 2946; 2948; 2951; 2954; 2956; 2959; 2961; 2964;
   2967; 2969; 2972; 2974; 2977; 2980; 2982; 2985; 2987; 2990; 2993; 2995;
   2998; 3000; 3003; 3006; 3008; 3011; 3013; 3016; 3019; 3021; 3024; 3026;
   3029; 3032; 3034], []);
  (63, "G", "red12", "0", ["n1"], ["PB_n1"], [("n1",("x28",288));
   ("PB_n1",("sp",1648))], [4410; 4411; 4413; 4414; 4416; 4417; 4419; 4420;
   4422; 4423; 4425; 4427; 4428; 4430; 4431; 4433; 4434; 4436; 4437; 4439;
   4440; 4442; 4443; 4445; 4446; 4448; 4449; 4451; 4452; 4454; 4456; 4457;
   4459; 4460; 4462; 4463; 4465; 4466; 4468; 4469; 4471; 4472; 4474; 4475;
   4477; 4478; 4480; 4481; 4483; 4485; 4486; 4488; 4489; 4491; 4492; 4494;
   4495; 4497; 4498; 4500; 4501; 4503; 4504; 4506; 4507; 4509; 4511; 4512;
   4514; 4515; 4517; 4518; 4520; 4521; 4523; 4524; 4526; 4527; 4529; 4530;
   4532; 4533; 4535; 4536; 4538; 4540; 4541; 4543; 4544; 4546; 4547],
   (p384_comb4_body "red12"));
  (64, "G", "red12", "1", ["P3"], ["PB_n1"], [("P3",("x28",144));
   ("PB_n1",("sp",1648))], [3557; 3558; 3560; 3561; 3563; 3565; 3566; 3568;
   3569; 3571; 3572; 3574; 3575; 3577; 3578; 3580; 3581; 3583; 3584; 3586;
   3587; 3589; 3590; 3592; 3594; 3595; 3597; 3598; 3600; 3601; 3603; 3604;
   3606; 3607; 3609; 3610; 3612; 3613; 3615; 3616; 3618; 3620; 3621; 3623;
   3624; 3626; 3627; 3629; 3630; 3632; 3633; 3635; 3636; 3638; 3639; 3641;
   3642; 3644; 3645; 3647; 3649; 3650; 3652; 3653; 3655; 3656; 3658; 3659;
   3661; 3662; 3664; 3665; 3667; 3668; 3670; 3671; 3673; 3675; 3676; 3678;
   3679; 3681; 3682; 3684; 3685; 3687; 3688; 3690; 3691; 3693; 3694],
   (p384_comb4_body "red12"));
  (65, "N", "nph1", "mul", ["CB_xU"], ["nAR"; "f1n"; "nBR"; "f1n"],
   [("CB_xU",("sp",8688)); ("nAR",("x28",288)); ("f1n",("x28",432));
   ("nBR",("x28",384))], [3038; 3041; 3044; 3046; 3049; 3051; 3054; 3057; 3059;
   3062; 3064; 3067; 3070; 3072; 3075; 3077; 3080; 3083; 3085; 3088; 3090;
   3093; 3096; 3098; 3101; 3103; 3106; 3109; 3111; 3114; 3116; 3119; 3122;
   3124; 3127; 3129; 3132; 3135; 3137; 3140; 3142; 3145; 3148; 3150; 3153;
   3155; 3158; 3161; 3163; 3166; 3168; 3171; 3174; 3176; 3179; 3181; 3184;
   3187; 3189; 3192; 3194; 3197; 3200; 3202; 3205; 3207; 3210; 3213; 3215;
   3218; 3220; 3223; 3226; 3228; 3231; 3233; 3236; 3239; 3241; 3244; 3246;
   3249; 3252; 3254; 3257; 3259; 3262; 3265; 3267; 3270; 3272; 3275; 3278;
   3280; 3283; 3285; 3288; 3291; 3293; 3296; 3298; 3301; 3304; 3306; 3309;
   3311; 3314; 3317; 3319; 3322; 3324; 3327; 3330; 3332; 3335; 3337; 3340;
   3343; 3345; 3348; 3350; 3353; 3356; 3358; 3361; 3363; 3366; 3369; 3371;
   3374; 3376; 3379; 3382; 3384; 3387; 3389; 3392; 3395; 3397; 3400; 3402;
   3405; 3408; 3410; 3413; 3415; 3418; 3421; 3423; 3426; 3428; 3431; 3434;
   3436; 3439; 3441; 3444; 3447; 3449; 3452; 3454; 3457; 3460; 3462; 3465;
   3467; 3470; 3473; 3475; 3478; 3480; 3483; 3486; 3488; 3491; 3493; 3496;
   3499; 3501; 3504; 3506; 3509; 3512; 3514; 3517; 3519; 3522; 3525; 3527;
   3530; 3532; 3535; 3538; 3540; 3543; 3545; 3548; 3551; 3553; 3556; 3559;
   3562; 3564; 3567; 3570; 3573; 3576; 3579; 3582; 3585; 3588; 3591; 3593;
   3596; 3599; 3602; 3605; 3608; 3611; 3614; 3617; 3619; 3622; 3625; 3628;
   3631; 3634; 3637; 3640; 3643; 3646; 3648; 3651; 3654; 3657; 3660; 3663;
   3666; 3669; 3672; 3674; 3677; 3680; 3683; 3686; 3689; 3692; 3695; 3697;
   3700; 3703; 3705; 3708; 3710; 3713; 3716; 3718; 3721; 3723; 3726; 3729;
   3731; 3734; 3736; 3739; 3742; 3744; 3747; 3749; 3752; 3755; 3757; 3760;
   3762; 3765; 3768; 3770; 3773; 3775; 3778; 3781; 3783; 3786; 3788; 3791;
   3794; 3796; 3799; 3801; 3804; 3807; 3809; 3812; 3814; 3817; 3820; 3822;
   3825; 3827; 3830; 3833; 3835; 3838; 3840; 3843; 3846; 3848; 3851; 3853;
   3856; 3859; 3861], []);
  (66, "N", "nph2", "sqr", ["PB_xU"], ["CB_xU"; "mU"; "mV"],
   [("PB_xU",("sp",1440)); ("CB_xU",("sp",8688)); ("mU",("x28",240));
   ("mV",("x28",96))], [3865; 3868; 3871; 3873; 3876; 3878; 3881; 3884; 3886;
   3889; 3891; 3894; 3897; 3899; 3902; 3904; 3907; 3910; 3912; 3915; 3918;
   3920; 3923; 3925; 3928; 3931; 3933; 3936; 3938; 3941; 3944; 3946; 3949;
   3951; 3954; 3957; 3959; 3962; 3964; 3967; 3970; 3972; 3975; 3977; 3980;
   3983; 3985; 3988; 3990; 3993; 3996; 3998; 4001; 4003; 4006; 4009; 4011;
   4014; 4016; 4019; 4022; 4024; 4027; 4029; 4032; 4035; 4037; 4040; 4042;
   4045; 4048; 4050; 4053; 4055; 4058; 4061; 4063; 4066; 4068; 4071; 4074;
   4076; 4079; 4081; 4084; 4087; 4089; 4092; 4094; 4097; 4100; 4102; 4105;
   4107; 4110; 4113; 4115; 4118; 4120; 4123; 4126; 4128; 4131; 4133; 4136;
   4139; 4141; 4144; 4146; 4149; 4152; 4154; 4157; 4159; 4162; 4165; 4167;
   4170; 4172; 4175; 4178; 4180; 4183; 4185; 4188; 4191; 4193; 4196; 4198;
   4201; 4204; 4206; 4209; 4211; 4214; 4217; 4219; 4222; 4224; 4227; 4230;
   4232; 4235; 4237; 4240; 4243; 4245; 4248; 4250; 4253; 4256; 4258; 4261;
   4263; 4266; 4269; 4271; 4274; 4276; 4279; 4282; 4284; 4287; 4290; 4292;
   4295; 4297; 4300; 4303; 4305; 4308; 4310; 4313; 4316; 4318; 4321; 4323;
   4326; 4329; 4331; 4334; 4336; 4339; 4342; 4344; 4347; 4349; 4352; 4355;
   4357; 4360; 4362; 4365; 4368; 4370; 4373; 4375; 4378; 4381; 4383; 4386;
   4388; 4391; 4394; 4396; 4399; 4401; 4404; 4407; 4409; 4412; 4415; 4418;
   4421; 4424; 4426; 4429; 4432; 4435; 4438; 4441; 4444; 4447; 4450; 4453;
   4455; 4458; 4461; 4464; 4467; 4470; 4473; 4476; 4479; 4482; 4484; 4487;
   4490; 4493; 4496; 4499; 4502; 4505; 4508; 4510; 4513; 4516; 4519; 4522;
   4525; 4528; 4531; 4534; 4537; 4539; 4542; 4545; 4548; 4551; 4555; 4558;
   4561; 4565; 4568; 4571; 4574; 4578; 4581; 4584; 4588; 4591; 4594; 4597;
   4601; 4604; 4607; 4611; 4614; 4617; 4621; 4624; 4627; 4630; 4634; 4637;
   4640; 4644], []);
  (67, "G", "red13", "0", ["xU"], ["PB_xU"], [("xU",("sp",0));
   ("PB_xU",("sp",1440))], [4757; 4759; 4760; 4762; 4763; 4765; 4766; 4768;
   4769; 4771; 4772; 4774; 4776; 4777; 4779; 4780; 4782; 4783; 4785; 4786;
   4788; 4789; 4791; 4792; 4794; 4796; 4797; 4799; 4800; 4802; 4803; 4805;
   4806; 4808; 4809; 4811; 4812; 4814; 4816; 4817; 4819; 4820; 4822; 4823;
   4825; 4826; 4828; 4829; 4831; 4832; 4834; 4836; 4837; 4839; 4840; 4842;
   4843; 4845; 4846; 4848; 4849; 4851; 4852; 4854; 4856; 4857; 4859; 4860;
   4862; 4863; 4865; 4866; 4868; 4869; 4871; 4872; 4874; 4876; 4877; 4879;
   4880; 4882; 4883; 4885; 4886; 4888; 4889; 4891; 4892; 4894; 4896; 4897],
   (p384_comb4_body "red13"));
  (68, "G", "red13", "1", ["xV"], ["PB_xU"], [("xV",("sp",96));
   ("PB_xU",("sp",1440))], [4899; 4900; 4902; 4903; 4905; 4906; 4908; 4909;
   4911; 4912; 4914; 4916; 4917; 4919; 4920; 4922; 4923; 4925; 4926; 4928;
   4929; 4931; 4932; 4934; 4936; 4937; 4939; 4940; 4942; 4943; 4945; 4946;
   4948; 4949; 4951; 4952; 4954; 4956; 4957; 4959; 4960; 4962; 4963; 4965;
   4966; 4968; 4969; 4971; 4972; 4974; 4976; 4977; 4979; 4980; 4982; 4983;
   4985; 4986; 4988; 4989; 4991; 4992; 4994; 4996; 4997; 4999; 5000; 5002;
   5003; 5005; 5006; 5008; 5009; 5011; 5012; 5014; 5016; 5017; 5019; 5020;
   5022; 5023; 5025; 5026; 5028; 5029; 5031; 5032; 5034; 5036; 5037; 5039],
   (p384_comb4_body "red13"));
  (69, "G", "sub", "0", ["nUn"], ["n1"; "xU"], [("nUn",("x28",384));
   ("n1",("x28",288)); ("xU",("sp",0))], (p384_comb4_runs [5040,1; 5042,3;
   5046,2; 5049,2; 5052,3; 5056,2; 5059,2; 5062,3; 5066,2; 5069,2; 5072,3;
   5076,2]), (p384_comb4_body "sub"));
  (70, "N", "nph1", "mul", ["CB_yU"], ["yR"; "P3"; "yR"; "P3"],
   [("CB_yU",("sp",8688)); ("yR",("x30",0)); ("P3",("x28",144))], [4649; 4653;
   4656; 4659; 4662; 4666; 4669; 4672; 4676; 4679; 4682; 4686; 4689; 4692;
   4695; 4696; 4697; 4698; 4701; 4705; 4708; 4711; 4715; 4718; 4721; 4725;
   4728; 4731; 4735; 4737; 4738; 4739; 4740; 4741; 4742; 4743; 4744; 4745;
   4746; 4747; 4748; 4749; 4750; 4751; 4752; 4753; 4754; 4755; 4756; 4758;
   4761; 4764; 4767; 4770; 4773; 4775; 4778; 4781; 4784; 4787; 4790; 4793;
   4795; 4798; 4801; 4804; 4807; 4810; 4813; 4815; 4818; 4821; 4824; 4827;
   4830; 4833; 4835; 4838; 4841; 4844; 4847; 4850; 4853; 4855; 4858; 4861;
   4864; 4867; 4870; 4873; 4875; 4878; 4881; 4884; 4887; 4890; 4893; 4895;
   4898; 4901; 4904; 4907; 4910; 4913; 4915; 4918; 4921; 4924; 4927; 4930;
   4933; 4935; 4938; 4941; 4944; 4947; 4950; 4953; 4955; 4958; 4961; 4964;
   4967; 4970; 4973; 4975; 4978; 4981; 4984; 4987; 4990; 4993; 4995; 4998;
   5001; 5004; 5007; 5010; 5013; 5015; 5018; 5021; 5024; 5027; 5030; 5033;
   5035; 5038; 5041; 5045; 5048; 5051; 5055; 5058; 5061; 5065; 5068; 5071;
   5075; 5078; 5079; 5080; 5081; 5082; 5083; 5084; 5086; 5089; 5093; 5096;
   5099; 5103; 5106; 5109; 5113; 5116; 5119; 5123; 5126; 5129; 5133; 5136;
   5139; 5143; 5146; 5149; 5153; 5156; 5159; 5163; 5166; 5169; 5173; 5176;
   5179; 5182; 5186; 5189; 5192; 5196; 5199; 5202; 5206; 5209; 5212; 5215;
   5218; 5221; 5224; 5226; 5229; 5231; 5234; 5237; 5239; 5242; 5244; 5247;
   5250; 5252; 5255; 5257; 5260; 5263; 5265; 5268; 5270; 5273; 5276; 5278;
   5281; 5283; 5286; 5289; 5291; 5294; 5297; 5299; 5302; 5304; 5307; 5310;
   5312; 5315; 5317; 5320; 5323; 5325; 5328; 5330; 5333; 5336; 5338; 5341;
   5343; 5346; 5349; 5351; 5354; 5356; 5359; 5362; 5364; 5367; 5369; 5372;
   5375; 5377; 5380; 5382; 5385; 5388; 5390; 5393; 5395; 5398; 5401; 5403;
   5406; 5409; 5411; 5414; 5416; 5419; 5422; 5424; 5427; 5429; 5432; 5435;
   5437; 5440; 5442], []);
  (71, "N", "nph2", "mul", ["PB_yU"], ["CB_yU"; "mU"; "nUn"; "mV"; "nVn"],
   [("PB_yU",("sp",1440)); ("CB_yU",("sp",8688)); ("mU",("x28",240));
   ("nUn",("x28",384)); ("mV",("x28",96)); ("nVn",("x30",96))], [5447; 5449;
   5452; 5454; 5457; 5460; 5462; 5465; 5467; 5470; 5473; 5475; 5478; 5480;
   5483; 5486; 5488; 5491; 5494; 5496; 5499; 5501; 5504; 5507; 5509; 5512;
   5514; 5517; 5520; 5522; 5525; 5527; 5530; 5533; 5535; 5538; 5540; 5543;
   5546; 5548; 5551; 5553; 5556; 5559; 5561; 5564; 5567; 5569; 5572; 5574;
   5577; 5580; 5582; 5585; 5587; 5590; 5593; 5595; 5598; 5600; 5603; 5606;
   5608; 5611; 5613; 5616; 5619; 5621; 5624; 5626; 5629; 5632; 5634; 5637;
   5640; 5642; 5645; 5647; 5650; 5653; 5655; 5658; 5660; 5663; 5666; 5668;
   5671; 5673; 5676; 5679; 5681; 5684; 5686; 5689; 5692; 5694; 5697; 5699;
   5702; 5705; 5707; 5710; 5713; 5715; 5718; 5720; 5723; 5726; 5728; 5731;
   5733; 5736; 5739; 5741; 5744; 5746; 5749; 5752; 5754; 5757; 5759; 5762;
   5765; 5767; 5770; 5772; 5775; 5778; 5780; 5783; 5786; 5788; 5791; 5793;
   5796; 5799; 5801; 5804; 5806; 5809; 5812; 5814; 5817; 5819; 5822; 5825;
   5827; 5830; 5832; 5835; 5838; 5840; 5843; 5845; 5848; 5851; 5853; 5856;
   5859; 5861; 5864; 5866; 5869; 5872; 5874; 5877; 5879; 5882; 5885; 5887;
   5890; 5892; 5895; 5898; 5900; 5903; 5905; 5908; 5911; 5913; 5916; 5918;
   5921; 5924; 5926; 5929; 5932; 5934; 5937; 5939; 5942; 5945; 5947; 5950;
   5952; 5955; 5958; 5960; 5963; 5965; 5968; 5971; 5973; 5976; 5978; 5981;
   5984; 5986; 5989; 5991; 5994; 5997; 5999; 6002; 6005; 6007; 6010; 6012;
   6015; 6018; 6020; 6023; 6025; 6028; 6031; 6033; 6036; 6038; 6041; 6044;
   6046; 6049; 6051; 6054; 6057; 6059; 6062; 6064; 6067; 6070; 6072; 6075;
   6078; 6080; 6083; 6085; 6088; 6091; 6093; 6096; 6098; 6101; 6104; 6106;
   6109; 6111; 6114; 6117; 6119; 6122; 6124; 6127; 6130; 6132; 6135; 6138;
   6140; 6143; 6145; 6148; 6151; 6153; 6156; 6158; 6161; 6164; 6166; 6169;
   6171; 6174; 6177; 6179; 6182; 6184; 6187; 6190; 6192; 6195; 6197; 6200;
   6203; 6205; 6208; 6211; 6213; 6216; 6218; 6221; 6224; 6226; 6229; 6231;
   6234; 6237; 6239; 6242; 6244; 6247; 6250; 6252; 6255; 6257; 6260; 6263;
   6265; 6268; 6270; 6273; 6276; 6278; 6281; 6284; 6286; 6289; 6291; 6294;
   6297; 6299; 6302; 6305; 6307; 6310; 6313; 6315; 6318; 6321; 6323; 6326;
   6329; 6331; 6334; 6336; 6339; 6342; 6344; 6347; 6350; 6352; 6355; 6358;
   6360; 6363; 6366; 6368; 6371; 6374; 6376; 6379; 6382; 6384; 6387; 6389;
   6392; 6395; 6397; 6400; 6403; 6405; 6408; 6411; 6413; 6416; 6419; 6421;
   6424; 6427; 6429; 6432; 6435; 6437; 6440; 6442; 6445; 6448; 6450; 6453;
   6456; 6458; 6461; 6464; 6466; 6469; 6472; 6474; 6477; 6480; 6482; 6485;
   6488; 6490; 6493; 6495; 6498; 6501; 6503; 6506; 6509; 6511], []);
  (72, "G", "red13", "0", ["yU"], ["PB_yU"], [("yU",("sp",48));
   ("PB_yU",("sp",1440))], [6998; 7000; 7001; 7003; 7005; 7006; 7008; 7009;
   7011; 7012; 7014; 7015; 7017; 7018; 7020; 7021; 7023; 7025; 7026; 7028;
   7029; 7031; 7032; 7034; 7035; 7037; 7038; 7040; 7041; 7043; 7045; 7046;
   7048; 7049; 7051; 7052; 7054; 7055; 7057; 7058; 7060; 7061; 7063; 7065;
   7066; 7068; 7069; 7071; 7072; 7074; 7075; 7077; 7078; 7080; 7082; 7083;
   7085; 7086; 7088; 7089; 7091; 7092; 7094; 7095; 7097; 7098; 7100; 7102;
   7103; 7105; 7106; 7108; 7109; 7111; 7112; 7114; 7115; 7117; 7118; 7120;
   7122; 7123; 7125; 7126; 7128; 7129; 7131; 7132; 7134; 7135; 7137; 7138],
   (p384_comb4_body "red13"));
  (73, "G", "red13", "1", ["yV"], ["PB_yU"], [("yV",("sp",144));
   ("PB_yU",("sp",1440))], [6857; 6858; 6860; 6861; 6863; 6864; 6866; 6867;
   6869; 6871; 6872; 6874; 6875; 6877; 6878; 6880; 6881; 6883; 6884; 6886;
   6887; 6889; 6891; 6892; 6894; 6895; 6897; 6898; 6900; 6901; 6903; 6904;
   6906; 6907; 6909; 6911; 6912; 6914; 6915; 6917; 6918; 6920; 6921; 6923;
   6924; 6926; 6928; 6929; 6931; 6932; 6934; 6935; 6937; 6938; 6940; 6941;
   6943; 6944; 6946; 6948; 6949; 6951; 6952; 6954; 6955; 6957; 6958; 6960;
   6961; 6963; 6964; 6966; 6968; 6969; 6971; 6972; 6974; 6975; 6977; 6978;
   6980; 6981; 6983; 6984; 6986; 6988; 6989; 6991; 6992; 6994; 6995; 6997],
   (p384_comb4_body "red13"));
  (74, "G", "sub", "0", ["nVn"], ["n1"; "xV"], [("nVn",("x30",96));
   ("n1",("x28",288)); ("xV",("sp",96))], (p384_comb4_runs [5124,2; 5127,2;
   5130,3; 5134,2; 5137,2; 5140,3; 5144,2; 5147,2; 5150,3; 5154,2; 5157,2;
   5160,2]), (p384_comb4_body "sub"))]
 (replicate 0 9748)
 [(2,[("x26",240,6,8); ("x26",192,6,8)]); (3,[("x28",336,6,8)]);
  (4,[("x26",336,6,8); ("x26",288,6,8)]); (5,[("x28",384,6,8)]);
  (10,[("x30",48,6,8)]); (11,[("sp",288,6,8); ("sp",432,6,8);
  ("x28",144,6,8)]); (12,[("sp",1648,12,16); ("sp",1656,12,16)]);
  (14,[("x28",48,6,8); ("x28",288,6,8)]); (15,[("x28",0,6,8); ("x30",144,6,8);
  ("x28",240,6,8); ("sp",432,6,8)]); (17,[("sp",1648,12,16);
  ("sp",1656,12,16)]); (20,[("x28",192,6,8); ("sp",288,6,8)]);
  (24,[("x30",0,6,8)]); (25,[("sp",0,6,8); ("sp",96,6,8)]);
  (26,[("x28",288,6,8)]); (28,[("x26",48,6,8); ("x26",0,6,8)]);
  (29,[("sp",336,6,8); ("sp",384,6,8); ("x28",96,6,8)]);
  (31,[("sp",1440,12,16); ("sp",1448,12,16)]); (32,[("x26",144,6,8);
  ("x26",96,6,8)]); (34,[("sp",336,6,8)]); (35,[("sp",384,6,8)]);
  (37,[("sp",288,6,8)]); (38,[("sp",384,6,8)]); (39,[("sp",288,6,8)]);
  (40,[("x28",432,6,8); ("x28",144,6,8); ("x28",336,6,8)]);
  (41,[("x30",240,6,8); ("x28",48,6,8); ("sp",8688,54,8); ("x30",96,6,8);
  ("x30",144,6,8)]); (43,[("sp",1440,13,16); ("sp",1448,13,16)]);
  (44,[("x28",96,6,8)]); (46,[("sp",336,6,8)]); (47,[("sp",384,6,8)]);
  (48,[("sp",144,6,8); ("sp",48,6,8)]); (49,[("x28",384,6,8)]);
  (50,[("x30",48,6,8); ("x28",240,6,8); ("x30",288,6,8); ("x30",192,6,8)]);
  (54,[("x28",48,6,8)]); (55,[("x28",144,6,8); ("x30",48,6,8)]);
  (56,[("x28",240,6,8)]); (57,[("x28",192,6,8); ("x30",96,6,8)]);
  (59,[("x30",0,6,8)]); (60,[("x28",0,6,8)]); (61,[("x28",336,6,8)]);
  (62,[("x28",96,6,8)]); (63,[("sp",1648,12,16); ("sp",1656,12,16)]);
  (65,[("x28",288,6,8); ("x28",384,6,8); ("x28",432,6,8)]);
  (66,[("sp",8688,54,8)]); (68,[("sp",1440,13,16); ("sp",1448,13,16)]);
  (70,[("x30",0,6,8); ("x28",144,6,8)]); (71,[("x28",240,6,8); ("x28",96,6,8);
  ("x28",384,6,8); ("x30",96,6,8); ("sp",8688,54,8)]); (72,[("sp",1440,13,16);
  ("sp",1448,13,16)]); (74,[("x28",288,6,8)])]
 []
 [("W",("sp",192)); ("W3",("x28",144)); ("f1",("x30",288)); ("mA",("x30",96));
  ("mB",("x30",240)); ("mR",("x30",48)); ("sA",("x28",432));
  ("sB",("x28",336)); ("sY",("x30",192)); ("tB",("x28",96));
  ("tR1",("x28",384)); ("xA",("x30",0)); ("xAt",("x30",144));
  ("H2",("sp",240))];;

(* driver data of region B: 7001 steps from pc offset 0x11468 *)
(* (generated from the annotated assembly of the function) *)

let comb4_region_B = comb4_mk_region "B" 0x11468 7001
 [(0, "G", "sqr", "0", ["mB2"], ["mB"], [("mB2",("sp",288));
   ("mB",("x30",240))], [1; 2; 4; 5; 7; 9; 10; 12; 13; 15; 17; 18; 20; 21; 23;
   25; 26; 28; 29; 31; 33; 34; 36; 37; 39; 41; 42; 44; 46; 47; 49; 50; 52; 54;
   55; 57; 58; 60; 62; 63; 65; 66; 68; 70; 71; 73; 74; 76; 78; 79; 81; 83; 84;
   86; 87; 89; 91; 92; 94; 95; 97; 99; 100; 102; 103; 105; 107; 108; 110; 111;
   113; 115; 116; 118; 120; 121; 123; 124; 126; 128; 129; 131; 132; 134; 136;
   137; 139; 140; 142; 144; 145; 147; 148; 150; 152; 153; 155; 157; 158; 160;
   161; 163; 165; 166; 168; 169; 171; 173; 174; 176; 177; 179; 181; 182; 184;
   185; 187; 189; 190; 192; 194; 195; 197; 198; 200; 202; 203; 205; 206; 208;
   210; 211; 213; 214; 216; 218; 219; 221; 222; 224; 226; 227; 229; 231; 232;
   234; 235; 237; 239; 240; 242; 243; 245; 247; 248; 250; 251; 253; 255; 256;
   258; 259; 261; 263; 264; 266], (p384_comb4_body "sqr"));
  (1, "G", "sub", "0", ["xB0"], ["mB2"; "tB"], [("xB0",("sp",384));
   ("mB2",("sp",288)); ("tB",("x28",96))], (p384_comb4_runs [535,3; 539,2;
   542,2; 545,3; 549,2; 552,2; 555,3; 559,2; 562,2; 565,3; 569,2; 572,1]),
   (p384_comb4_body "sub"));
  (2, "G", "sub", "0", ["xB"], ["xB0"; "tB"], [("xB",("x28",0));
   ("xB0",("sp",384)); ("tB",("x28",96))], (p384_comb4_runs [588,2; 591,2;
   594,2; 597,3; 601,2; 604,2; 607,3; 611,2; 614,2; 617,3; 621,2; 624,2]),
   (p384_comb4_body "sub"));
  (3, "N", "nph1", "mul", ["CB_yA"], ["sA"; "W3"; "sB"; "W3"],
   [("CB_yA",("sp",8688)); ("sA",("x28",432)); ("W3",("x28",144));
   ("sB",("x28",336))], [3; 6; 8; 11; 14; 16; 19; 22; 24; 27; 30; 32; 35; 38;
   40; 43; 45; 48; 51; 53; 56; 59; 61; 64; 67; 69; 72; 75; 77; 80; 82; 85; 88;
   90; 93; 96; 98; 101; 104; 106; 109; 112; 114; 117; 119; 122; 125; 127; 130;
   133; 135; 138; 141; 143; 146; 149; 151; 154; 156; 159; 162; 164; 167; 170;
   172; 175; 178; 180; 183; 186; 188; 191; 193; 196; 199; 201; 204; 207; 209;
   212; 215; 217; 220; 223; 225; 228; 230; 233; 236; 238; 241; 244; 246; 249;
   252; 254; 257; 260; 262; 265; 267; 270; 273; 275; 278; 281; 283; 286; 289;
   291; 294; 297; 299; 302; 304; 307; 310; 312; 315; 318; 320; 323; 326; 328;
   331; 334; 336; 339; 341; 344; 347; 349; 352; 355; 357; 360; 363; 365; 368;
   371; 373; 376; 378; 381; 384; 386; 389; 392; 394; 397; 400; 402; 405; 408;
   410; 413; 415; 418; 421; 423; 426; 429; 431; 434; 437; 439; 442; 445; 447;
   450; 452; 455; 458; 460; 463; 466; 468; 471; 474; 476; 479; 482; 484; 487;
   489; 492; 495; 497; 500; 503; 505; 508; 511; 513; 516; 519; 521; 524; 527;
   529; 532; 534; 538; 541; 544; 548; 551; 554; 558; 561; 564; 568; 571; 573;
   574; 575; 576; 577; 578; 579; 580; 581; 582; 583; 584; 585; 586; 587; 590;
   593; 596; 600; 603; 606; 610; 613; 616; 620; 623; 626; 630; 633; 636; 640;
   643; 646; 649; 653; 656; 659; 663; 665; 666; 667; 668; 672; 675; 678; 682;
   685; 688; 692; 695; 698; 702; 705; 708; 712; 715; 718; 722; 725; 728; 732;
   735; 738; 742; 745; 746; 747; 748; 749; 750; 751; 752; 753; 754; 755; 756;
   757; 758; 759; 760; 764; 767; 770; 774; 777; 780; 784; 787; 790; 793; 797;
   800; 803; 807; 810; 813; 817; 820; 823], []);
  (4, "N", "nph2", "mul", ["PB_yA"], ["CB_yA"; "mA"; "xAt"; "mB"; "xBt"],
   [("PB_yA",("sp",1440)); ("CB_yA",("sp",8688)); ("mA",("x30",96));
   ("xAt",("x30",144)); ("mB",("x30",240)); ("xBt",("x28",48))], [829; 832;
   836; 839; 842; 846; 849; 852; 856; 859; 863; 866; 869; 873; 876; 879; 882;
   885; 889; 892; 895; 898; 901; 904; 908; 911; 914; 917; 920; 924; 927; 930;
   933; 936; 940; 943; 946; 949; 952; 955; 959; 962; 965; 968; 971; 975; 978;
   981; 983; 986; 989; 991; 994; 996; 999; 1002; 1004; 1007; 1009; 1012; 1015;
   1017; 1020; 1022; 1025; 1028; 1030; 1033; 1036; 1038; 1041; 1043; 1046;
   1049; 1051; 1054; 1056; 1059; 1062; 1064; 1067; 1069; 1072; 1075; 1077;
   1080; 1082; 1085; 1088; 1090; 1093; 1095; 1098; 1101; 1103; 1106; 1109;
   1111; 1114; 1116; 1119; 1122; 1124; 1127; 1129; 1132; 1135; 1137; 1140;
   1142; 1145; 1148; 1150; 1153; 1155; 1158; 1161; 1163; 1166; 1168; 1171;
   1174; 1176; 1179; 1182; 1184; 1187; 1189; 1192; 1195; 1197; 1200; 1202;
   1205; 1208; 1210; 1213; 1215; 1218; 1221; 1223; 1226; 1228; 1231; 1234;
   1236; 1239; 1241; 1244; 1247; 1249; 1252; 1255; 1257; 1260; 1262; 1265;
   1268; 1270; 1273; 1275; 1278; 1281; 1283; 1286; 1288; 1291; 1294; 1296;
   1299; 1301; 1304; 1307; 1309; 1312; 1315; 1317; 1320; 1322; 1325; 1328;
   1330; 1333; 1335; 1337; 1338; 1339; 1340; 1341; 1342; 1343; 1344; 1345;
   1346; 1347; 1348; 1349; 1350; 1351; 1352; 1353; 1354; 1355; 1356; 1357;
   1358; 1359; 1361; 1363; 1366; 1369; 1371; 1374; 1377; 1379; 1382; 1385;
   1387; 1390; 1393; 1395; 1398; 1401; 1403; 1406; 1409; 1411; 1414; 1416;
   1419; 1422; 1424; 1427; 1430; 1432; 1435; 1438; 1440; 1443; 1446; 1448;
   1451; 1454; 1456; 1459; 1462; 1464; 1467; 1469; 1472; 1475; 1477; 1480;
   1483; 1485; 1488; 1491; 1493; 1496; 1499; 1501; 1504; 1507; 1509; 1512;
   1515; 1517; 1520; 1522; 1525; 1528; 1530; 1533; 1536; 1538; 1541; 1544;
   1546; 1549; 1552; 1554; 1557; 1560; 1562; 1565; 1568; 1570; 1573; 1575;
   1578; 1581; 1583; 1586; 1589; 1591; 1594; 1597; 1599; 1602; 1605; 1607;
   1610; 1613; 1615; 1618; 1621; 1623; 1626; 1629; 1631; 1634; 1637; 1639;
   1642; 1645; 1647; 1650; 1653; 1655; 1658; 1661; 1664; 1666; 1669; 1672;
   1674; 1677; 1680; 1682; 1685; 1688; 1690; 1693; 1696; 1699; 1701; 1704;
   1707; 1709; 1712; 1715; 1717; 1720; 1723; 1726; 1728; 1731; 1734; 1736;
   1739; 1742; 1744; 1747; 1750; 1752; 1755; 1758; 1761; 1763; 1766; 1769;
   1771; 1774; 1777; 1779; 1782; 1785; 1787; 1790; 1793; 1796; 1798; 1801;
   1804; 1806; 1809; 1812; 1814; 1817; 1820; 1823; 1825; 1828; 1831; 1833;
   1836; 1839; 1841; 1844; 1847; 1849; 1852; 1855; 1858; 1860; 1863; 1866;
   1868; 1871; 1874; 1876; 1879; 1882; 1884; 1887; 1890; 1893; 1895], []);
  (5, "G", "red13", "0", ["yA"], ["PB_yA"], [("yA",("x28",48));
   ("PB_yA",("sp",1440))], [2275; 2277; 2278; 2280; 2281; 2283; 2284; 2286;
   2288; 2289; 2291; 2292; 2294; 2295; 2297; 2298; 2300; 2301; 2303; 2305;
   2306; 2308; 2309; 2311; 2312; 2314; 2315; 2317; 2318; 2320; 2321; 2323;
   2325; 2326; 2328; 2329; 2331; 2332; 2334; 2335; 2337; 2338; 2340; 2341;
   2343; 2345; 2346; 2348; 2349; 2351; 2352; 2354; 2355; 2357; 2358; 2360;
   2361; 2363; 2365; 2366; 2368; 2369; 2371; 2372; 2374; 2375; 2377; 2378;
   2380; 2382; 2383; 2385; 2386; 2388; 2389; 2391; 2392; 2394; 2395; 2397;
   2398; 2400; 2402; 2403; 2405; 2406; 2408; 2409; 2411; 2412; 2414; 2415],
   (p384_comb4_body "red13"));
  (6, "G", "red13", "1", ["yB"], ["PB_yA"], [("yB",("x28",240));
   ("PB_yA",("sp",1440))], [2417; 2418; 2420; 2422; 2423; 2425; 2426; 2428;
   2429; 2431; 2432; 2434; 2435; 2437; 2438; 2440; 2442; 2443; 2445; 2446;
   2448; 2449; 2451; 2452; 2454; 2455; 2457; 2459; 2460; 2462; 2463; 2465;
   2466; 2468; 2469; 2471; 2472; 2474; 2475; 2477; 2479; 2480; 2482; 2483;
   2485; 2486; 2488; 2489; 2491; 2492; 2494; 2495; 2497; 2499; 2500; 2502;
   2503; 2505; 2506; 2508; 2509; 2511; 2512; 2514; 2515; 2517; 2519; 2520;
   2522; 2523; 2525; 2526; 2528; 2529; 2531; 2532; 2534; 2536; 2537; 2539;
   2540; 2542; 2543; 2545; 2546; 2548; 2549; 2551; 2552; 2554; 2556; 2557],
   (p384_comb4_body "red13"));
  (7, "G", "sub", "0", ["xBt"], ["xB"; "tB"], [("xBt",("x28",48));
   ("xB",("x28",0)); ("tB",("x28",96))], (p384_comb4_runs [669,3; 673,2; 676,2;
   679,3; 683,2; 686,2; 689,3; 693,2; 696,2; 699,3; 703,2; 706,1]),
   (p384_comb4_body "sub"));
  (8, "G", "sqr", "0", ["mR2"], ["mR"], [("mR2",("sp",336));
   ("mR",("x30",48))], [268; 269; 271; 272; 274; 276; 277; 279; 280; 282; 284;
   285; 287; 288; 290; 292; 293; 295; 296; 298; 300; 301; 303; 305; 306; 308;
   309; 311; 313; 314; 316; 317; 319; 321; 322; 324; 325; 327; 329; 330; 332;
   333; 335; 337; 338; 340; 342; 343; 345; 346; 348; 350; 351; 353; 354; 356;
   358; 359; 361; 362; 364; 366; 367; 369; 370; 372; 374; 375; 377; 379; 380;
   382; 383; 385; 387; 388; 390; 391; 393; 395; 396; 398; 399; 401; 403; 404;
   406; 407; 409; 411; 412; 414; 416; 417; 419; 420; 422; 424; 425; 427; 428;
   430; 432; 433; 435; 436; 438; 440; 441; 443; 444; 446; 448; 449; 451; 453;
   454; 456; 457; 459; 461; 462; 464; 465; 467; 469; 470; 472; 473; 475; 477;
   478; 480; 481; 483; 485; 486; 488; 490; 491; 493; 494; 496; 498; 499; 501;
   502; 504; 506; 507; 509; 510; 512; 514; 515; 517; 518; 520; 522; 523; 525;
   526; 528; 530; 531; 533], (p384_comb4_body "sqr"));
  (9, "G", "sub", "0", ["xR0"], ["mR2"; "tR1"], [("xR0",("sp",384));
   ("mR2",("sp",336)); ("tR1",("x28",384))], (p384_comb4_runs [627,3; 631,2;
   634,2; 637,3; 641,2; 644,2; 647,2; 650,3; 654,2; 657,2; 660,3; 664,1]),
   (p384_comb4_body "sub"));
  (10, "G", "sub", "0", ["xR"], ["xR0"; "tR1"], [("xR",("x28",96));
   ("xR0",("sp",384)); ("tR1",("x28",384))], (p384_comb4_runs [707,1; 709,3;
   713,2; 716,2; 719,3; 723,2; 726,2; 729,3; 733,2; 736,2; 739,3; 743,2]),
   (p384_comb4_body "sub"));
  (11, "G", "sub", "0", ["xRt"], ["xR"; "tR1"], [("xRt",("x28",240));
   ("xR",("x28",96)); ("tR1",("x28",384))], (p384_comb4_runs [761,3; 765,2;
   768,2; 771,3; 775,2; 778,2; 781,3; 785,2; 788,2; 791,2; 794,3; 798,1]),
   (p384_comb4_body "sub"));
  (12, "G", "gdot", "0", ["yR"], ["mR"; "xRt"; "f1"; "sY"], [("yR",("x30",0));
   ("mR",("x30",48)); ("xRt",("x28",240)); ("f1",("x30",288));
   ("sY",("x30",192))], [1627; 1628; 1630; 1632; 1633; 1635; 1636; 1638; 1640;
   1641; 1643; 1644; 1646; 1648; 1649; 1651; 1652; 1654; 1656; 1657; 1659;
   1660; 1662; 1663; 1665; 1667; 1668; 1670; 1671; 1673; 1675; 1676; 1678;
   1679; 1681; 1683; 1684; 1686; 1687; 1689; 1691; 1692; 1694; 1695; 1697;
   1698; 1700; 1702; 1703; 1705; 1706; 1708; 1710; 1711; 1713; 1714; 1716;
   1718; 1719; 1721; 1722; 1724; 1725; 1727; 1729; 1730; 1732; 1733; 1735;
   1737; 1738; 1740; 1741; 1743; 1745; 1746; 1748; 1749; 1751; 1753; 1754;
   1756; 1757; 1759; 1760; 1762; 1764; 1765; 1767; 1768; 1770; 1772; 1773;
   1775; 1776; 1778; 1780; 1781; 1783; 1784; 1786; 1788; 1789; 1791; 1792;
   1794; 1795; 1797; 1799; 1800; 1802; 1803; 1805; 1807; 1808; 1810; 1811;
   1813; 1815; 1816; 1818; 1819; 1821; 1822; 1824; 1826; 1827; 1829; 1830;
   1832; 1834; 1835; 1837; 1838; 1840; 1842; 1843; 1845; 1846; 1848; 1850;
   1851; 1853; 1854; 1856; 1857; 1859; 1861; 1862; 1864; 1865; 1867; 1869;
   1870; 1872; 1873; 1875; 1877; 1878; 1880; 1881; 1883; 1885; 1886; 1888;
   1889; 1891; 1892; 1894; 1896; 1897; 1898; 1899; 1901; 1903; 1904; 1906;
   1907; 1909; 1911; 1912; 1914; 1915; 1917; 1919; 1920; 1922; 1923; 1925;
   1926; 1928; 1930; 1931; 1933; 1934; 1936; 1938; 1939; 1941; 1942; 1944;
   1946; 1947; 1949; 1950; 1952; 1954; 1955; 1957; 1958; 1960; 1962; 1963;
   1965; 1966; 1968; 1969; 1971; 1973; 1974; 1976; 1977; 1979; 1981; 1982;
   1984; 1985; 1987; 1989; 1990; 1992; 1993; 1995; 1997; 1998; 2000; 2001;
   2003; 2005; 2006; 2008; 2009; 2011; 2012; 2014; 2016; 2017; 2019; 2020;
   2022; 2024; 2025; 2027; 2028; 2030; 2032; 2033; 2035; 2036; 2038; 2040;
   2041; 2043; 2044; 2046; 2048; 2049; 2051; 2052; 2054; 2055; 2057; 2059;
   2060; 2062; 2063; 2065; 2067; 2068; 2070; 2071; 2073; 2075; 2076; 2078;
   2079; 2081; 2083; 2084; 2086; 2087; 2089; 2091; 2092; 2094; 2095; 2097;
   2098; 2100; 2102; 2103; 2105; 2106; 2108; 2110; 2111; 2113; 2114; 2116;
   2118; 2119; 2121; 2122; 2124; 2126; 2127; 2129; 2130; 2132; 2134; 2135;
   2137; 2138; 2140; 2141; 2143; 2145; 2146; 2148; 2149; 2151; 2153; 2154;
   2156; 2157; 2159; 2161; 2162; 2164; 2165; 2167; 2169; 2170; 2172; 2173;
   2175; 2177; 2178; 2180; 2181; 2183; 2184; 2186; 2188; 2189; 2191; 2192;
   2194; 2196; 2197; 2199; 2200; 2202; 2204; 2205; 2207; 2208; 2210; 2212;
   2213; 2215; 2216; 2218; 2220; 2221; 2223; 2224; 2226; 2227; 2229; 2231;
   2232; 2234; 2235; 2237; 2239; 2240; 2242; 2243; 2245; 2247; 2248; 2250;
   2251; 2253; 2255; 2256; 2258; 2259; 2261; 2263; 2264; 2266; 2267; 2269;
   2270; 2272; 2274], (p384_comb4_body "gdot"));
  (13, "G", "sub", "0", ["a"], ["xA"; "xR"], [("a",("x28",192));
   ("xA",("x30",0)); ("xR",("x28",96))], (p384_comb4_runs [799,1; 801,2; 804,3;
   808,2; 811,2; 814,3; 818,2; 821,2; 824,5; 830,2; 833,3]), (p384_comb4_body
   "sub"));
  (14, "G", "sub", "0", ["b"], ["xB"; "xR"], [("b",("x28",144));
   ("xB",("x28",0)); ("xR",("x28",96))], (p384_comb4_runs [837,2; 840,2; 843,3;
   847,2; 850,2; 853,3; 857,2; 860,3; 864,2; 867,2; 870,3; 874,1]),
   (p384_comb4_body "sub"));
  (15, "G", "mul", "0", ["PP"], ["a"; "b"], [("PP",("x28",336));
   ("a",("x28",192)); ("b",("x28",144))], [980; 982; 984; 985; 987; 988; 990;
   992; 993; 995; 997; 998; 1000; 1001; 1003; 1005; 1006; 1008; 1010; 1011;
   1013; 1014; 1016; 1018; 1019; 1021; 1023; 1024; 1026; 1027; 1029; 1031;
   1032; 1034; 1035; 1037; 1039; 1040; 1042; 1044; 1045; 1047; 1048; 1050;
   1052; 1053; 1055; 1057; 1058; 1060; 1061; 1063; 1065; 1066; 1068; 1070;
   1071; 1073; 1074; 1076; 1078; 1079; 1081; 1083; 1084; 1086; 1087; 1089;
   1091; 1092; 1094; 1096; 1097; 1099; 1100; 1102; 1104; 1105; 1107; 1108;
   1110; 1112; 1113; 1115; 1117; 1118; 1120; 1121; 1123; 1125; 1126; 1128;
   1130; 1131; 1133; 1134; 1136; 1138; 1139; 1141; 1143; 1144; 1146; 1147;
   1149; 1151; 1152; 1154; 1156; 1157; 1159; 1160; 1162; 1164; 1165; 1167;
   1169; 1170; 1172; 1173; 1175; 1177; 1178; 1180; 1181; 1183; 1185; 1186;
   1188; 1190; 1191; 1193; 1194; 1196; 1198; 1199; 1201; 1203; 1204; 1206;
   1207; 1209; 1211; 1212; 1214; 1216; 1217; 1219; 1220; 1222; 1224; 1225;
   1227; 1229; 1230; 1232; 1233; 1235; 1237; 1238; 1240; 1242; 1243; 1245;
   1246; 1248; 1250; 1251; 1253; 1254; 1256; 1258; 1259; 1261; 1263; 1264;
   1266; 1267; 1269; 1271; 1272; 1274; 1276; 1277; 1279; 1280; 1282; 1284;
   1285; 1287; 1289; 1290; 1292; 1293; 1295; 1297; 1298; 1300; 1302; 1303;
   1305; 1306; 1308; 1310; 1311; 1313; 1314; 1316; 1318; 1319; 1321; 1323;
   1324; 1326; 1327; 1329; 1331; 1332; 1334; 1336], (p384_comb4_body "mul"));
  (16, "G", "sub", "0", ["dA"], ["yR"; "yA"], [("dA",("x30",48));
   ("yR",("x30",0)); ("yA",("x28",48))], (p384_comb4_runs [2559,3; 2563,2;
   2566,2; 2569,3; 2573,2; 2576,2; 2579,3; 2583,2; 2586,2; 2589,3; 2593,2;
   2596,1]), (p384_comb4_body "sub"));
  (17, "G", "mul", "0", ["mU"], ["dA"; "b"], [("mU",("x28",240));
   ("dA",("x30",48)); ("b",("x28",144))], [2642; 2644; 2646; 2647; 2649; 2651;
   2652; 2654; 2655; 2657; 2659; 2660; 2662; 2664; 2665; 2667; 2668; 2670;
   2672; 2673; 2675; 2677; 2678; 2680; 2681; 2683; 2685; 2686; 2688; 2690;
   2691; 2693; 2694; 2696; 2698; 2699; 2701; 2703; 2704; 2706; 2707; 2709;
   2711; 2712; 2714; 2716; 2717; 2719; 2720; 2722; 2724; 2725; 2727; 2729;
   2730; 2732; 2733; 2735; 2737; 2738; 2740; 2742; 2743; 2745; 2746; 2748;
   2750; 2751; 2753; 2755; 2756; 2758; 2759; 2761; 2763; 2764; 2766; 2768;
   2769; 2771; 2772; 2774; 2776; 2777; 2779; 2781; 2782; 2784; 2785; 2787;
   2789; 2790; 2792; 2794; 2795; 2797; 2798; 2800; 2802; 2803; 2805; 2807;
   2808; 2810; 2811; 2813; 2815; 2816; 2818; 2820; 2821; 2823; 2824; 2826;
   2828; 2829; 2831; 2833; 2834; 2836; 2837; 2839; 2841; 2842; 2844; 2846;
   2847; 2849; 2850; 2852; 2854; 2855; 2857; 2859; 2860; 2862; 2863; 2865;
   2867; 2868; 2870; 2872; 2873; 2875; 2876; 2878; 2879; 2880; 2882; 2884;
   2885; 2887; 2888; 2890; 2892; 2893; 2895; 2897; 2898; 2900; 2901; 2903;
   2905; 2906; 2908; 2910; 2911; 2913; 2914; 2916; 2918; 2919; 2921; 2923;
   2924; 2926; 2927; 2929; 2931; 2932; 2934; 2936; 2937; 2939; 2940; 2942;
   2944; 2945; 2947; 2949; 2950; 2952; 2953; 2955; 2957; 2958; 2960; 2962;
   2963; 2965; 2966; 2968; 2970; 2971; 2973; 2974; 2976; 2978; 2979; 2981;
   2983; 2984; 2986; 2987; 2989; 2991; 2992; 2994; 2996; 2997],
   (p384_comb4_body "mul"));
  (18, "G", "sub", "0", ["dB"], ["yR"; "yB"], [("dB",("x30",96));
   ("yR",("x30",0)); ("yB",("x28",240))], (p384_comb4_runs [2604,2; 2607,2;
   2610,3; 2614,2; 2617,2; 2620,3; 2624,2; 2627,2; 2630,3; 2634,2; 2637,2;
   2640,2]), (p384_comb4_body "sub"));
  (19, "G", "mul", "0", ["mV"], ["dB"; "a"], [("mV",("x28",96));
   ("dB",("x30",96)); ("a",("x28",192))], [3141; 3143; 3144; 3146; 3148; 3149;
   3151; 3153; 3154; 3156; 3157; 3159; 3161; 3162; 3164; 3166; 3167; 3169;
   3170; 3172; 3174; 3175; 3177; 3179; 3180; 3182; 3183; 3185; 3187; 3188;
   3190; 3192; 3193; 3195; 3196; 3198; 3200; 3201; 3203; 3205; 3206; 3208;
   3209; 3211; 3213; 3214; 3216; 3218; 3219; 3221; 3222; 3224; 3226; 3227;
   3229; 3231; 3232; 3234; 3235; 3237; 3239; 3240; 3242; 3244; 3245; 3247;
   3248; 3250; 3252; 3253; 3255; 3257; 3258; 3260; 3261; 3263; 3265; 3266;
   3268; 3270; 3271; 3273; 3274; 3276; 3278; 3279; 3281; 3283; 3284; 3286;
   3287; 3289; 3291; 3292; 3294; 3296; 3297; 3299; 3300; 3302; 3304; 3305;
   3307; 3309; 3310; 3312; 3313; 3315; 3317; 3318; 3320; 3322; 3323; 3325;
   3326; 3328; 3330; 3331; 3333; 3335; 3336; 3338; 3339; 3341; 3343; 3344;
   3346; 3348; 3349; 3351; 3352; 3354; 3356; 3357; 3359; 3361; 3362; 3364;
   3365; 3367; 3369; 3370; 3372; 3374; 3375; 3377; 3378; 3380; 3382; 3383;
   3385; 3387; 3388; 3390; 3391; 3393; 3395; 3396; 3398; 3400; 3401; 3403;
   3404; 3406; 3408; 3409; 3411; 3413; 3414; 3416; 3417; 3419; 3421; 3422;
   3424; 3426; 3427; 3429; 3430; 3432; 3434; 3435; 3437; 3439; 3440; 3442;
   3443; 3445; 3447; 3448; 3450; 3452; 3453; 3455; 3456; 3458; 3460; 3461;
   3463; 3465; 3466; 3468; 3469; 3471; 3473; 3474; 3476; 3478; 3479; 3481;
   3482; 3484; 3486; 3487; 3489; 3491; 3492; 3494; 3495; 3497],
   (p384_comb4_body "mul"));
  (20, "G", "sqr", "0", ["f1n"], ["PP"], [("f1n",("x28",432));
   ("PP",("x28",336))], [1360; 1362; 1364; 1365; 1367; 1368; 1370; 1372; 1373;
   1375; 1376; 1378; 1380; 1381; 1383; 1384; 1386; 1388; 1389; 1391; 1392;
   1394; 1396; 1397; 1399; 1400; 1402; 1404; 1405; 1407; 1408; 1410; 1412;
   1413; 1415; 1417; 1418; 1420; 1421; 1423; 1425; 1426; 1428; 1429; 1431;
   1433; 1434; 1436; 1437; 1439; 1441; 1442; 1444; 1445; 1447; 1449; 1450;
   1452; 1453; 1455; 1457; 1458; 1460; 1461; 1463; 1465; 1466; 1468; 1470;
   1471; 1473; 1474; 1476; 1478; 1479; 1481; 1482; 1484; 1486; 1487; 1489;
   1490; 1492; 1494; 1495; 1497; 1498; 1500; 1502; 1503; 1505; 1506; 1508;
   1510; 1511; 1513; 1514; 1516; 1518; 1519; 1521; 1523; 1524; 1526; 1527;
   1529; 1531; 1532; 1534; 1535; 1537; 1539; 1540; 1542; 1543; 1545; 1547;
   1548; 1550; 1551; 1553; 1555; 1556; 1558; 1559; 1561; 1563; 1564; 1566;
   1567; 1569; 1571; 1572; 1574; 1576; 1577; 1579; 1580; 1582; 1584; 1585;
   1587; 1588; 1590; 1592; 1593; 1595; 1596; 1598; 1600; 1601; 1603; 1604;
   1606; 1608; 1609; 1611; 1612; 1614; 1616; 1617; 1619; 1620; 1622; 1624;
   1625], (p384_comb4_body "sqr"));
  (21, "G", "nadd", "0", ["nAR"], ["xA"; "xR"], [("nAR",("x28",288));
   ("xA",("x30",0)); ("xR",("x28",96))], (p384_comb4_runs [875,1; 877,2; 880,2;
   883,2; 886,3; 890,2; 893,2; 896,2; 899,2; 902,2; 905,3; 909,2; 912,2; 915,2;
   918,2; 921,3; 925,2]), (p384_comb4_body "nadd"));
  (22, "G", "nadd", "0", ["nBR"], ["xB"; "xR"], [("nBR",("x28",384));
   ("xB",("x28",0)); ("xR",("x28",96))], (p384_comb4_runs [928,2; 931,2; 934,2;
   937,3; 941,2; 944,2; 947,2; 950,2; 953,2; 956,3; 960,2; 963,2; 966,2; 969,2;
   972,3; 976,2; 979,1]), (p384_comb4_body "nadd"));
  (23, "G", "mul", "0", ["W"], ["W"; "PP"], [("W",("sp",192));
   ("PP",("x28",336))], [3499; 3500; 3502; 3504; 3505; 3507; 3508; 3510; 3512;
   3513; 3515; 3517; 3518; 3520; 3521; 3523; 3525; 3526; 3528; 3530; 3531;
   3533; 3534; 3536; 3538; 3539; 3541; 3543; 3544; 3546; 3547; 3549; 3551;
   3552; 3554; 3556; 3557; 3559; 3560; 3562; 3564; 3565; 3567; 3569; 3570;
   3572; 3573; 3575; 3577; 3578; 3580; 3582; 3583; 3585; 3586; 3588; 3590;
   3591; 3593; 3595; 3596; 3598; 3599; 3601; 3603; 3604; 3606; 3608; 3609;
   3611; 3612; 3614; 3616; 3617; 3619; 3621; 3622; 3624; 3625; 3627; 3629;
   3630; 3632; 3634; 3635; 3637; 3638; 3640; 3642; 3643; 3645; 3647; 3648;
   3650; 3651; 3653; 3655; 3656; 3658; 3660; 3661; 3663; 3664; 3666; 3668;
   3669; 3671; 3673; 3674; 3676; 3677; 3679; 3681; 3682; 3684; 3686; 3687;
   3689; 3690; 3692; 3694; 3695; 3697; 3699; 3700; 3701; 3702; 3704; 3706;
   3707; 3709; 3711; 3712; 3714; 3715; 3717; 3719; 3720; 3722; 3724; 3725;
   3727; 3728; 3730; 3732; 3733; 3735; 3737; 3738; 3740; 3741; 3743; 3745;
   3746; 3748; 3749; 3751; 3753; 3754; 3756; 3758; 3759; 3761; 3762; 3764;
   3766; 3767; 3769; 3771; 3772; 3774; 3775; 3777; 3779; 3780; 3782; 3784;
   3785; 3787; 3788; 3790; 3792; 3793; 3795; 3797; 3798; 3800; 3801; 3803;
   3805; 3806; 3808; 3810; 3811; 3813; 3814; 3816; 3818; 3819; 3821; 3823;
   3824; 3826; 3827; 3829; 3831; 3832; 3834; 3836; 3837; 3839; 3840; 3842;
   3844; 3845; 3847; 3849; 3850; 3852; 3853], (p384_comb4_body "mul"));
  (24, "N", "nmul2", "0", ["PB_n1"], ["xR"; "f1n"; "PP"; "f1n"],
   [("PB_n1",("sp",1648)); ("xR",("x28",96)); ("f1n",("x28",432));
   ("PP",("x28",336))], [1900; 1902; 1905; 1908; 1910; 1913; 1916; 1918; 1921;
   1924; 1927; 1929; 1932; 1935; 1937; 1940; 1943; 1945; 1948; 1951; 1953;
   1956; 1959; 1961; 1964; 1967; 1970; 1972; 1975; 1978; 1980; 1983; 1986;
   1988; 1991; 1994; 1996; 1999; 2002; 2004; 2007; 2010; 2013; 2015; 2018;
   2021; 2023; 2026; 2029; 2031; 2034; 2037; 2039; 2042; 2045; 2047; 2050;
   2053; 2056; 2058; 2061; 2064; 2066; 2069; 2072; 2074; 2077; 2080; 2082;
   2085; 2088; 2090; 2093; 2096; 2099; 2101; 2104; 2107; 2109; 2112; 2115;
   2117; 2120; 2123; 2125; 2128; 2131; 2133; 2136; 2139; 2142; 2144; 2147;
   2150; 2152; 2155; 2158; 2160; 2163; 2166; 2168; 2171; 2174; 2176; 2179;
   2182; 2185; 2187; 2190; 2193; 2195; 2198; 2201; 2203; 2206; 2209; 2211;
   2214; 2217; 2219; 2222; 2225; 2228; 2230; 2233; 2236; 2238; 2241; 2244;
   2246; 2249; 2252; 2254; 2257; 2260; 2262; 2265; 2268; 2271; 2273; 2276;
   2279; 2282; 2285; 2287; 2290; 2293; 2296; 2299; 2302; 2304; 2307; 2310;
   2313; 2316; 2319; 2322; 2324; 2327; 2330; 2333; 2336; 2339; 2342; 2344;
   2347; 2350; 2353; 2356; 2359; 2362; 2364; 2367; 2370; 2373; 2376; 2379;
   2381; 2384; 2387; 2390; 2393; 2396; 2399; 2401; 2404; 2407; 2410; 2413;
   2416; 2419; 2421; 2424; 2427; 2430; 2433; 2436; 2439; 2441; 2444; 2447;
   2450; 2453; 2456; 2458; 2461; 2464; 2467; 2470; 2473; 2476; 2478; 2481;
   2484; 2487; 2490; 2493; 2496; 2498; 2501; 2504; 2507; 2510; 2513; 2516;
   2518; 2521; 2524; 2527; 2530; 2533; 2535; 2538; 2541; 2544; 2547; 2550;
   2553; 2555; 2558; 2562; 2565; 2568; 2572; 2575; 2578; 2582; 2585; 2588;
   2592; 2595; 2597; 2598; 2599; 2600; 2601; 2602; 2603; 2606; 2609; 2613;
   2616; 2619; 2623; 2626; 2629; 2633; 2636; 2639; 2643; 2645; 2648; 2650;
   2653; 2656; 2658; 2661; 2663; 2666; 2669; 2671; 2674; 2676; 2679; 2682;
   2684; 2687; 2689; 2692; 2695; 2697; 2700; 2702; 2705; 2708; 2710; 2713;
   2715; 2718; 2721; 2723; 2726; 2728; 2731; 2734; 2736; 2739; 2741; 2744;
   2747; 2749; 2752; 2754; 2757; 2760; 2762; 2765; 2767; 2770; 2773; 2775;
   2778; 2780; 2783; 2786; 2788; 2791; 2793; 2796; 2799; 2801; 2804; 2806;
   2809; 2812; 2814; 2817; 2819; 2822; 2825; 2827; 2830; 2832; 2835; 2838;
   2840; 2843; 2845; 2848; 2851; 2853; 2856; 2858; 2861; 2864; 2866; 2869;
   2871; 2874; 2877], []);
  (25, "G", "red12", "0", ["n1"], ["PB_n1"], [("n1",("x28",288));
   ("PB_n1",("sp",1648))], [3855; 3857; 3858; 3860; 3861; 3863; 3864; 3866;
   3867; 3869; 3870; 3872; 3873; 3875; 3876; 3878; 3880; 3881; 3883; 3884;
   3886; 3887; 3889; 3890; 3892; 3893; 3895; 3896; 3898; 3899; 3901; 3902;
   3904; 3905; 3907; 3909; 3910; 3912; 3913; 3915; 3916; 3918; 3919; 3921;
   3922; 3924; 3925; 3927; 3928; 3930; 3931; 3933; 3935; 3936; 3938; 3939;
   3941; 3942; 3944; 3945; 3947; 3948; 3950; 3951; 3953; 3954; 3956; 3957;
   3959; 3960; 3962; 3964; 3965; 3967; 3968; 3970; 3971; 3973; 3974; 3976;
   3977; 3979; 3980; 3982; 3983; 3985; 3986; 3988; 3990; 3991; 3993],
   (p384_comb4_body "red12"));
  (26, "G", "red12", "1", ["P3"], ["PB_n1"], [("P3",("x28",144));
   ("PB_n1",("sp",1648))], [3002; 3004; 3005; 3007; 3008; 3010; 3011; 3013;
   3014; 3016; 3017; 3019; 3021; 3022; 3024; 3025; 3027; 3028; 3030; 3031;
   3033; 3034; 3036; 3037; 3039; 3040; 3042; 3043; 3045; 3046; 3048; 3050;
   3051; 3053; 3054; 3056; 3057; 3059; 3060; 3062; 3063; 3065; 3066; 3068;
   3069; 3071; 3072; 3074; 3076; 3077; 3079; 3080; 3082; 3083; 3085; 3086;
   3088; 3089; 3091; 3092; 3094; 3095; 3097; 3098; 3100; 3101; 3103; 3105;
   3106; 3108; 3109; 3111; 3112; 3114; 3115; 3117; 3118; 3120; 3121; 3123;
   3124; 3126; 3127; 3129; 3131; 3132; 3134; 3135; 3137; 3138; 3140],
   (p384_comb4_body "red12"));
  (27, "N", "nph1", "mul", ["CB_xU"], ["nAR"; "f1n"; "nBR"; "f1n"],
   [("CB_xU",("sp",8688)); ("nAR",("x28",288)); ("f1n",("x28",432));
   ("nBR",("x28",384))], [2881; 2883; 2886; 2889; 2891; 2894; 2896; 2899; 2902;
   2904; 2907; 2909; 2912; 2915; 2917; 2920; 2922; 2925; 2928; 2930; 2933;
   2935; 2938; 2941; 2943; 2946; 2948; 2951; 2954; 2956; 2959; 2961; 2964;
   2967; 2969; 2972; 2975; 2977; 2980; 2982; 2985; 2988; 2990; 2993; 2995;
   2998; 2999; 3000; 3001; 3003; 3006; 3009; 3012; 3015; 3018; 3020; 3023;
   3026; 3029; 3032; 3035; 3038; 3041; 3044; 3047; 3049; 3052; 3055; 3058;
   3061; 3064; 3067; 3070; 3073; 3075; 3078; 3081; 3084; 3087; 3090; 3093;
   3096; 3099; 3102; 3104; 3107; 3110; 3113; 3116; 3119; 3122; 3125; 3128;
   3130; 3133; 3136; 3139; 3142; 3145; 3147; 3150; 3152; 3155; 3158; 3160;
   3163; 3165; 3168; 3171; 3173; 3176; 3178; 3181; 3184; 3186; 3189; 3191;
   3194; 3197; 3199; 3202; 3204; 3207; 3210; 3212; 3215; 3217; 3220; 3223;
   3225; 3228; 3230; 3233; 3236; 3238; 3241; 3243; 3246; 3249; 3251; 3254;
   3256; 3259; 3262; 3264; 3267; 3269; 3272; 3275; 3277; 3280; 3282; 3285;
   3288; 3290; 3293; 3295; 3298; 3301; 3303; 3306; 3308; 3311; 3314; 3316;
   3319; 3321; 3324; 3327; 3329; 3332; 3334; 3337; 3340; 3342; 3345; 3347;
   3350; 3353; 3355; 3358; 3360; 3363; 3366; 3368; 3371; 3373; 3376; 3379;
   3381; 3384; 3386; 3389; 3392; 3394; 3397; 3399; 3402; 3405; 3407; 3410;
   3412; 3415; 3418; 3420; 3423; 3425; 3428; 3431; 3433; 3436; 3438; 3441;
   3444; 3446; 3449; 3451; 3454; 3457; 3459; 3462; 3464; 3467; 3470; 3472;
   3475; 3477; 3480; 3483; 3485; 3488; 3490; 3493; 3496; 3498; 3501; 3503;
   3506; 3509; 3511; 3514; 3516; 3519; 3522; 3524; 3527; 3529; 3532; 3535;
   3537; 3540; 3542; 3545; 3548; 3550; 3553; 3555; 3558; 3561; 3563; 3566;
   3568; 3571; 3574; 3576; 3579; 3581; 3584; 3587; 3589; 3592; 3594; 3597;
   3600; 3602; 3605; 3607; 3610; 3613; 3615; 3618; 3620; 3623; 3626; 3628;
   3631; 3633; 3636; 3639; 3641; 3644; 3646; 3649; 3652; 3654; 3657; 3659;
   3662; 3665; 3667; 3670; 3672; 3675; 3678; 3680; 3683; 3685; 3688; 3691;
   3693; 3696; 3698], []);
  (28, "N", "nph2", "sqr", ["PB_xU"], ["CB_xU"; "mU"; "mV"],
   [("PB_xU",("sp",1440)); ("CB_xU",("sp",8688)); ("mU",("x28",240));
   ("mV",("x28",96))], (p384_comb4_runs [3703,1; 3705,1; 3708,1; 3710,1;
   3713,1; 3716,1; 3718,1; 3721,1; 3723,1; 3726,1; 3729,1; 3731,1; 3734,1;
   3736,1; 3739,1; 3742,1; 3744,1; 3747,1; 3750,1; 3752,1; 3755,1; 3757,1;
   3760,1; 3763,1; 3765,1; 3768,1; 3770,1; 3773,1; 3776,1; 3778,1; 3781,1;
   3783,1; 3786,1; 3789,1; 3791,1; 3794,1; 3796,1; 3799,1; 3802,1; 3804,1;
   3807,1; 3809,1; 3812,1; 3815,1; 3817,1; 3820,1; 3822,1; 3825,1; 3828,1;
   3830,1; 3833,1; 3835,1; 3838,1; 3841,1; 3843,1; 3846,1; 3848,1; 3851,1;
   3854,1; 3856,1; 3859,1; 3862,1; 3865,1; 3868,1; 3871,1; 3874,1; 3877,1;
   3879,1; 3882,1; 3885,1; 3888,1; 3891,1; 3894,1; 3897,1; 3900,1; 3903,1;
   3906,1; 3908,1; 3911,1; 3914,1; 3917,1; 3920,1; 3923,1; 3926,1; 3929,1;
   3932,1; 3934,1; 3937,1; 3940,1; 3943,1; 3946,1; 3949,1; 3952,1; 3955,1;
   3958,1; 3961,1; 3963,1; 3966,1; 3969,1; 3972,1; 3975,1; 3978,1; 3981,1;
   3984,1; 3987,1; 3989,1; 3992,1; 3994,180]), []);
  (29, "G", "red13", "0", ["xU"], ["PB_xU"], [("xU",("sp",0));
   ("PB_xU",("sp",1440))], [4223; 4225; 4226; 4228; 4229; 4231; 4232; 4234;
   4235; 4237; 4238; 4240; 4242; 4243; 4245; 4246; 4248; 4249; 4251; 4252;
   4254; 4255; 4257; 4258; 4260; 4262; 4263; 4265; 4266; 4268; 4269; 4271;
   4272; 4274; 4275; 4277; 4278; 4280; 4282; 4283; 4285; 4286; 4288; 4289;
   4291; 4292; 4294; 4295; 4297; 4298; 4300; 4302; 4303; 4305; 4306; 4308;
   4309; 4311; 4312; 4314; 4315; 4317; 4318; 4320; 4322; 4323; 4325; 4326;
   4328; 4329; 4331; 4332; 4334; 4335; 4337; 4338; 4340; 4342; 4343; 4345;
   4346; 4348; 4349; 4351; 4352; 4354; 4355; 4357; 4358; 4360; 4362; 4363],
   (p384_comb4_body "red13"));
  (30, "G", "red13", "1", ["xV"], ["PB_xU"], [("xV",("sp",96));
   ("PB_xU",("sp",1440))], [4365; 4366; 4368; 4369; 4371; 4372; 4374; 4375;
   4377; 4378; 4380; 4382; 4383; 4385; 4386; 4388; 4389; 4391; 4392; 4394;
   4395; 4397; 4398; 4400; 4402; 4403; 4405; 4406; 4408; 4409; 4411; 4412;
   4414; 4415; 4417; 4418; 4420; 4422; 4423; 4425; 4426; 4428; 4429; 4431;
   4432; 4434; 4435; 4437; 4438; 4440; 4442; 4443; 4445; 4446; 4448; 4449;
   4451; 4452; 4454; 4455; 4457; 4458; 4460; 4462; 4463; 4465; 4466; 4468;
   4469; 4471; 4472; 4474; 4475; 4477; 4478; 4480; 4482; 4483; 4485; 4486;
   4488; 4489; 4491; 4492; 4494; 4495; 4497; 4498; 4500; 4502; 4503; 4505],
   (p384_comb4_body "red13"));
  (31, "G", "sub", "0", ["nUn"], ["n1"; "xU"], [("nUn",("x28",384));
   ("n1",("x28",288)); ("xU",("sp",0))], (p384_comb4_runs [4506,1; 4508,3;
   4512,2; 4515,2; 4518,3; 4522,2; 4525,2; 4528,3; 4532,2; 4535,2; 4538,3;
   4542,2]), (p384_comb4_body "sub"));
  (32, "N", "nph1", "mul", ["CB_yU"], ["yR"; "P3"; "yR"; "P3"],
   [("CB_yU",("sp",8688)); ("yR",("x30",0)); ("P3",("x28",144))], [4174; 4175;
   4176; 4177; 4178; 4179; 4180; 4181; 4182; 4183; 4184; 4185; 4186; 4187;
   4188; 4189; 4190; 4191; 4192; 4193; 4194; 4195; 4196; 4197; 4198; 4199;
   4200; 4201; 4202; 4203; 4204; 4205; 4206; 4207; 4208; 4209; 4210; 4211;
   4212; 4213; 4214; 4215; 4216; 4217; 4218; 4219; 4220; 4221; 4222; 4224;
   4227; 4230; 4233; 4236; 4239; 4241; 4244; 4247; 4250; 4253; 4256; 4259;
   4261; 4264; 4267; 4270; 4273; 4276; 4279; 4281; 4284; 4287; 4290; 4293;
   4296; 4299; 4301; 4304; 4307; 4310; 4313; 4316; 4319; 4321; 4324; 4327;
   4330; 4333; 4336; 4339; 4341; 4344; 4347; 4350; 4353; 4356; 4359; 4361;
   4364; 4367; 4370; 4373; 4376; 4379; 4381; 4384; 4387; 4390; 4393; 4396;
   4399; 4401; 4404; 4407; 4410; 4413; 4416; 4419; 4421; 4424; 4427; 4430;
   4433; 4436; 4439; 4441; 4444; 4447; 4450; 4453; 4456; 4459; 4461; 4464;
   4467; 4470; 4473; 4476; 4479; 4481; 4484; 4487; 4490; 4493; 4496; 4499;
   4501; 4504; 4507; 4511; 4514; 4517; 4521; 4524; 4527; 4531; 4534; 4537;
   4541; 4544; 4545; 4546; 4547; 4548; 4549; 4550; 4552; 4555; 4559; 4562;
   4565; 4569; 4572; 4575; 4579; 4582; 4585; 4589; 4592; 4595; 4599; 4602;
   4605; 4609; 4612; 4615; 4619; 4622; 4625; 4629; 4632; 4635; 4639; 4642;
   4645; 4648; 4652; 4655; 4658; 4662; 4665; 4668; 4672; 4675; 4678; 4681;
   4684; 4687; 4690; 4692; 4695; 4698; 4700; 4703; 4706; 4708; 4711; 4714;
   4716; 4719; 4721; 4724; 4727; 4729; 4732; 4735; 4737; 4740; 4743; 4745;
   4748; 4751; 4753; 4756; 4759; 4761; 4764; 4766; 4769; 4772; 4774; 4777;
   4780; 4782; 4785; 4788; 4790; 4793; 4796; 4798; 4801; 4804; 4806; 4809;
   4811; 4814; 4817; 4819; 4822; 4825; 4827; 4830; 4833; 4835; 4838; 4841;
   4843; 4846; 4849; 4851; 4854; 4856; 4859; 4862; 4864; 4867; 4870; 4872;
   4875; 4878; 4880; 4883; 4886; 4888; 4891; 4894; 4896; 4899; 4901; 4904;
   4907; 4909; 4912], []);
  (33, "N", "nph2", "mul", ["PB_yU"], ["CB_yU"; "mU"; "nUn"; "mV"; "nVn"],
   [("PB_yU",("sp",1440)); ("CB_yU",("sp",8688)); ("mU",("x28",240));
   ("nUn",("x28",384)); ("mV",("x28",96)); ("nVn",("x30",96))], [4916; 4919;
   4922; 4924; 4927; 4930; 4932; 4935; 4938; 4940; 4943; 4946; 4948; 4949;
   4950; 4951; 4952; 4953; 4954; 4955; 4956; 4957; 4958; 4959; 4960; 4961;
   4962; 4963; 4964; 4965; 4966; 4967; 4968; 4969; 4970; 4971; 4972; 4973;
   4974; 4975; 4976; 4977; 4978; 4979; 4980; 4981; 4982; 4983; 4984; 4985;
   4986; 4989; 4992; 4995; 4998; 5000; 5003; 5006; 5009; 5012; 5014; 5017;
   5020; 5023; 5026; 5028; 5031; 5033; 5036; 5039; 5041; 5044; 5046; 5049;
   5052; 5054; 5057; 5059; 5062; 5065; 5067; 5070; 5073; 5075; 5078; 5080;
   5083; 5086; 5088; 5091; 5093; 5096; 5099; 5101; 5104; 5106; 5109; 5112;
   5114; 5117; 5119; 5122; 5125; 5127; 5130; 5132; 5135; 5138; 5140; 5143;
   5146; 5148; 5151; 5153; 5156; 5159; 5161; 5164; 5166; 5169; 5172; 5174;
   5177; 5179; 5182; 5185; 5187; 5190; 5192; 5195; 5198; 5200; 5203; 5205;
   5208; 5211; 5213; 5216; 5219; 5221; 5224; 5226; 5229; 5232; 5234; 5237;
   5239; 5242; 5245; 5247; 5250; 5252; 5255; 5258; 5260; 5263; 5265; 5268;
   5271; 5273; 5276; 5278; 5281; 5284; 5286; 5289; 5292; 5294; 5297; 5299;
   5302; 5305; 5307; 5310; 5312; 5315; 5318; 5320; 5323; 5325; 5328; 5331;
   5333; 5336; 5338; 5341; 5344; 5346; 5349; 5351; 5354; 5357; 5359; 5362;
   5365; 5367; 5370; 5372; 5375; 5378; 5380; 5383; 5385; 5388; 5391; 5393;
   5396; 5398; 5401; 5404; 5406; 5409; 5411; 5414; 5417; 5419; 5422; 5424;
   5427; 5430; 5432; 5435; 5438; 5440; 5443; 5445; 5448; 5451; 5453; 5456;
   5458; 5461; 5464; 5466; 5469; 5471; 5474; 5477; 5479; 5482; 5484; 5487;
   5490; 5492; 5495; 5498; 5500; 5503; 5505; 5508; 5511; 5513; 5516; 5518;
   5521; 5524; 5526; 5529; 5531; 5534; 5537; 5539; 5542; 5544; 5547; 5550;
   5552; 5555; 5557; 5560; 5563; 5565; 5568; 5571; 5573; 5576; 5578; 5581;
   5584; 5586; 5589; 5591; 5594; 5597; 5599; 5602; 5604; 5607; 5610; 5612;
   5615; 5617; 5620; 5623; 5625; 5628; 5630; 5633; 5636; 5638; 5641; 5644;
   5646; 5649; 5651; 5654; 5657; 5659; 5662; 5664; 5667; 5670; 5672; 5675;
   5677; 5680; 5683; 5685; 5688; 5690; 5693; 5696; 5698; 5701; 5703; 5706;
   5709; 5711; 5714; 5717; 5719; 5722; 5724; 5727; 5730; 5732; 5735; 5737;
   5738; 5739; 5740; 5741; 5742; 5743; 5744; 5745; 5746; 5747; 5748; 5749;
   5750; 5751; 5752; 5753; 5754; 5755; 5756; 5757; 5758; 5759; 5760; 5761;
   5762; 5763; 5764; 5765; 5766; 5767; 5768; 5769; 5770; 5771; 5772; 5773;
   5774; 5775; 5776; 5777; 5778; 5779; 5780; 5781; 5782; 5783; 5784; 5785;
   5786; 5787; 5788; 5789; 5790; 5791; 5792; 5793; 5794; 5795; 5796; 5797;
   5798; 5799; 5800; 5801; 5802; 5803; 5804; 5805; 5806; 5807], []);
  (34, "G", "red13", "0", ["yU"], ["PB_yU"], [("yU",("sp",48));
   ("PB_yU",("sp",1440))], (p384_comb4_runs [5808,92]), (p384_comb4_body
   "red13"));
  (35, "G", "red13", "1", ["yV"], ["PB_yU"], [("yV",("sp",144));
   ("PB_yU",("sp",1440))], (p384_comb4_runs [5900,92]), (p384_comb4_body
   "red13"));
  (36, "G", "sub", "0", ["nVn"], ["n1"; "xV"], [("nVn",("x30",96));
   ("n1",("x28",288)); ("xV",("sp",96))], (p384_comb4_runs [4551,1; 4553,2;
   4556,3; 4560,2; 4563,2; 4566,3; 4570,2; 4573,2; 4576,3; 4580,2; 4583,2;
   4586,3]), (p384_comb4_body "sub"));
  (37, "G", "sub", "0", ["l_d"], ["xV"; "xU"], [("l_d",("sp",288));
   ("xV",("sp",96)); ("xU",("sp",0))], (p384_comb4_runs [4590,2; 4593,2;
   4596,3; 4600,2; 4603,2; 4606,3; 4610,2; 4613,2; 4616,3; 4620,2; 4623,2;
   4626,2]), (p384_comb4_body "sub"));
  (38, "G", "sub", "0", ["l_e"], ["yV"; "yU"], [("l_e",("sp",336));
   ("yV",("sp",144)); ("yU",("sp",48))], (p384_comb4_runs [5992,27]),
   (p384_comb4_body "sub"));
  (39, "G", "sqr", "0", ["l_q"], ["l_d"], [("l_q",("sp",384));
   ("l_d",("sp",288))], [4683; 4685; 4686; 4688; 4689; 4691; 4693; 4694; 4696;
   4697; 4699; 4701; 4702; 4704; 4705; 4707; 4709; 4710; 4712; 4713; 4715;
   4717; 4718; 4720; 4722; 4723; 4725; 4726; 4728; 4730; 4731; 4733; 4734;
   4736; 4738; 4739; 4741; 4742; 4744; 4746; 4747; 4749; 4750; 4752; 4754;
   4755; 4757; 4758; 4760; 4762; 4763; 4765; 4767; 4768; 4770; 4771; 4773;
   4775; 4776; 4778; 4779; 4781; 4783; 4784; 4786; 4787; 4789; 4791; 4792;
   4794; 4795; 4797; 4799; 4800; 4802; 4803; 4805; 4807; 4808; 4810; 4812;
   4813; 4815; 4816; 4818; 4820; 4821; 4823; 4824; 4826; 4828; 4829; 4831;
   4832; 4834; 4836; 4837; 4839; 4840; 4842; 4844; 4845; 4847; 4848; 4850;
   4852; 4853; 4855; 4857; 4858; 4860; 4861; 4863; 4865; 4866; 4868; 4869;
   4871; 4873; 4874; 4876; 4877; 4879; 4881; 4882; 4884; 4885; 4887; 4889;
   4890; 4892; 4893; 4895; 4897; 4898; 4900; 4902; 4903; 4905; 4906; 4908;
   4910; 4911; 4913; 4914; 4915; 4917; 4918; 4920; 4921; 4923; 4925; 4926;
   4928; 4929; 4931; 4933; 4934; 4936; 4937; 4939; 4941; 4942; 4944; 4945;
   4947], (p384_comb4_body "sqr"));
  (40, "G", "mul", "0", ["l_ZZ"], ["W"; "l_d"], [("l_ZZ",("x0",96));
   ("W",("sp",192)); ("l_d",("sp",288))], [5024; 5025; 5027; 5029; 5030; 5032;
   5034; 5035; 5037; 5038; 5040; 5042; 5043; 5045; 5047; 5048; 5050; 5051;
   5053; 5055; 5056; 5058; 5060; 5061; 5063; 5064; 5066; 5068; 5069; 5071;
   5072; 5074; 5076; 5077; 5079; 5081; 5082; 5084; 5085; 5087; 5089; 5090;
   5092; 5094; 5095; 5097; 5098; 5100; 5102; 5103; 5105; 5107; 5108; 5110;
   5111; 5113; 5115; 5116; 5118; 5120; 5121; 5123; 5124; 5126; 5128; 5129;
   5131; 5133; 5134; 5136; 5137; 5139; 5141; 5142; 5144; 5145; 5147; 5149;
   5150; 5152; 5154; 5155; 5157; 5158; 5160; 5162; 5163; 5165; 5167; 5168;
   5170; 5171; 5173; 5175; 5176; 5178; 5180; 5181; 5183; 5184; 5186; 5188;
   5189; 5191; 5193; 5194; 5196; 5197; 5199; 5201; 5202; 5204; 5206; 5207;
   5209; 5210; 5212; 5214; 5215; 5217; 5218; 5220; 5222; 5223; 5225; 5227;
   5228; 5230; 5231; 5233; 5235; 5236; 5238; 5240; 5241; 5243; 5244; 5246;
   5248; 5249; 5251; 5253; 5254; 5256; 5257; 5259; 5261; 5262; 5264; 5266;
   5267; 5269; 5270; 5272; 5274; 5275; 5277; 5279; 5280; 5282; 5283; 5285;
   5287; 5288; 5290; 5291; 5293; 5295; 5296; 5298; 5300; 5301; 5303; 5304;
   5306; 5308; 5309; 5311; 5313; 5314; 5316; 5317; 5319; 5321; 5322; 5324;
   5326; 5327; 5329; 5330; 5332; 5334; 5335; 5337; 5339; 5340; 5342; 5343;
   5345; 5347; 5348; 5350; 5352; 5353; 5355; 5356; 5358; 5360; 5361; 5363;
   5364; 5366; 5368; 5369; 5371; 5373; 5374; 5376; 5377; 5379],
   (p384_comb4_body "mul"));
  (41, "G", "half", "0", ["l_c"], ["l_q"], [("l_c",("sp",432));
   ("l_q",("sp",384))], [4987; 4988; 4990; 4991; 4993; 4994; 4996; 4997; 4999;
   5001; 5002; 5004; 5005; 5007; 5008; 5010; 5011; 5013; 5015; 5016; 5018;
   5019; 5021; 5022], (p384_comb4_body "half"));
  (42, "G", "add", "0", ["l_sU"], ["xU"; "xV"], [("l_sU",("sp",336));
   ("xU",("sp",0)); ("xV",("sp",96))], (p384_comb4_runs [4628,1; 4630,2;
   4633,2; 4636,3; 4640,2; 4643,2; 4646,2; 4649,3; 4653,2; 4656,2; 4659,3;
   4663,2; 4666,2; 4669,3; 4673,2; 4676,2; 4679,2; 4682,1]), (p384_comb4_body
   "add"));
  (43, "G", "mul", "0", ["l_t1"], ["l_c"; "l_sU"], [("l_t1",("sp",384));
   ("l_c",("sp",432)); ("l_sU",("sp",336))], [5381; 5382; 5384; 5386; 5387;
   5389; 5390; 5392; 5394; 5395; 5397; 5399; 5400; 5402; 5403; 5405; 5407;
   5408; 5410; 5412; 5413; 5415; 5416; 5418; 5420; 5421; 5423; 5425; 5426;
   5428; 5429; 5431; 5433; 5434; 5436; 5437; 5439; 5441; 5442; 5444; 5446;
   5447; 5449; 5450; 5452; 5454; 5455; 5457; 5459; 5460; 5462; 5463; 5465;
   5467; 5468; 5470; 5472; 5473; 5475; 5476; 5478; 5480; 5481; 5483; 5485;
   5486; 5488; 5489; 5491; 5493; 5494; 5496; 5497; 5499; 5501; 5502; 5504;
   5506; 5507; 5509; 5510; 5512; 5514; 5515; 5517; 5519; 5520; 5522; 5523;
   5525; 5527; 5528; 5530; 5532; 5533; 5535; 5536; 5538; 5540; 5541; 5543;
   5545; 5546; 5548; 5549; 5551; 5553; 5554; 5556; 5558; 5559; 5561; 5562;
   5564; 5566; 5567; 5569; 5570; 5572; 5574; 5575; 5577; 5579; 5580; 5582;
   5583; 5585; 5587; 5588; 5590; 5592; 5593; 5595; 5596; 5598; 5600; 5601;
   5603; 5605; 5606; 5608; 5609; 5611; 5613; 5614; 5616; 5618; 5619; 5621;
   5622; 5624; 5626; 5627; 5629; 5631; 5632; 5634; 5635; 5637; 5639; 5640;
   5642; 5643; 5645; 5647; 5648; 5650; 5652; 5653; 5655; 5656; 5658; 5660;
   5661; 5663; 5665; 5666; 5668; 5669; 5671; 5673; 5674; 5676; 5678; 5679;
   5681; 5682; 5684; 5686; 5687; 5689; 5691; 5692; 5694; 5695; 5697; 5699;
   5700; 5702; 5704; 5705; 5707; 5708; 5710; 5712; 5713; 5715; 5716; 5718;
   5720; 5721; 5723; 5725; 5726; 5728; 5729; 5731; 5733; 5734; 5736],
   (p384_comb4_body "mul"));
  (44, "G", "add", "0", ["l_sY"], ["yU"; "yV"], [("l_sY",("x28",0));
   ("yU",("sp",48)); ("yV",("sp",144))], (p384_comb4_runs [6019,38]),
   (p384_comb4_body "add"));
  (45, "G", "mul", "0", ["l_u"], ["l_d"; "l_sY"], [("l_u",("x28",96));
   ("l_d",("sp",288)); ("l_sY",("x28",0))], (p384_comb4_runs [6223,220]),
   (p384_comb4_body "mul"));
  (46, "G", "sqr", "0", ["l_e2"], ["l_e"], [("l_e2",("x28",48));
   ("l_e",("sp",336))], (p384_comb4_runs [6057,166]), (p384_comb4_body "sqr"));
  (47, "G", "sub", "0", ["l_X0"], ["l_e2"; "l_t1"], [("l_X0",("sp",288));
   ("l_e2",("x28",48)); ("l_t1",("sp",384))], (p384_comb4_runs [6443,27]),
   (p384_comb4_body "sub"));
  (48, "G", "sub", "0", ["l_XX"], ["l_X0"; "l_t1"], [("l_XX",("x0",0));
   ("l_X0",("sp",288)); ("l_t1",("sp",384))], (p384_comb4_runs [6470,27]),
   (p384_comb4_body "sub"));
  (49, "G", "mul", "0", ["l_o"], ["l_u"; "l_c"], [("l_o",("sp",384));
   ("l_u",("x28",96)); ("l_c",("sp",432))], (p384_comb4_runs [6524,220]),
   (p384_comb4_body "mul"));
  (50, "G", "sub", "0", ["l_Xt"], ["l_XX"; "l_t1"], [("l_Xt",("sp",288));
   ("l_XX",("x0",0)); ("l_t1",("sp",384))], (p384_comb4_runs [6497,27]),
   (p384_comb4_body "sub"));
  (51, "G", "mul", "0", ["l_Y0"], ["l_e"; "l_Xt"], [("l_Y0",("sp",432));
   ("l_e",("sp",336)); ("l_Xt",("sp",288))], (p384_comb4_runs [6744,220]),
   (p384_comb4_body "mul"));
  (52, "G", "add", "0", ["l_YY"], ["l_Y0"; "l_o"], [("l_YY",("sp",288));
   ("l_Y0",("sp",432)); ("l_o",("sp",384))], (p384_comb4_runs [6964,38]),
   (p384_comb4_body "add"))]
 (replicate 0 7001)
 [(1,[("sp",288,6,8)]); (2,[("sp",384,6,8)]); (3,[("x28",432,6,8);
  ("x28",144,6,8); ("x28",336,6,8)]); (4,[("x30",240,6,8); ("x28",48,6,8);
  ("sp",8688,54,8); ("x30",96,6,8); ("x30",144,6,8)]); (6,[("sp",1440,13,16);
  ("sp",1448,13,16)]); (7,[("x28",96,6,8)]); (9,[("sp",336,6,8)]);
  (10,[("sp",384,6,8)]); (11,[("x28",384,6,8)]); (12,[("x30",48,6,8);
  ("x28",240,6,8); ("x30",288,6,8); ("x30",192,6,8)]); (16,[("x28",48,6,8)]);
  (17,[("x28",144,6,8); ("x30",48,6,8)]); (18,[("x28",240,6,8)]);
  (19,[("x28",192,6,8); ("x30",96,6,8)]); (21,[("x30",0,6,8)]);
  (22,[("x28",0,6,8)]); (23,[("x28",336,6,8)]); (24,[("x28",96,6,8)]);
  (25,[("sp",1648,12,16); ("sp",1656,12,16)]); (27,[("x28",288,6,8);
  ("x28",384,6,8); ("x28",432,6,8)]); (28,[("sp",8688,54,8)]);
  (30,[("sp",1440,13,16); ("sp",1448,13,16)]); (32,[("x30",0,6,8);
  ("x28",144,6,8)]); (33,[("x28",240,6,8); ("x28",96,6,8); ("x28",384,6,8);
  ("x30",96,6,8); ("sp",8688,54,8)]); (35,[("sp",1440,13,16);
  ("sp",1448,13,16)]); (36,[("x28",288,6,8)]); (40,[("sp",192,6,8)]);
  (41,[("sp",384,6,8)]); (42,[("sp",0,6,8); ("sp",96,6,8)]);
  (43,[("sp",336,6,8)]); (44,[("sp",48,6,8); ("sp",144,6,8)]);
  (45,[("sp",288,6,8); ("x28",0,6,8)]); (47,[("x28",48,6,8)]);
  (48,[("sp",288,6,8)]); (49,[("sp",432,6,8); ("x28",96,6,8)]);
  (50,[("sp",384,6,8)]); (51,[("sp",336,6,8); ("sp",288,6,8)]);
  (52,[("sp",384,6,8); ("sp",432,6,8)])]
 []
 [("l_XX",("x0",0)); ("l_ZZ",("x0",96)); ("l_YY",("sp",288))];;

(* Region data of the G code of the entry segment (generated) *)

let comb4_entry_cloop_region =
  comb4_mk_region "comb4_entry_cloop_region" 0xef4 577
 [(0, "S", "comb4_entry_scan", "0", [], [], [], [2; 4; 6; 8; 9; 11; 13; 15; 16;
     18; 20;
   22; 23; 25; 27; 29; 31; 32; 34; 36; 38; 39; 41; 43; 45; 46; 48; 50; 52; 53;
   55; 57; 59; 61; 62; 64; 66; 68; 69; 71; 73; 75; 76; 78; 80; 82; 84; 85; 87;
   89; 91; 92; 94; 96; 98; 99; 101; 103; 105; 106; 108; 110; 112; 114; 115;
   117; 119; 121; 122; 124; 126; 128; 129; 131; 133; 135; 136; 138; 140; 142;
   144; 145; 147; 149; 151; 152; 154; 156; 158; 159; 161; 163; 165; 167; 168;
   170; 172; 174; 175; 177; 179; 181; 182; 184; 186; 188; 189; 191; 193; 195;
   197; 198; 200; 202; 204; 205; 207; 209; 211; 212; 214; 216; 218; 220; 221;
   223; 225; 227; 228; 230; 232; 234; 235; 237; 239; 241; 242; 244; 246; 248;
   250; 251; 253; 255; 257; 258; 260; 262; 264; 265; 267; 269; 271; 272; 274;
   276; 278; 280; 281; 283; 285; 287; 288; 290; 292; 294; 295; 297; 299; 301;
   303; 304; 306; 308; 310; 311; 313; 315; 317; 318; 320; 322; 324; 325; 327;
   329; 331; 333; 334; 336; 338; 340; 341; 343; 345; 347; 348; 350; 352; 354;
   355; 357; 359; 361; 363; 364; 366; 368; 370; 371; 373; 375; 377; 378; 380;
   382; 384; 386; 387; 389; 391; 393; 394; 396; 398; 400; 401; 403; 405; 407;
   408; 410; 412; 414; 416; 417; 419; 421; 423; 424; 426; 428; 430; 431; 433;
   435; 437; 439; 440; 442; 444; 446; 447; 449; 451; 453; 454; 456; 458; 460;
   461; 463; 465; 467; 469; 470; 472; 474; 476; 477; 479; 481; 483; 484; 486;
   488; 490; 491; 493; 495; 497; 499; 500; 502; 504; 506; 507; 509; 511; 513;
   514; 516; 518; 520; 522; 523; 525; 527; 529; 530; 532; 534; 536; 537; 539;
   541; 543; 544; 546; 548; 550; 552; 553; 555; 557; 559; 560; 562; 564; 566;
   567; 569; 571; 573; 574; 575; 576; 577], []);
  (1, "G", "sub", "0", ["D"], ["B1"; "B2"], [("D",("x28",64));
   ("B1",("x11",0)); ("B2",("x12",0))], [5; 7; 10; 12; 14; 17; 19; 21; 24; 26;
   28; 30; 33; 35; 37; 40; 42; 44; 47; 49; 51; 54; 56; 58; 60; 63; 65],
   (p384_comb4_body "sub"));
  (2, "G", "mul", "0", ["C"], ["A"; "D"], [("C",("x30",0)); ("A",("x29",0));
   ("D",("x28",64))], [67; 70; 72; 74; 77; 79; 81; 83; 86; 88; 90; 93; 95; 97;
   100; 102; 104; 107; 109; 111; 113; 116; 118; 120; 123; 125; 127; 130; 132;
   134; 137; 139; 141; 143; 146; 148; 150; 153; 155; 157; 160; 162; 164; 166;
   169; 171; 173; 176; 178; 180; 183; 185; 187; 190; 192; 194; 196; 199; 201;
   203; 206; 208; 210; 213; 215; 217; 219; 222; 224; 226; 229; 231; 233; 236;
   238; 240; 243; 245; 247; 249; 252; 254; 256; 259; 261; 263; 266; 268; 270;
   273; 275; 277; 279; 282; 284; 286; 289; 291; 293; 296; 298; 300; 302; 305;
   307; 309; 312; 314; 316; 319; 321; 323; 326; 328; 330; 332; 335; 337; 339;
   342; 344; 346; 349; 351; 353; 356; 358; 360; 362; 365; 367; 369; 372; 374;
   376; 379; 381; 383; 385; 388; 390; 392; 395; 397; 399; 402; 404; 406; 409;
   411; 413; 415; 418; 420; 422; 425; 427; 429; 432; 434; 436; 438; 441; 443;
   445; 448; 450; 452; 455; 457; 459; 462; 464; 466; 468; 471; 473; 475; 478;
   480; 482; 485; 487; 489; 492; 494; 496; 498; 501; 503; 505; 508; 510; 512;
   515; 517; 519; 521; 524; 526; 528; 531; 533; 535; 538; 540; 542; 545; 547;
   549; 551; 554; 556; 558; 561; 563; 565; 568; 570; 572], (p384_comb4_body
   "mul"))]
 (replicate 0 577)
 [(1,[("x11",0,6,8); ("x12",0,6,8)]); (2,[("x28",64,6,8); ("x29",0,6,8)])]
 []
 [];;

let comb4_entry_fcol_region =
  comb4_mk_region "comb4_entry_fcol_region" 0xcd8 651
 [(0, "G", "sub", "0", ["lB"], ["x1"; "x0"], [("lB",("sp",336));
   ("x1",("x2",48)); ("x0",("x2",0))], (p384_comb4_runs [519,27]),
   (p384_comb4_body "sub"));
  (1, "G", "sub", "0", ["LA"], ["x3"; "x2"], [("LA",("sp",432));
   ("x3",("x2",144)); ("x2",("x2",96))], (p384_comb4_runs [546,27]),
   (p384_comb4_body "sub"));
  (2, "G", "add", "0", ["X01"], ["x0"; "x1"], [("X01",("x28",0));
   ("x0",("x2",0)); ("x1",("x2",48))], (p384_comb4_runs [573,38]),
   (p384_comb4_body "add"));
  (3, "G", "add", "0", ["X23"], ["x2"; "x3"], [("X23",("x28",48));
   ("x2",("x2",96)); ("x3",("x2",144))], (p384_comb4_runs [611,38]),
   (p384_comb4_body "add"))]
 (replicate 0 651)
 []
 []
 [];;
