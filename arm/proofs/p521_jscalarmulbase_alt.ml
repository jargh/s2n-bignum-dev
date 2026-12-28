(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Fixed-base scalar multiplication for NIST P-521 (Jacobian coordinates), a *)
(* four-table signed comb (tables of 8, 8, 8 and 9 teeth at spacing 16, as   *)
(* the x86 p521_jscalarmulbase) with radix 2^58 field arithmetic, integer    *)
(* products on the general-purpose registers and sums and carries on NEON.   *)
(*                                                                           *)
(* The code is a main routine (the scalar mod n_521, its recoding into the   *)
(* index and sign bytes of the 64 lookups, the calls of cb_lookup and        *)
(* cb_main, the conversion of the result to normal form) and the local       *)
(* routines: cb_lookup (all the table lookups at once, by TBL on the byte    *)
(* planes of the table) and cb_main (the comb, column by column), which      *)
(* calls the comb leaves, cb_lin_bf, cb_lin1 and cb_lform. The local         *)
(* routines other than cb_main are proved in                                 *)
(* arm/proofs/utils/p521_hybrid_comb.ml and                                  *)
(* arm/proofs/utils/p521_hybrid_common.ml. cb_main is proved in segments     *)
(* (the preparation, the top column, the loop body for either parity of the  *)
(* rooms, the last column), each by stepping through its straight-line code  *)
(* with the local calls simulated by the routine theorems and the field      *)
(* values matched against the let-chains of the comb maths in                *)
(* arm/proofs/utils/p521_comb4_common.ml, whose P521_COMB_RESULT_NUM gives   *)
(* the result.                                                               *)
(*                                                                           *)
(* P521_JSCALARMULBASE_ALT_SUBROUTINE_SAFE (constant time and memory safety) *)
(* follows the same structure: the segments of cb_main, with the local calls *)
(* simulated by the SAFE theorems of the routines, are composed into cb_main *)
(* as an ABI subroutine, which is simulated in the same way in the main      *)
(* routine; the statement of the subroutine theorem is checked against the   *)
(* one that mk_safety_spec generates from the correctness theorem (with the  *)
(* table as a read-only object).                                             *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/utils/p521_radix58.ml";;
needs "arm/proofs/utils/p521_hybrid_comb.ml";;

(* Machine code of [0x800,0x2a80) of p521_jscalarmulbase_alt.o: the comb  *)
(* leaves, cb_lin_bf, cb_lin1, cb_lform and cb_main.                      *)

let p521_cbm_bytes_of_words ws =
  let b = Bytes.create (4 * List.length ws) in
  List.iteri (fun i w ->
    for k = 0 to 3 do
      Bytes.set b (4 * i + k) (Char.chr ((w lsr (8 * k)) land 255))
    done) ws;
  b;;

let p521_cbm_mc = define_word_list "p521_cbm_mc"
 (term_of_bytes (p521_cbm_bytes_of_words
[
  0xd2760043; (* 0x0000: eor x3, x2, #0x400 *)
  0xa9401825; (* 0x0004: ldp x5, x6, [x1] *)
  0xad749865; (* 0x0008: ldp q5, q6, [x3, #-368] *)
  0xa9412027; (* 0x000c: ldp x7, x8, [x1, #16] *)
  0xad75a067; (* 0x0010: ldp q7, q8, [x3, #-336] *)
  0xa9422829; (* 0x0014: ldp x9, x10, [x1, #32] *)
  0xa943302b; (* 0x0018: ldp x11, x12, [x1, #48] *)
  0xad76a869; (* 0x001c: ldp q9, q10, [x3, #-304] *)
  0xf940202d; (* 0x0020: ldr x13, [x1, #64] *)
  0xa9403c0e; (* 0x0024: ldp x14, x15, [x0] *)
  0xad77b06b; (* 0x0028: ldp q11, q12, [x3, #-272] *)
  0x9b057dd0; (* 0x002c: mul x16, x14, x5 *)
  0x3cd1006d; (* 0x0030: ldur q13, [x3, #-240] *)
  0x9bc57dce; (* 0x0034: umulh x14, x14, x5 *)
  0x9b067df1; (* 0x0038: mul x17, x15, x6 *)
  0x6f7a04a5; (* 0x003c: ushr v5.2d, v5.2d, #6 *)
  0x9bc67def; (* 0x0040: umulh x15, x15, x6 *)
  0x4ee684a5; (* 0x0044: add v5.2d, v5.2d, v6.2d *)
  0xa9294450; (* 0x0048: stp x16, x17, [x2, #-368] *)
  0xa92a3c4e; (* 0x004c: stp x14, x15, [x2, #-352] *)
  0x6f7a04e7; (* 0x0050: ushr v7.2d, v7.2d, #6 *)
  0xa9413c0e; (* 0x0054: ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* 0x0058: mul x16, x14, x7 *)
  0x4ee884e7; (* 0x005c: add v7.2d, v7.2d, v8.2d *)
  0x9bc77dce; (* 0x0060: umulh x14, x14, x7 *)
  0x6f7a0529; (* 0x0064: ushr v9.2d, v9.2d, #6 *)
  0x9b087df1; (* 0x0068: mul x17, x15, x8 *)
  0x9bc87def; (* 0x006c: umulh x15, x15, x8 *)
  0x4eea8529; (* 0x0070: add v9.2d, v9.2d, v10.2d *)
  0xa92b4450; (* 0x0074: stp x16, x17, [x2, #-336] *)
  0x6f7a056b; (* 0x0078: ushr v11.2d, v11.2d, #6 *)
  0xa92c3c4e; (* 0x007c: stp x14, x15, [x2, #-320] *)
  0xa9423c0e; (* 0x0080: ldp x14, x15, [x0, #32] *)
  0x4eec856b; (* 0x0084: add v11.2d, v11.2d, v12.2d *)
  0x9b097dd0; (* 0x0088: mul x16, x14, x9 *)
  0x6ef745ae; (* 0x008c: ushl v14.2d, v13.2d, v23.2d *)
  0x9bc97dce; (* 0x0090: umulh x14, x14, x9 *)
  0x9b0a7df1; (* 0x0094: mul x17, x15, x10 *)
  0x4ef9bdce; (* 0x0098: addp v14.2d, v14.2d, v25.2d *)
  0x9bca7def; (* 0x009c: umulh x15, x15, x10 *)
  0xa92d4450; (* 0x00a0: stp x16, x17, [x2, #-304] *)
  0x4ed979ad; (* 0x00a4: zip2 v13.2d, v13.2d, v25.2d *)
  0xa92e3c4e; (* 0x00a8: stp x14, x15, [x2, #-288] *)
  0x4eee856b; (* 0x00ac: add v11.2d, v11.2d, v14.2d *)
  0xa9433c0e; (* 0x00b0: ldp x14, x15, [x0, #48] *)
  0x9b0b7dd0; (* 0x00b4: mul x16, x14, x11 *)
  0x4eeb852f; (* 0x00b8: add v15.2d, v9.2d, v11.2d *)
  0x9bcb7dce; (* 0x00bc: umulh x14, x14, x11 *)
  0x4ee984e7; (* 0x00c0: add v7.2d, v7.2d, v9.2d *)
  0x9b0c7df1; (* 0x00c4: mul x17, x15, x12 *)
  0x9bcc7def; (* 0x00c8: umulh x15, x15, x12 *)
  0x4eeb84e7; (* 0x00cc: add v7.2d, v7.2d, v11.2d *)
  0xa92f4450; (* 0x00d0: stp x16, x17, [x2, #-272] *)
  0xa9303c4e; (* 0x00d4: stp x14, x15, [x2, #-256] *)
  0x4ee784a5; (* 0x00d8: add v5.2d, v5.2d, v7.2d *)
  0xf940200e; (* 0x00dc: ldr x14, [x0, #64] *)
  0x4ee5bca9; (* 0x00e0: addp v9.2d, v5.2d, v5.2d *)
  0x9b0d7dcf; (* 0x00e4: mul x15, x14, x13 *)
  0x9bcd7dce; (* 0x00e8: umulh x14, x14, x13 *)
  0x6e1940a5; (* 0x00ec: ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa931384f; (* 0x00f0: stp x15, x14, [x2, #-240] *)
  0x4ee58525; (* 0x00f4: add v5.2d, v9.2d, v5.2d *)
  0xa9453c0e; (* 0x00f8: ldp x14, x15, [x0, #80] *)
  0xcb0500f0; (* 0x00fc: sub x16, x7, x5 *)
  0x4efb84a5; (* 0x0100: add v5.2d, v5.2d, v27.2d *)
  0x9b107dd1; (* 0x0104: mul x17, x14, x16 *)
  0x9b507dce; (* 0x0108: smulh x14, x14, x16 *)
  0x4ee784a7; (* 0x010c: add v7.2d, v5.2d, v7.2d *)
  0xcb060110; (* 0x0110: sub x16, x8, x6 *)
  0x4ee684e6; (* 0x0114: add v6.2d, v7.2d, v6.2d *)
  0x9b107df3; (* 0x0118: mul x19, x15, x16 *)
  0x9b507def; (* 0x011c: smulh x15, x15, x16 *)
  0x4eef84a7; (* 0x0120: add v7.2d, v5.2d, v15.2d *)
  0xa94a5010; (* 0x0124: ldp x16, x20, [x0, #160] *)
  0x4ee884e7; (* 0x0128: add v7.2d, v7.2d, v8.2d *)
  0xcb090175; (* 0x012c: sub x21, x11, x9 *)
  0x9b157e16; (* 0x0130: mul x22, x16, x21 *)
  0x4eeb84a8; (* 0x0134: add v8.2d, v5.2d, v11.2d *)
  0x9b557e10; (* 0x0138: smulh x16, x16, x21 *)
  0xcb0a0195; (* 0x013c: sub x21, x12, x10 *)
  0x4eea8508; (* 0x0140: add v8.2d, v8.2d, v10.2d *)
  0x9b157e97; (* 0x0144: mul x23, x20, x21 *)
  0x4eee84a9; (* 0x0148: add v9.2d, v5.2d, v14.2d *)
  0x9b557e94; (* 0x014c: smulh x20, x20, x21 *)
  0xa9325c51; (* 0x0150: stp x17, x23, [x2, #-224] *)
  0x4eec8529; (* 0x0154: add v9.2d, v9.2d, v12.2d *)
  0xa933504e; (* 0x0158: stp x14, x20, [x2, #-208] *)
  0x4efa8529; (* 0x015c: add v9.2d, v9.2d, v26.2d *)
  0xa94b440e; (* 0x0160: ldp x14, x17, [x0, #176] *)
  0xcb0501b4; (* 0x0164: sub x20, x13, x5 *)
  0x4ed938a5; (* 0x0168: zip1 v5.2d, v5.2d, v25.2d *)
  0x9b147dd5; (* 0x016c: mul x21, x14, x20 *)
  0x9b547dce; (* 0x0170: smulh x14, x14, x20 *)
  0x4eed84a5; (* 0x0174: add v5.2d, v5.2d, v13.2d *)
  0xcb0601b4; (* 0x0178: sub x20, x13, x6 *)
  0x6f7d1406; (* 0x017c: usra v6.2d, v0.2d, #3 *)
  0x9b147e37; (* 0x0180: mul x23, x17, x20 *)
  0x9b547e31; (* 0x0184: smulh x17, x17, x20 *)
  0x6f7d1427; (* 0x0188: usra v7.2d, v1.2d, #3 *)
  0xa9345857; (* 0x018c: stp x23, x22, [x2, #-192] *)
  0x6f7d1448; (* 0x0190: usra v8.2d, v2.2d, #3 *)
  0xa9354051; (* 0x0194: stp x17, x16, [x2, #-176] *)
  0xa9474410; (* 0x0198: ldp x16, x17, [x0, #112] *)
  0x6f7d1469; (* 0x019c: usra v9.2d, v3.2d, #3 *)
  0xcb050174; (* 0x01a0: sub x20, x11, x5 *)
  0x6f7d1485; (* 0x01a4: usra v5.2d, v4.2d, #3 *)
  0x9b147e16; (* 0x01a8: mul x22, x16, x20 *)
  0x9b547e10; (* 0x01ac: smulh x16, x16, x20 *)
  0xad7b2c6a; (* 0x01b0: ldp q10, q11, [x3, #-160] *)
  0xcb060194; (* 0x01b4: sub x20, x12, x6 *)
  0x9b147e37; (* 0x01b8: mul x23, x17, x20 *)
  0xad44346c; (* 0x01bc: ldp q12, q13, [x3, #128] *)
  0x9b547e31; (* 0x01c0: smulh x17, x17, x20 *)
  0x6f7a054a; (* 0x01c4: ushr v10.2d, v10.2d, #6 *)
  0xa9365c55; (* 0x01c8: stp x21, x23, [x2, #-160] *)
  0xa937444e; (* 0x01cc: stp x14, x17, [x2, #-144] *)
  0x6f7a158a; (* 0x01d0: usra v10.2d, v12.2d, #6 *)
  0xa94e440e; (* 0x01d4: ldp x14, x17, [x0, #224] *)
  0x4eed856b; (* 0x01d8: add v11.2d, v11.2d, v13.2d *)
  0xcb0b01b4; (* 0x01dc: sub x20, x13, x11 *)
  0x9b147dd5; (* 0x01e0: mul x21, x14, x20 *)
  0x4eebbd4a; (* 0x01e4: addp v10.2d, v10.2d, v11.2d *)
  0x9b547dce; (* 0x01e8: smulh x14, x14, x20 *)
  0xa9385453; (* 0x01ec: stp x19, x21, [x2, #-128] *)
  0xad7a306b; (* 0x01f0: ldp q11, q12, [x3, #-192] *)
  0xa939384f; (* 0x01f4: stp x15, x14, [x2, #-112] *)
  0x6f7a056b; (* 0x01f8: ushr v11.2d, v11.2d, #6 *)
  0xcb0c01ae; (* 0x01fc: sub x14, x13, x12 *)
  0x9b0e7e2f; (* 0x0200: mul x15, x17, x14 *)
  0xad45386d; (* 0x0204: ldp q13, q14, [x3, #160] *)
  0x9b4e7e2e; (* 0x0208: smulh x14, x17, x14 *)
  0x6f7a15ab; (* 0x020c: usra v11.2d, v13.2d, #6 *)
  0xa9514c11; (* 0x0210: ldp x17, x19, [x0, #272] *)
  0xcb050194; (* 0x0214: sub x20, x12, x5 *)
  0x4eeb84c6; (* 0x0218: add v6.2d, v6.2d, v11.2d *)
  0x9b147e35; (* 0x021c: mul x21, x17, x20 *)
  0x9b547e31; (* 0x0220: smulh x17, x17, x20 *)
  0xad46346b; (* 0x0224: ldp q11, q13, [x3, #192] *)
  0xa93a5456; (* 0x0228: stp x22, x21, [x2, #-96] *)
  0x6f7a056b; (* 0x022c: ushr v11.2d, v11.2d, #6 *)
  0xa93b4450; (* 0x0230: stp x16, x17, [x2, #-80] *)
  0xcb060170; (* 0x0234: sub x16, x11, x6 *)
  0xad49406f; (* 0x0238: ldp q15, q16, [x3, #288] *)
  0x9b107e71; (* 0x023c: mul x17, x19, x16 *)
  0x6f7a15eb; (* 0x0240: usra v11.2d, v15.2d, #6 *)
  0x9b507e70; (* 0x0244: smulh x16, x19, x16 *)
  0xa93c444f; (* 0x0248: stp x15, x17, [x2, #-64] *)
  0x4eeb84c6; (* 0x024c: add v6.2d, v6.2d, v11.2d *)
  0xa93d404e; (* 0x0250: stp x14, x16, [x2, #-48] *)
  0xa9463c0e; (* 0x0254: ldp x14, x15, [x0, #96] *)
  0xad793c6b; (* 0x0258: ldp q11, q15, [x3, #-224] *)
  0xcb050130; (* 0x025c: sub x16, x9, x5 *)
  0x6f7a156c; (* 0x0260: usra v12.2d, v11.2d, #6 *)
  0x9b107dd1; (* 0x0264: mul x17, x14, x16 *)
  0x9b507dce; (* 0x0268: smulh x14, x14, x16 *)
  0xad41446b; (* 0x026c: ldp q11, q17, [x3, #32] *)
  0xcb060150; (* 0x0270: sub x16, x10, x6 *)
  0x6f7a156e; (* 0x0274: usra v14.2d, v11.2d, #6 *)
  0x9b107df3; (* 0x0278: mul x19, x15, x16 *)
  0x9b507def; (* 0x027c: smulh x15, x15, x16 *)
  0x4eee858b; (* 0x0280: add v11.2d, v12.2d, v14.2d *)
  0xa9505010; (* 0x0284: ldp x16, x20, [x0, #256] *)
  0xcb050155; (* 0x0288: sub x21, x10, x5 *)
  0x4eeb84e7; (* 0x028c: add v7.2d, v7.2d, v11.2d *)
  0x9b157e16; (* 0x0290: mul x22, x16, x21 *)
  0xad47306b; (* 0x0294: ldp q11, q12, [x3, #224] *)
  0x9b557e10; (* 0x0298: smulh x16, x16, x21 *)
  0xa93e5851; (* 0x029c: stp x17, x22, [x2, #-32] *)
  0x6f7a156d; (* 0x02a0: usra v13.2d, v11.2d, #6 *)
  0xa93f404e; (* 0x02a4: stp x14, x16, [x2, #-16] *)
  0xad48386b; (* 0x02a8: ldp q11, q14, [x3, #256] *)
  0xcb06012e; (* 0x02ac: sub x14, x9, x6 *)
  0x9b0e7e90; (* 0x02b0: mul x16, x20, x14 *)
  0x6f7a1570; (* 0x02b4: usra v16.2d, v11.2d, #6 *)
  0x9b4e7e8e; (* 0x02b8: smulh x14, x20, x14 *)
  0x4ef085ab; (* 0x02bc: add v11.2d, v13.2d, v16.2d *)
  0xa94d5011; (* 0x02c0: ldp x17, x20, [x0, #208] *)
  0xcb0901b5; (* 0x02c4: sub x21, x13, x9 *)
  0x4eeb84e7; (* 0x02c8: add v7.2d, v7.2d, v11.2d *)
  0x9b157e36; (* 0x02cc: mul x22, x17, x21 *)
  0x9b557e31; (* 0x02d0: smulh x17, x17, x21 *)
  0xad7c346b; (* 0x02d4: ldp q11, q13, [x3, #-128] *)
  0xcb0a01b5; (* 0x02d8: sub x21, x13, x10 *)
  0x6f7a156f; (* 0x02dc: usra v15.2d, v11.2d, #6 *)
  0x9b157e97; (* 0x02e0: mul x23, x20, x21 *)
  0x9b557e94; (* 0x02e4: smulh x20, x20, x21 *)
  0xad7f406b; (* 0x02e8: ldp q11, q16, [x3, #-32] *)
  0xa9004057; (* 0x02ec: stp x23, x16, [x2] *)
  0x6f7a1571; (* 0x02f0: usra v17.2d, v11.2d, #6 *)
  0xa9013854; (* 0x02f4: stp x20, x14, [x2, #16] *)
  0xa94c400e; (* 0x02f8: ldp x14, x16, [x0, #192] *)
  0x4ef185eb; (* 0x02fc: add v11.2d, v15.2d, v17.2d *)
  0xcb0701b4; (* 0x0300: sub x20, x13, x7 *)
  0x9b147dd5; (* 0x0304: mul x21, x14, x20 *)
  0x4eeb8508; (* 0x0308: add v8.2d, v8.2d, v11.2d *)
  0x9b547dce; (* 0x030c: smulh x14, x14, x20 *)
  0xad403c6b; (* 0x0310: ldp q11, q15, [x3] *)
  0xcb0801ad; (* 0x0314: sub x13, x13, x8 *)
  0x9b0d7e14; (* 0x0318: mul x20, x16, x13 *)
  0x6f7a156c; (* 0x031c: usra v12.2d, v11.2d, #6 *)
  0x9b4d7e0d; (* 0x0320: smulh x13, x16, x13 *)
  0xad4a446b; (* 0x0324: ldp q11, q17, [x3, #320] *)
  0xa9025854; (* 0x0328: stp x20, x22, [x2, #32] *)
  0xa903444d; (* 0x032c: stp x13, x17, [x2, #48] *)
  0x6f7a156e; (* 0x0330: usra v14.2d, v11.2d, #6 *)
  0xa952400d; (* 0x0334: ldp x13, x16, [x0, #288] *)
  0xcb070151; (* 0x0338: sub x17, x10, x7 *)
  0x4eee858b; (* 0x033c: add v11.2d, v12.2d, v14.2d *)
  0x9b117db4; (* 0x0340: mul x20, x13, x17 *)
  0x4eeb8508; (* 0x0344: add v8.2d, v8.2d, v11.2d *)
  0x9b517dad; (* 0x0348: smulh x13, x13, x17 *)
  0xa9045053; (* 0x034c: stp x19, x20, [x2, #64] *)
  0xad7d306b; (* 0x0350: ldp q11, q12, [x3, #-96] *)
  0xa905344f; (* 0x0354: stp x15, x13, [x2, #80] *)
  0x6f7a156d; (* 0x0358: usra v13.2d, v11.2d, #6 *)
  0xcb08012d; (* 0x035c: sub x13, x9, x8 *)
  0x9b0d7e0f; (* 0x0360: mul x15, x16, x13 *)
  0xad7e386b; (* 0x0364: ldp q11, q14, [x3, #-64] *)
  0x9b4d7e0d; (* 0x0368: smulh x13, x16, x13 *)
  0xa9484410; (* 0x036c: ldp x16, x17, [x0, #128] *)
  0x6f7a1570; (* 0x0370: usra v16.2d, v11.2d, #6 *)
  0xcb070133; (* 0x0374: sub x19, x9, x7 *)
  0x4eee858b; (* 0x0378: add v11.2d, v12.2d, v14.2d *)
  0x9b137e14; (* 0x037c: mul x20, x16, x19 *)
  0x9b537e10; (* 0x0380: smulh x16, x16, x19 *)
  0x4ef085ac; (* 0x0384: add v12.2d, v13.2d, v16.2d *)
  0xa9063c54; (* 0x0388: stp x20, x15, [x2, #96] *)
  0x4eec8529; (* 0x038c: add v9.2d, v9.2d, v12.2d *)
  0xa9073450; (* 0x0390: stp x16, x13, [x2, #112] *)
  0xcb08014d; (* 0x0394: sub x13, x10, x8 *)
  0xad42346c; (* 0x0398: ldp q12, q13, [x3, #64] *)
  0x9b0d7e2f; (* 0x039c: mul x15, x17, x13 *)
  0x6f7a158f; (* 0x03a0: usra v15.2d, v12.2d, #6 *)
  0x9b4d7e2d; (* 0x03a4: smulh x13, x17, x13 *)
  0xa9494410; (* 0x03a8: ldp x16, x17, [x0, #144] *)
  0x4eed856b; (* 0x03ac: add v11.2d, v11.2d, v13.2d *)
  0xcb070173; (* 0x03b0: sub x19, x11, x7 *)
  0x9b137e14; (* 0x03b4: mul x20, x16, x19 *)
  0xad43346c; (* 0x03b8: ldp q12, q13, [x3, #96] *)
  0x9b537e10; (* 0x03bc: smulh x16, x16, x19 *)
  0x6f7a1591; (* 0x03c0: usra v17.2d, v12.2d, #6 *)
  0xa908504f; (* 0x03c4: stp x15, x20, [x2, #128] *)
  0xa909404d; (* 0x03c8: stp x13, x16, [x2, #144] *)
  0x4eed856b; (* 0x03cc: add v11.2d, v11.2d, v13.2d *)
  0xcb08018d; (* 0x03d0: sub x13, x12, x8 *)
  0x4ef185ec; (* 0x03d4: add v12.2d, v15.2d, v17.2d *)
  0x9b0d7e2f; (* 0x03d8: mul x15, x17, x13 *)
  0x9b4d7e2d; (* 0x03dc: smulh x13, x17, x13 *)
  0x4eec8529; (* 0x03e0: add v9.2d, v9.2d, v12.2d *)
  0xa9534410; (* 0x03e4: ldp x16, x17, [x0, #304] *)
  0xcb070193; (* 0x03e8: sub x19, x12, x7 *)
  0x4eca796c; (* 0x03ec: zip2 v12.2d, v11.2d, v10.2d *)
  0x9b137e14; (* 0x03f0: mul x20, x16, x19 *)
  0x6ef8458c; (* 0x03f4: ushl v12.2d, v12.2d, v24.2d *)
  0x9b537e10; (* 0x03f8: smulh x16, x16, x19 *)
  0xa90a5454; (* 0x03fc: stp x20, x21, [x2, #160] *)
  0x4eec84c6; (* 0x0400: add v6.2d, v6.2d, v12.2d *)
  0xa90b3850; (* 0x0404: stp x16, x14, [x2, #176] *)
  0x4eea856a; (* 0x0408: add v10.2d, v11.2d, v10.2d *)
  0xcb08016e; (* 0x040c: sub x14, x11, x8 *)
  0x9b0e7e30; (* 0x0410: mul x16, x17, x14 *)
  0x4ee58545; (* 0x0414: add v5.2d, v10.2d, v5.2d *)
  0x9b4e7e2e; (* 0x0418: smulh x14, x17, x14 *)
  0xa90c3c50; (* 0x041c: stp x16, x15, [x2, #192] *)
  0x4e3f1cca; (* 0x0420: and v10.16b, v6.16b, v31.16b *)
  0xa90d344e; (* 0x0424: stp x14, x13, [x2, #208] *)
  0x4e3f1ceb; (* 0x0428: and v11.16b, v7.16b, v31.16b *)
  0xa94f380d; (* 0x042c: ldp x13, x14, [x0, #240] *)
  0xcb05010f; (* 0x0430: sub x15, x8, x5 *)
  0x4e3f1d0c; (* 0x0434: and v12.16b, v8.16b, v31.16b *)
  0x9b0f7db0; (* 0x0438: mul x16, x13, x15 *)
  0x4e3e1d2d; (* 0x043c: and v13.16b, v9.16b, v30.16b *)
  0x9b4f7dad; (* 0x0440: smulh x13, x13, x15 *)
  0xcb0600ef; (* 0x0444: sub x15, x7, x6 *)
  0x4e3d1cae; (* 0x0448: and v14.16b, v5.16b, v29.16b *)
  0x9b0f7dd1; (* 0x044c: mul x17, x14, x15 *)
  0x9b4f7dce; (* 0x0450: smulh x14, x14, x15 *)
  0x6f4604c6; (* 0x0454: ushr v6.2d, v6.2d, #58 *)
  0xa9544c0f; (* 0x0458: ldp x15, x19, [x0, #320] *)
  0x6f4604e7; (* 0x045c: ushr v7.2d, v7.2d, #58 *)
  0xcb090194; (* 0x0460: sub x20, x12, x9 *)
  0x9b147df5; (* 0x0464: mul x21, x15, x20 *)
  0x6f460508; (* 0x0468: ushr v8.2d, v8.2d, #58 *)
  0x9b547def; (* 0x046c: smulh x15, x15, x20 *)
  0x6efc4529; (* 0x0470: ushl v9.2d, v9.2d, v28.2d *)
  0xa90e4055; (* 0x0474: stp x21, x16, [x2, #224] *)
  0xa90f344f; (* 0x0478: stp x15, x13, [x2, #240] *)
  0x6f4604a5; (* 0x047c: ushr v5.2d, v5.2d, #58 *)
  0xcb0a016d; (* 0x0480: sub x13, x11, x10 *)
  0x9b0d7e6f; (* 0x0484: mul x15, x19, x13 *)
  0x6e054125; (* 0x0488: ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b4d7e6d; (* 0x048c: smulh x13, x19, x13 *)
  0x4ee58545; (* 0x0490: add v5.2d, v10.2d, v5.2d *)
  0xa910444f; (* 0x0494: stp x15, x17, [x2, #256] *)
  0xa911384d; (* 0x0498: stp x13, x14, [x2, #272] *)
  0x4ee68566; (* 0x049c: add v6.2d, v11.2d, v6.2d *)
  0xa955380d; (* 0x04a0: ldp x13, x14, [x0, #336] *)
  0x4ee78587; (* 0x04a4: add v7.2d, v12.2d, v7.2d *)
  0xcb0500c5; (* 0x04a8: sub x5, x6, x5 *)
  0x9b057da6; (* 0x04ac: mul x6, x13, x5 *)
  0x4ee885a8; (* 0x04b0: add v8.2d, v13.2d, v8.2d *)
  0x9b457da5; (* 0x04b4: smulh x5, x13, x5 *)
  0x4ee985c9; (* 0x04b8: add v9.2d, v14.2d, v9.2d *)
  0xcb070107; (* 0x04bc: sub x7, x8, x7 *)
  0x9b077dc8; (* 0x04c0: mul x8, x14, x7 *)
  0x4f4354a5; (* 0x04c4: shl v5.2d, v5.2d, #3 *)
  0x9b477dc7; (* 0x04c8: smulh x7, x14, x7 *)
  0xa956380d; (* 0x04cc: ldp x13, x14, [x0, #352] *)
  0x4f4354c6; (* 0x04d0: shl v6.2d, v6.2d, #3 *)
  0xcb090149; (* 0x04d4: sub x9, x10, x9 *)
  0x4f4354e7; (* 0x04d8: shl v7.2d, v7.2d, #3 *)
  0x9b097daa; (* 0x04dc: mul x10, x13, x9 *)
  0x9b497da9; (* 0x04e0: smulh x9, x13, x9 *)
  0x4f435508; (* 0x04e4: shl v8.2d, v8.2d, #3 *)
  0xa912184a; (* 0x04e8: stp x10, x6, [x2, #288] *)
  0x4f435529; (* 0x04ec: shl v9.2d, v9.2d, #3 *)
  0xa9131449; (* 0x04f0: stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* 0x04f4: sub x5, x12, x11 *)
  0xad001885; (* 0x04f8: stp q5, q6, [x4] *)
  0x9b057dc6; (* 0x04fc: mul x6, x14, x5 *)
  0x9b457dc5; (* 0x0500: smulh x5, x14, x5 *)
  0xad012087; (* 0x0504: stp q7, q8, [x4, #32] *)
  0xa9142046; (* 0x0508: stp x6, x8, [x2, #320] *)
  0x3d801089; (* 0x050c: str q9, [x4, #64] *)
  0xa9151c45; (* 0x0510: stp x5, x7, [x2, #336] *)
  0xd2760042; (* 0x0514: eor x2, x2, #0x400 *)
  0xd65f03c0; (* 0x0518: ret *)
  0xd503201f; (* 0x051c: nop *)
  0xd503201f; (* 0x0520: nop *)
  0xd503201f; (* 0x0524: nop *)
  0xd503201f; (* 0x0528: nop *)
  0xd503201f; (* 0x052c: nop *)
  0xd503201f; (* 0x0530: nop *)
  0xd503201f; (* 0x0534: nop *)
  0xd503201f; (* 0x0538: nop *)
  0xd503201f; (* 0x053c: nop *)
  0xd2760043; (* 0x0540: eor x3, x2, #0x400 *)
  0xa9401825; (* 0x0544: ldp x5, x6, [x1] *)
  0xad749865; (* 0x0548: ldp q5, q6, [x3, #-368] *)
  0xa9412027; (* 0x054c: ldp x7, x8, [x1, #16] *)
  0xad75a067; (* 0x0550: ldp q7, q8, [x3, #-336] *)
  0xa9422829; (* 0x0554: ldp x9, x10, [x1, #32] *)
  0xa943302b; (* 0x0558: ldp x11, x12, [x1, #48] *)
  0xad76a869; (* 0x055c: ldp q9, q10, [x3, #-304] *)
  0xf940202d; (* 0x0560: ldr x13, [x1, #64] *)
  0xa9403c0e; (* 0x0564: ldp x14, x15, [x0] *)
  0xad77b06b; (* 0x0568: ldp q11, q12, [x3, #-272] *)
  0x9b057dd0; (* 0x056c: mul x16, x14, x5 *)
  0x3cd1006d; (* 0x0570: ldur q13, [x3, #-240] *)
  0x9bc57dce; (* 0x0574: umulh x14, x14, x5 *)
  0x9b067df1; (* 0x0578: mul x17, x15, x6 *)
  0x6f7a04a5; (* 0x057c: ushr v5.2d, v5.2d, #6 *)
  0x9bc67def; (* 0x0580: umulh x15, x15, x6 *)
  0xa9294450; (* 0x0584: stp x16, x17, [x2, #-368] *)
  0x4ee684a5; (* 0x0588: add v5.2d, v5.2d, v6.2d *)
  0xa92a3c4e; (* 0x058c: stp x14, x15, [x2, #-352] *)
  0x6f7a04e7; (* 0x0590: ushr v7.2d, v7.2d, #6 *)
  0xa9413c0e; (* 0x0594: ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* 0x0598: mul x16, x14, x7 *)
  0x4ee884e7; (* 0x059c: add v7.2d, v7.2d, v8.2d *)
  0x9bc77dce; (* 0x05a0: umulh x14, x14, x7 *)
  0x9b087df1; (* 0x05a4: mul x17, x15, x8 *)
  0x6f7a0529; (* 0x05a8: ushr v9.2d, v9.2d, #6 *)
  0x9bc87def; (* 0x05ac: umulh x15, x15, x8 *)
  0x4eea8529; (* 0x05b0: add v9.2d, v9.2d, v10.2d *)
  0xa92b4450; (* 0x05b4: stp x16, x17, [x2, #-336] *)
  0xa92c3c4e; (* 0x05b8: stp x14, x15, [x2, #-320] *)
  0x6f7a056b; (* 0x05bc: ushr v11.2d, v11.2d, #6 *)
  0xa9423c0e; (* 0x05c0: ldp x14, x15, [x0, #32] *)
  0x9b097dd0; (* 0x05c4: mul x16, x14, x9 *)
  0x4eec856b; (* 0x05c8: add v11.2d, v11.2d, v12.2d *)
  0x9bc97dce; (* 0x05cc: umulh x14, x14, x9 *)
  0x6ef745ae; (* 0x05d0: ushl v14.2d, v13.2d, v23.2d *)
  0x9b0a7df1; (* 0x05d4: mul x17, x15, x10 *)
  0x9bca7def; (* 0x05d8: umulh x15, x15, x10 *)
  0x4ef9bdce; (* 0x05dc: addp v14.2d, v14.2d, v25.2d *)
  0xa92d4450; (* 0x05e0: stp x16, x17, [x2, #-304] *)
  0xa92e3c4e; (* 0x05e4: stp x14, x15, [x2, #-288] *)
  0x4ed979ad; (* 0x05e8: zip2 v13.2d, v13.2d, v25.2d *)
  0xa9433c0e; (* 0x05ec: ldp x14, x15, [x0, #48] *)
  0x4eee856b; (* 0x05f0: add v11.2d, v11.2d, v14.2d *)
  0x9b0b7dd0; (* 0x05f4: mul x16, x14, x11 *)
  0x9bcb7dce; (* 0x05f8: umulh x14, x14, x11 *)
  0x4eeb852f; (* 0x05fc: add v15.2d, v9.2d, v11.2d *)
  0x9b0c7df1; (* 0x0600: mul x17, x15, x12 *)
  0x9bcc7def; (* 0x0604: umulh x15, x15, x12 *)
  0x4ee984e7; (* 0x0608: add v7.2d, v7.2d, v9.2d *)
  0xa92f4450; (* 0x060c: stp x16, x17, [x2, #-272] *)
  0x4eeb84e7; (* 0x0610: add v7.2d, v7.2d, v11.2d *)
  0xa9303c4e; (* 0x0614: stp x14, x15, [x2, #-256] *)
  0xf940200e; (* 0x0618: ldr x14, [x0, #64] *)
  0x4ee784a5; (* 0x061c: add v5.2d, v5.2d, v7.2d *)
  0x9b0d7dcf; (* 0x0620: mul x15, x14, x13 *)
  0x9bcd7dce; (* 0x0624: umulh x14, x14, x13 *)
  0x4ee5bca9; (* 0x0628: addp v9.2d, v5.2d, v5.2d *)
  0xa931384f; (* 0x062c: stp x15, x14, [x2, #-240] *)
  0x6e1940a5; (* 0x0630: ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa9453c0e; (* 0x0634: ldp x14, x15, [x0, #80] *)
  0xcb0500f0; (* 0x0638: sub x16, x7, x5 *)
  0x4ee58525; (* 0x063c: add v5.2d, v9.2d, v5.2d *)
  0x9b107dd1; (* 0x0640: mul x17, x14, x16 *)
  0x9b507dce; (* 0x0644: smulh x14, x14, x16 *)
  0x4efb84a5; (* 0x0648: add v5.2d, v5.2d, v27.2d *)
  0xcb060110; (* 0x064c: sub x16, x8, x6 *)
  0x4ee784a7; (* 0x0650: add v7.2d, v5.2d, v7.2d *)
  0x9b107df3; (* 0x0654: mul x19, x15, x16 *)
  0x9b507def; (* 0x0658: smulh x15, x15, x16 *)
  0x4ee684e6; (* 0x065c: add v6.2d, v7.2d, v6.2d *)
  0xa94a5010; (* 0x0660: ldp x16, x20, [x0, #160] *)
  0xcb090175; (* 0x0664: sub x21, x11, x9 *)
  0x4eef84a7; (* 0x0668: add v7.2d, v5.2d, v15.2d *)
  0x9b157e16; (* 0x066c: mul x22, x16, x21 *)
  0x4ee884e7; (* 0x0670: add v7.2d, v7.2d, v8.2d *)
  0x9b557e10; (* 0x0674: smulh x16, x16, x21 *)
  0xcb0a0195; (* 0x0678: sub x21, x12, x10 *)
  0x4eeb84a8; (* 0x067c: add v8.2d, v5.2d, v11.2d *)
  0x9b157e97; (* 0x0680: mul x23, x20, x21 *)
  0x9b557e94; (* 0x0684: smulh x20, x20, x21 *)
  0x4eea8508; (* 0x0688: add v8.2d, v8.2d, v10.2d *)
  0xa9325c51; (* 0x068c: stp x17, x23, [x2, #-224] *)
  0x4eee84a9; (* 0x0690: add v9.2d, v5.2d, v14.2d *)
  0xa933504e; (* 0x0694: stp x14, x20, [x2, #-208] *)
  0xa94b440e; (* 0x0698: ldp x14, x17, [x0, #176] *)
  0x4eec8529; (* 0x069c: add v9.2d, v9.2d, v12.2d *)
  0xcb0501b4; (* 0x06a0: sub x20, x13, x5 *)
  0x9b147dd5; (* 0x06a4: mul x21, x14, x20 *)
  0x4efa8529; (* 0x06a8: add v9.2d, v9.2d, v26.2d *)
  0x9b547dce; (* 0x06ac: smulh x14, x14, x20 *)
  0x4ed938a5; (* 0x06b0: zip1 v5.2d, v5.2d, v25.2d *)
  0xcb0601b4; (* 0x06b4: sub x20, x13, x6 *)
  0x9b147e37; (* 0x06b8: mul x23, x17, x20 *)
  0x4eed84a5; (* 0x06bc: add v5.2d, v5.2d, v13.2d *)
  0x9b547e31; (* 0x06c0: smulh x17, x17, x20 *)
  0xa9345857; (* 0x06c4: stp x23, x22, [x2, #-192] *)
  0xad7b2c6a; (* 0x06c8: ldp q10, q11, [x3, #-160] *)
  0xa9354051; (* 0x06cc: stp x17, x16, [x2, #-176] *)
  0xad44346c; (* 0x06d0: ldp q12, q13, [x3, #128] *)
  0xa9474410; (* 0x06d4: ldp x16, x17, [x0, #112] *)
  0xcb050174; (* 0x06d8: sub x20, x11, x5 *)
  0x6f7a054a; (* 0x06dc: ushr v10.2d, v10.2d, #6 *)
  0x9b147e16; (* 0x06e0: mul x22, x16, x20 *)
  0x9b547e10; (* 0x06e4: smulh x16, x16, x20 *)
  0x6f7a158a; (* 0x06e8: usra v10.2d, v12.2d, #6 *)
  0xcb060194; (* 0x06ec: sub x20, x12, x6 *)
  0x4eed856b; (* 0x06f0: add v11.2d, v11.2d, v13.2d *)
  0x9b147e37; (* 0x06f4: mul x23, x17, x20 *)
  0x9b547e31; (* 0x06f8: smulh x17, x17, x20 *)
  0x4eebbd4a; (* 0x06fc: addp v10.2d, v10.2d, v11.2d *)
  0xa9365c55; (* 0x0700: stp x21, x23, [x2, #-160] *)
  0xad7a306b; (* 0x0704: ldp q11, q12, [x3, #-192] *)
  0xa937444e; (* 0x0708: stp x14, x17, [x2, #-144] *)
  0xa94e440e; (* 0x070c: ldp x14, x17, [x0, #224] *)
  0x6f7a056b; (* 0x0710: ushr v11.2d, v11.2d, #6 *)
  0xcb0b01b4; (* 0x0714: sub x20, x13, x11 *)
  0x9b147dd5; (* 0x0718: mul x21, x14, x20 *)
  0xad45386d; (* 0x071c: ldp q13, q14, [x3, #160] *)
  0x9b547dce; (* 0x0720: smulh x14, x14, x20 *)
  0x6f7a15ab; (* 0x0724: usra v11.2d, v13.2d, #6 *)
  0xa9385453; (* 0x0728: stp x19, x21, [x2, #-128] *)
  0xa939384f; (* 0x072c: stp x15, x14, [x2, #-112] *)
  0x4eeb84c6; (* 0x0730: add v6.2d, v6.2d, v11.2d *)
  0xcb0c01ae; (* 0x0734: sub x14, x13, x12 *)
  0x9b0e7e2f; (* 0x0738: mul x15, x17, x14 *)
  0xad46346b; (* 0x073c: ldp q11, q13, [x3, #192] *)
  0x9b4e7e2e; (* 0x0740: smulh x14, x17, x14 *)
  0x6f7a056b; (* 0x0744: ushr v11.2d, v11.2d, #6 *)
  0xa9514c11; (* 0x0748: ldp x17, x19, [x0, #272] *)
  0xcb050194; (* 0x074c: sub x20, x12, x5 *)
  0xad49406f; (* 0x0750: ldp q15, q16, [x3, #288] *)
  0x9b147e35; (* 0x0754: mul x21, x17, x20 *)
  0x9b547e31; (* 0x0758: smulh x17, x17, x20 *)
  0x6f7a15eb; (* 0x075c: usra v11.2d, v15.2d, #6 *)
  0xa93a5456; (* 0x0760: stp x22, x21, [x2, #-96] *)
  0x4eeb84c6; (* 0x0764: add v6.2d, v6.2d, v11.2d *)
  0xa93b4450; (* 0x0768: stp x16, x17, [x2, #-80] *)
  0xcb060170; (* 0x076c: sub x16, x11, x6 *)
  0xad793c6b; (* 0x0770: ldp q11, q15, [x3, #-224] *)
  0x9b107e71; (* 0x0774: mul x17, x19, x16 *)
  0x9b507e70; (* 0x0778: smulh x16, x19, x16 *)
  0x6f7a156c; (* 0x077c: usra v12.2d, v11.2d, #6 *)
  0xa93c444f; (* 0x0780: stp x15, x17, [x2, #-64] *)
  0xad41446b; (* 0x0784: ldp q11, q17, [x3, #32] *)
  0xa93d404e; (* 0x0788: stp x14, x16, [x2, #-48] *)
  0xa9463c0e; (* 0x078c: ldp x14, x15, [x0, #96] *)
  0x6f7a156e; (* 0x0790: usra v14.2d, v11.2d, #6 *)
  0xcb050130; (* 0x0794: sub x16, x9, x5 *)
  0x9b107dd1; (* 0x0798: mul x17, x14, x16 *)
  0x4eee858b; (* 0x079c: add v11.2d, v12.2d, v14.2d *)
  0x9b507dce; (* 0x07a0: smulh x14, x14, x16 *)
  0x4eeb84e7; (* 0x07a4: add v7.2d, v7.2d, v11.2d *)
  0xcb060150; (* 0x07a8: sub x16, x10, x6 *)
  0x9b107df3; (* 0x07ac: mul x19, x15, x16 *)
  0xad47306b; (* 0x07b0: ldp q11, q12, [x3, #224] *)
  0x9b507def; (* 0x07b4: smulh x15, x15, x16 *)
  0xa9505010; (* 0x07b8: ldp x16, x20, [x0, #256] *)
  0x6f7a156d; (* 0x07bc: usra v13.2d, v11.2d, #6 *)
  0xcb050155; (* 0x07c0: sub x21, x10, x5 *)
  0xad48386b; (* 0x07c4: ldp q11, q14, [x3, #256] *)
  0x9b157e16; (* 0x07c8: mul x22, x16, x21 *)
  0x9b557e10; (* 0x07cc: smulh x16, x16, x21 *)
  0x6f7a1570; (* 0x07d0: usra v16.2d, v11.2d, #6 *)
  0xa93e5851; (* 0x07d4: stp x17, x22, [x2, #-32] *)
  0xa93f404e; (* 0x07d8: stp x14, x16, [x2, #-16] *)
  0x4ef085ab; (* 0x07dc: add v11.2d, v13.2d, v16.2d *)
  0xcb06012e; (* 0x07e0: sub x14, x9, x6 *)
  0x4eeb84e7; (* 0x07e4: add v7.2d, v7.2d, v11.2d *)
  0x9b0e7e90; (* 0x07e8: mul x16, x20, x14 *)
  0x9b4e7e8e; (* 0x07ec: smulh x14, x20, x14 *)
  0xad7c346b; (* 0x07f0: ldp q11, q13, [x3, #-128] *)
  0xa94d5011; (* 0x07f4: ldp x17, x20, [x0, #208] *)
  0xcb0901b5; (* 0x07f8: sub x21, x13, x9 *)
  0x6f7a156f; (* 0x07fc: usra v15.2d, v11.2d, #6 *)
  0x9b157e36; (* 0x0800: mul x22, x17, x21 *)
  0xad7f406b; (* 0x0804: ldp q11, q16, [x3, #-32] *)
  0x9b557e31; (* 0x0808: smulh x17, x17, x21 *)
  0xcb0a01b5; (* 0x080c: sub x21, x13, x10 *)
  0x6f7a1571; (* 0x0810: usra v17.2d, v11.2d, #6 *)
  0x9b157e97; (* 0x0814: mul x23, x20, x21 *)
  0x9b557e94; (* 0x0818: smulh x20, x20, x21 *)
  0x4ef185eb; (* 0x081c: add v11.2d, v15.2d, v17.2d *)
  0xa9004057; (* 0x0820: stp x23, x16, [x2] *)
  0x4eeb8508; (* 0x0824: add v8.2d, v8.2d, v11.2d *)
  0xa9013854; (* 0x0828: stp x20, x14, [x2, #16] *)
  0xa94c400e; (* 0x082c: ldp x14, x16, [x0, #192] *)
  0xad403c6b; (* 0x0830: ldp q11, q15, [x3] *)
  0xcb0701b4; (* 0x0834: sub x20, x13, x7 *)
  0x9b147dd5; (* 0x0838: mul x21, x14, x20 *)
  0x6f7a156c; (* 0x083c: usra v12.2d, v11.2d, #6 *)
  0x9b547dce; (* 0x0840: smulh x14, x14, x20 *)
  0xad4a446b; (* 0x0844: ldp q11, q17, [x3, #320] *)
  0xcb0801ad; (* 0x0848: sub x13, x13, x8 *)
  0x9b0d7e14; (* 0x084c: mul x20, x16, x13 *)
  0x6f7a156e; (* 0x0850: usra v14.2d, v11.2d, #6 *)
  0x9b4d7e0d; (* 0x0854: smulh x13, x16, x13 *)
  0xa9025854; (* 0x0858: stp x20, x22, [x2, #32] *)
  0x4eee858b; (* 0x085c: add v11.2d, v12.2d, v14.2d *)
  0xa903444d; (* 0x0860: stp x13, x17, [x2, #48] *)
  0x4eeb8508; (* 0x0864: add v8.2d, v8.2d, v11.2d *)
  0xa952400d; (* 0x0868: ldp x13, x16, [x0, #288] *)
  0xcb070151; (* 0x086c: sub x17, x10, x7 *)
  0xad7d306b; (* 0x0870: ldp q11, q12, [x3, #-96] *)
  0x9b117db4; (* 0x0874: mul x20, x13, x17 *)
  0x9b517dad; (* 0x0878: smulh x13, x13, x17 *)
  0x6f7a156d; (* 0x087c: usra v13.2d, v11.2d, #6 *)
  0xa9045053; (* 0x0880: stp x19, x20, [x2, #64] *)
  0xad7e386b; (* 0x0884: ldp q11, q14, [x3, #-64] *)
  0xa905344f; (* 0x0888: stp x15, x13, [x2, #80] *)
  0xcb08012d; (* 0x088c: sub x13, x9, x8 *)
  0x6f7a1570; (* 0x0890: usra v16.2d, v11.2d, #6 *)
  0x9b0d7e0f; (* 0x0894: mul x15, x16, x13 *)
  0x4eee858b; (* 0x0898: add v11.2d, v12.2d, v14.2d *)
  0x9b4d7e0d; (* 0x089c: smulh x13, x16, x13 *)
  0xa9484410; (* 0x08a0: ldp x16, x17, [x0, #128] *)
  0x4ef085ac; (* 0x08a4: add v12.2d, v13.2d, v16.2d *)
  0xcb070133; (* 0x08a8: sub x19, x9, x7 *)
  0x9b137e14; (* 0x08ac: mul x20, x16, x19 *)
  0x4eec8529; (* 0x08b0: add v9.2d, v9.2d, v12.2d *)
  0x9b537e10; (* 0x08b4: smulh x16, x16, x19 *)
  0xad42346c; (* 0x08b8: ldp q12, q13, [x3, #64] *)
  0xa9063c54; (* 0x08bc: stp x20, x15, [x2, #96] *)
  0xa9073450; (* 0x08c0: stp x16, x13, [x2, #112] *)
  0x6f7a158f; (* 0x08c4: usra v15.2d, v12.2d, #6 *)
  0xcb08014d; (* 0x08c8: sub x13, x10, x8 *)
  0x9b0d7e2f; (* 0x08cc: mul x15, x17, x13 *)
  0x4eed856b; (* 0x08d0: add v11.2d, v11.2d, v13.2d *)
  0x9b4d7e2d; (* 0x08d4: smulh x13, x17, x13 *)
  0xad43346c; (* 0x08d8: ldp q12, q13, [x3, #96] *)
  0xa9494410; (* 0x08dc: ldp x16, x17, [x0, #144] *)
  0xcb070173; (* 0x08e0: sub x19, x11, x7 *)
  0x6f7a1591; (* 0x08e4: usra v17.2d, v12.2d, #6 *)
  0x9b137e14; (* 0x08e8: mul x20, x16, x19 *)
  0x9b537e10; (* 0x08ec: smulh x16, x16, x19 *)
  0x4eed856b; (* 0x08f0: add v11.2d, v11.2d, v13.2d *)
  0xa908504f; (* 0x08f4: stp x15, x20, [x2, #128] *)
  0x4ef185ec; (* 0x08f8: add v12.2d, v15.2d, v17.2d *)
  0xa909404d; (* 0x08fc: stp x13, x16, [x2, #144] *)
  0xcb08018d; (* 0x0900: sub x13, x12, x8 *)
  0x4eec8529; (* 0x0904: add v9.2d, v9.2d, v12.2d *)
  0x9b0d7e2f; (* 0x0908: mul x15, x17, x13 *)
  0x9b4d7e2d; (* 0x090c: smulh x13, x17, x13 *)
  0x4eca796c; (* 0x0910: zip2 v12.2d, v11.2d, v10.2d *)
  0xa9534410; (* 0x0914: ldp x16, x17, [x0, #304] *)
  0x6ef8458c; (* 0x0918: ushl v12.2d, v12.2d, v24.2d *)
  0xcb070193; (* 0x091c: sub x19, x12, x7 *)
  0x9b137e14; (* 0x0920: mul x20, x16, x19 *)
  0x4eec84c6; (* 0x0924: add v6.2d, v6.2d, v12.2d *)
  0x9b537e10; (* 0x0928: smulh x16, x16, x19 *)
  0xa90a5454; (* 0x092c: stp x20, x21, [x2, #160] *)
  0x4eea856a; (* 0x0930: add v10.2d, v11.2d, v10.2d *)
  0xa90b3850; (* 0x0934: stp x16, x14, [x2, #176] *)
  0x4ee58545; (* 0x0938: add v5.2d, v10.2d, v5.2d *)
  0xcb08016e; (* 0x093c: sub x14, x11, x8 *)
  0x9b0e7e30; (* 0x0940: mul x16, x17, x14 *)
  0x4e3f1cca; (* 0x0944: and v10.16b, v6.16b, v31.16b *)
  0x9b4e7e2e; (* 0x0948: smulh x14, x17, x14 *)
  0xa90c3c50; (* 0x094c: stp x16, x15, [x2, #192] *)
  0x4e3f1ceb; (* 0x0950: and v11.16b, v7.16b, v31.16b *)
  0xa90d344e; (* 0x0954: stp x14, x13, [x2, #208] *)
  0x4e3f1d0c; (* 0x0958: and v12.16b, v8.16b, v31.16b *)
  0xa94f380d; (* 0x095c: ldp x13, x14, [x0, #240] *)
  0xcb05010f; (* 0x0960: sub x15, x8, x5 *)
  0x4e3e1d2d; (* 0x0964: and v13.16b, v9.16b, v30.16b *)
  0x9b0f7db0; (* 0x0968: mul x16, x13, x15 *)
  0x9b4f7dad; (* 0x096c: smulh x13, x13, x15 *)
  0x4e3d1cae; (* 0x0970: and v14.16b, v5.16b, v29.16b *)
  0xcb0600ef; (* 0x0974: sub x15, x7, x6 *)
  0x6f4604c6; (* 0x0978: ushr v6.2d, v6.2d, #58 *)
  0x9b0f7dd1; (* 0x097c: mul x17, x14, x15 *)
  0x9b4f7dce; (* 0x0980: smulh x14, x14, x15 *)
  0x6f4604e7; (* 0x0984: ushr v7.2d, v7.2d, #58 *)
  0xa9544c0f; (* 0x0988: ldp x15, x19, [x0, #320] *)
  0xcb090194; (* 0x098c: sub x20, x12, x9 *)
  0x6f460508; (* 0x0990: ushr v8.2d, v8.2d, #58 *)
  0x9b147df5; (* 0x0994: mul x21, x15, x20 *)
  0x6efc4529; (* 0x0998: ushl v9.2d, v9.2d, v28.2d *)
  0x9b547def; (* 0x099c: smulh x15, x15, x20 *)
  0xa90e4055; (* 0x09a0: stp x21, x16, [x2, #224] *)
  0x6f4604a5; (* 0x09a4: ushr v5.2d, v5.2d, #58 *)
  0xa90f344f; (* 0x09a8: stp x15, x13, [x2, #240] *)
  0xcb0a016d; (* 0x09ac: sub x13, x11, x10 *)
  0x6e054125; (* 0x09b0: ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b0d7e6f; (* 0x09b4: mul x15, x19, x13 *)
  0x4ee58545; (* 0x09b8: add v5.2d, v10.2d, v5.2d *)
  0x9b4d7e6d; (* 0x09bc: smulh x13, x19, x13 *)
  0xa910444f; (* 0x09c0: stp x15, x17, [x2, #256] *)
  0x4ee68566; (* 0x09c4: add v6.2d, v11.2d, v6.2d *)
  0xa911384d; (* 0x09c8: stp x13, x14, [x2, #272] *)
  0xa955380d; (* 0x09cc: ldp x13, x14, [x0, #336] *)
  0x4ee78587; (* 0x09d0: add v7.2d, v12.2d, v7.2d *)
  0xcb0500c5; (* 0x09d4: sub x5, x6, x5 *)
  0x4ee885a8; (* 0x09d8: add v8.2d, v13.2d, v8.2d *)
  0x9b057da6; (* 0x09dc: mul x6, x13, x5 *)
  0x9b457da5; (* 0x09e0: smulh x5, x13, x5 *)
  0x4ee985c9; (* 0x09e4: add v9.2d, v14.2d, v9.2d *)
  0xcb070107; (* 0x09e8: sub x7, x8, x7 *)
  0x9b077dc8; (* 0x09ec: mul x8, x14, x7 *)
  0x4f4354a5; (* 0x09f0: shl v5.2d, v5.2d, #3 *)
  0x9b477dc7; (* 0x09f4: smulh x7, x14, x7 *)
  0x4f4354c6; (* 0x09f8: shl v6.2d, v6.2d, #3 *)
  0xa956380d; (* 0x09fc: ldp x13, x14, [x0, #352] *)
  0xcb090149; (* 0x0a00: sub x9, x10, x9 *)
  0x4f4354e7; (* 0x0a04: shl v7.2d, v7.2d, #3 *)
  0x9b097daa; (* 0x0a08: mul x10, x13, x9 *)
  0x9b497da9; (* 0x0a0c: smulh x9, x13, x9 *)
  0x4f435508; (* 0x0a10: shl v8.2d, v8.2d, #3 *)
  0xa912184a; (* 0x0a14: stp x10, x6, [x2, #288] *)
  0x4f435529; (* 0x0a18: shl v9.2d, v9.2d, #3 *)
  0xa9131449; (* 0x0a1c: stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* 0x0a20: sub x5, x12, x11 *)
  0xad001885; (* 0x0a24: stp q5, q6, [x4] *)
  0x9b057dc6; (* 0x0a28: mul x6, x14, x5 *)
  0x9b457dc5; (* 0x0a2c: smulh x5, x14, x5 *)
  0xad012087; (* 0x0a30: stp q7, q8, [x4, #32] *)
  0xa9142046; (* 0x0a34: stp x6, x8, [x2, #320] *)
  0x3d801089; (* 0x0a38: str q9, [x4, #64] *)
  0xa9151c45; (* 0x0a3c: stp x5, x7, [x2, #336] *)
  0xd2760042; (* 0x0a40: eor x2, x2, #0x400 *)
  0xd65f03c0; (* 0x0a44: ret *)
  0xd503201f; (* 0x0a48: nop *)
  0xd503201f; (* 0x0a4c: nop *)
  0xd503201f; (* 0x0a50: nop *)
  0xd503201f; (* 0x0a54: nop *)
  0xd503201f; (* 0x0a58: nop *)
  0xd503201f; (* 0x0a5c: nop *)
  0xd503201f; (* 0x0a60: nop *)
  0xd503201f; (* 0x0a64: nop *)
  0xd503201f; (* 0x0a68: nop *)
  0xd503201f; (* 0x0a6c: nop *)
  0xd503201f; (* 0x0a70: nop *)
  0xd503201f; (* 0x0a74: nop *)
  0xd503201f; (* 0x0a78: nop *)
  0xd503201f; (* 0x0a7c: nop *)
  0xd2760043; (* 0x0a80: eor x3, x2, #0x400 *)
  0xa9401825; (* 0x0a84: ldp x5, x6, [x1] *)
  0xa9412027; (* 0x0a88: ldp x7, x8, [x1, #16] *)
  0xa9422829; (* 0x0a8c: ldp x9, x10, [x1, #32] *)
  0xa943302b; (* 0x0a90: ldp x11, x12, [x1, #48] *)
  0xf940202d; (* 0x0a94: ldr x13, [x1, #64] *)
  0xa9403c0e; (* 0x0a98: ldp x14, x15, [x0] *)
  0x9b057dd0; (* 0x0a9c: mul x16, x14, x5 *)
  0x9bc57dce; (* 0x0aa0: umulh x14, x14, x5 *)
  0x9b067df1; (* 0x0aa4: mul x17, x15, x6 *)
  0x9bc67def; (* 0x0aa8: umulh x15, x15, x6 *)
  0xa9294450; (* 0x0aac: stp x16, x17, [x2, #-368] *)
  0xa92a3c4e; (* 0x0ab0: stp x14, x15, [x2, #-352] *)
  0xa9413c0e; (* 0x0ab4: ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* 0x0ab8: mul x16, x14, x7 *)
  0x9bc77dce; (* 0x0abc: umulh x14, x14, x7 *)
  0x9b087df1; (* 0x0ac0: mul x17, x15, x8 *)
  0x9bc87def; (* 0x0ac4: umulh x15, x15, x8 *)
  0xa92b4450; (* 0x0ac8: stp x16, x17, [x2, #-336] *)
  0xa92c3c4e; (* 0x0acc: stp x14, x15, [x2, #-320] *)
  0xa9423c0e; (* 0x0ad0: ldp x14, x15, [x0, #32] *)
  0xad749865; (* 0x0ad4: ldp q5, q6, [x3, #-368] *)
  0x9b097dd0; (* 0x0ad8: mul x16, x14, x9 *)
  0xad75a067; (* 0x0adc: ldp q7, q8, [x3, #-336] *)
  0x9bc97dce; (* 0x0ae0: umulh x14, x14, x9 *)
  0xad76a869; (* 0x0ae4: ldp q9, q10, [x3, #-304] *)
  0x9b0a7df1; (* 0x0ae8: mul x17, x15, x10 *)
  0xad77b06b; (* 0x0aec: ldp q11, q12, [x3, #-272] *)
  0x9bca7def; (* 0x0af0: umulh x15, x15, x10 *)
  0x3cd1006d; (* 0x0af4: ldur q13, [x3, #-240] *)
  0xa92d4450; (* 0x0af8: stp x16, x17, [x2, #-304] *)
  0x6f7a04a5; (* 0x0afc: ushr v5.2d, v5.2d, #6 *)
  0xa92e3c4e; (* 0x0b00: stp x14, x15, [x2, #-288] *)
  0x4ee684a5; (* 0x0b04: add v5.2d, v5.2d, v6.2d *)
  0xa9433c0e; (* 0x0b08: ldp x14, x15, [x0, #48] *)
  0x6f7a04e7; (* 0x0b0c: ushr v7.2d, v7.2d, #6 *)
  0x9b0b7dd0; (* 0x0b10: mul x16, x14, x11 *)
  0x4ee884e7; (* 0x0b14: add v7.2d, v7.2d, v8.2d *)
  0x9bcb7dce; (* 0x0b18: umulh x14, x14, x11 *)
  0x6f7a0529; (* 0x0b1c: ushr v9.2d, v9.2d, #6 *)
  0x9b0c7df1; (* 0x0b20: mul x17, x15, x12 *)
  0x4eea8529; (* 0x0b24: add v9.2d, v9.2d, v10.2d *)
  0x9bcc7def; (* 0x0b28: umulh x15, x15, x12 *)
  0x6f7a056b; (* 0x0b2c: ushr v11.2d, v11.2d, #6 *)
  0xa92f4450; (* 0x0b30: stp x16, x17, [x2, #-272] *)
  0x4eec856b; (* 0x0b34: add v11.2d, v11.2d, v12.2d *)
  0xa9303c4e; (* 0x0b38: stp x14, x15, [x2, #-256] *)
  0x6ef745ae; (* 0x0b3c: ushl v14.2d, v13.2d, v23.2d *)
  0xf940200e; (* 0x0b40: ldr x14, [x0, #64] *)
  0x4ef9bdce; (* 0x0b44: addp v14.2d, v14.2d, v25.2d *)
  0x9b0d7dcf; (* 0x0b48: mul x15, x14, x13 *)
  0x4ed979ad; (* 0x0b4c: zip2 v13.2d, v13.2d, v25.2d *)
  0x9bcd7dce; (* 0x0b50: umulh x14, x14, x13 *)
  0x4eee856b; (* 0x0b54: add v11.2d, v11.2d, v14.2d *)
  0xa931384f; (* 0x0b58: stp x15, x14, [x2, #-240] *)
  0x4eeb852f; (* 0x0b5c: add v15.2d, v9.2d, v11.2d *)
  0xa9453c0e; (* 0x0b60: ldp x14, x15, [x0, #80] *)
  0x4ee984e7; (* 0x0b64: add v7.2d, v7.2d, v9.2d *)
  0xcb0500f0; (* 0x0b68: sub x16, x7, x5 *)
  0x4eeb84e7; (* 0x0b6c: add v7.2d, v7.2d, v11.2d *)
  0x9b107dd1; (* 0x0b70: mul x17, x14, x16 *)
  0x4ee784a5; (* 0x0b74: add v5.2d, v5.2d, v7.2d *)
  0x9b507dce; (* 0x0b78: smulh x14, x14, x16 *)
  0x4ee5bca9; (* 0x0b7c: addp v9.2d, v5.2d, v5.2d *)
  0xcb060110; (* 0x0b80: sub x16, x8, x6 *)
  0x6e1940a5; (* 0x0b84: ext v5.16b, v5.16b, v25.16b, #8 *)
  0x9b107df3; (* 0x0b88: mul x19, x15, x16 *)
  0x4ee58525; (* 0x0b8c: add v5.2d, v9.2d, v5.2d *)
  0x9b507def; (* 0x0b90: smulh x15, x15, x16 *)
  0x4efb84a5; (* 0x0b94: add v5.2d, v5.2d, v27.2d *)
  0xa94a5010; (* 0x0b98: ldp x16, x20, [x0, #160] *)
  0x4ee784a7; (* 0x0b9c: add v7.2d, v5.2d, v7.2d *)
  0xcb090175; (* 0x0ba0: sub x21, x11, x9 *)
  0x4ee684e6; (* 0x0ba4: add v6.2d, v7.2d, v6.2d *)
  0x9b157e16; (* 0x0ba8: mul x22, x16, x21 *)
  0x4eef84a7; (* 0x0bac: add v7.2d, v5.2d, v15.2d *)
  0x9b557e10; (* 0x0bb0: smulh x16, x16, x21 *)
  0x4ee884e7; (* 0x0bb4: add v7.2d, v7.2d, v8.2d *)
  0xcb0a0195; (* 0x0bb8: sub x21, x12, x10 *)
  0x4eeb84a8; (* 0x0bbc: add v8.2d, v5.2d, v11.2d *)
  0x9b157e97; (* 0x0bc0: mul x23, x20, x21 *)
  0x4eea8508; (* 0x0bc4: add v8.2d, v8.2d, v10.2d *)
  0x9b557e94; (* 0x0bc8: smulh x20, x20, x21 *)
  0x4eee84a9; (* 0x0bcc: add v9.2d, v5.2d, v14.2d *)
  0xa9325c51; (* 0x0bd0: stp x17, x23, [x2, #-224] *)
  0x4eec8529; (* 0x0bd4: add v9.2d, v9.2d, v12.2d *)
  0xa933504e; (* 0x0bd8: stp x14, x20, [x2, #-208] *)
  0x4efa8529; (* 0x0bdc: add v9.2d, v9.2d, v26.2d *)
  0xa94b440e; (* 0x0be0: ldp x14, x17, [x0, #176] *)
  0x4ed938a5; (* 0x0be4: zip1 v5.2d, v5.2d, v25.2d *)
  0xcb0501b4; (* 0x0be8: sub x20, x13, x5 *)
  0x4eed84a5; (* 0x0bec: add v5.2d, v5.2d, v13.2d *)
  0x9b147dd5; (* 0x0bf0: mul x21, x14, x20 *)
  0xad7b2c6a; (* 0x0bf4: ldp q10, q11, [x3, #-160] *)
  0x9b547dce; (* 0x0bf8: smulh x14, x14, x20 *)
  0xad44346c; (* 0x0bfc: ldp q12, q13, [x3, #128] *)
  0xcb0601b4; (* 0x0c00: sub x20, x13, x6 *)
  0x6f7a054a; (* 0x0c04: ushr v10.2d, v10.2d, #6 *)
  0x6f7a158a; (* 0x0c08: usra v10.2d, v12.2d, #6 *)
  0x9b147e37; (* 0x0c0c: mul x23, x17, x20 *)
  0x4eed856b; (* 0x0c10: add v11.2d, v11.2d, v13.2d *)
  0x9b547e31; (* 0x0c14: smulh x17, x17, x20 *)
  0x4eebbd4a; (* 0x0c18: addp v10.2d, v10.2d, v11.2d *)
  0xa9345857; (* 0x0c1c: stp x23, x22, [x2, #-192] *)
  0xad7a306b; (* 0x0c20: ldp q11, q12, [x3, #-192] *)
  0xa9354051; (* 0x0c24: stp x17, x16, [x2, #-176] *)
  0x6f7a056b; (* 0x0c28: ushr v11.2d, v11.2d, #6 *)
  0xa9474410; (* 0x0c2c: ldp x16, x17, [x0, #112] *)
  0xad45386d; (* 0x0c30: ldp q13, q14, [x3, #160] *)
  0xcb050174; (* 0x0c34: sub x20, x11, x5 *)
  0x6f7a15ab; (* 0x0c38: usra v11.2d, v13.2d, #6 *)
  0x9b147e16; (* 0x0c3c: mul x22, x16, x20 *)
  0x4eeb84c6; (* 0x0c40: add v6.2d, v6.2d, v11.2d *)
  0x9b547e10; (* 0x0c44: smulh x16, x16, x20 *)
  0xad46346b; (* 0x0c48: ldp q11, q13, [x3, #192] *)
  0xcb060194; (* 0x0c4c: sub x20, x12, x6 *)
  0x6f7a056b; (* 0x0c50: ushr v11.2d, v11.2d, #6 *)
  0x9b147e37; (* 0x0c54: mul x23, x17, x20 *)
  0xad49406f; (* 0x0c58: ldp q15, q16, [x3, #288] *)
  0x9b547e31; (* 0x0c5c: smulh x17, x17, x20 *)
  0x6f7a15eb; (* 0x0c60: usra v11.2d, v15.2d, #6 *)
  0xa9365c55; (* 0x0c64: stp x21, x23, [x2, #-160] *)
  0x4eeb84c6; (* 0x0c68: add v6.2d, v6.2d, v11.2d *)
  0xa937444e; (* 0x0c6c: stp x14, x17, [x2, #-144] *)
  0xad793c6b; (* 0x0c70: ldp q11, q15, [x3, #-224] *)
  0xa94e440e; (* 0x0c74: ldp x14, x17, [x0, #224] *)
  0x6f7a156c; (* 0x0c78: usra v12.2d, v11.2d, #6 *)
  0xcb0b01b4; (* 0x0c7c: sub x20, x13, x11 *)
  0xad41446b; (* 0x0c80: ldp q11, q17, [x3, #32] *)
  0x9b147dd5; (* 0x0c84: mul x21, x14, x20 *)
  0x6f7a156e; (* 0x0c88: usra v14.2d, v11.2d, #6 *)
  0x9b547dce; (* 0x0c8c: smulh x14, x14, x20 *)
  0x4eee858b; (* 0x0c90: add v11.2d, v12.2d, v14.2d *)
  0xa9385453; (* 0x0c94: stp x19, x21, [x2, #-128] *)
  0x4eeb84e7; (* 0x0c98: add v7.2d, v7.2d, v11.2d *)
  0xa939384f; (* 0x0c9c: stp x15, x14, [x2, #-112] *)
  0xad47306b; (* 0x0ca0: ldp q11, q12, [x3, #224] *)
  0xcb0c01ae; (* 0x0ca4: sub x14, x13, x12 *)
  0x6f7a156d; (* 0x0ca8: usra v13.2d, v11.2d, #6 *)
  0x9b0e7e2f; (* 0x0cac: mul x15, x17, x14 *)
  0xad48386b; (* 0x0cb0: ldp q11, q14, [x3, #256] *)
  0x9b4e7e2e; (* 0x0cb4: smulh x14, x17, x14 *)
  0x6f7a1570; (* 0x0cb8: usra v16.2d, v11.2d, #6 *)
  0xa9514c11; (* 0x0cbc: ldp x17, x19, [x0, #272] *)
  0x4ef085ab; (* 0x0cc0: add v11.2d, v13.2d, v16.2d *)
  0xcb050194; (* 0x0cc4: sub x20, x12, x5 *)
  0x4eeb84e7; (* 0x0cc8: add v7.2d, v7.2d, v11.2d *)
  0x9b147e35; (* 0x0ccc: mul x21, x17, x20 *)
  0xad7c346b; (* 0x0cd0: ldp q11, q13, [x3, #-128] *)
  0x9b547e31; (* 0x0cd4: smulh x17, x17, x20 *)
  0x6f7a156f; (* 0x0cd8: usra v15.2d, v11.2d, #6 *)
  0xa93a5456; (* 0x0cdc: stp x22, x21, [x2, #-96] *)
  0xad7f406b; (* 0x0ce0: ldp q11, q16, [x3, #-32] *)
  0xa93b4450; (* 0x0ce4: stp x16, x17, [x2, #-80] *)
  0x6f7a1571; (* 0x0ce8: usra v17.2d, v11.2d, #6 *)
  0xcb060170; (* 0x0cec: sub x16, x11, x6 *)
  0x4ef185eb; (* 0x0cf0: add v11.2d, v15.2d, v17.2d *)
  0x9b107e71; (* 0x0cf4: mul x17, x19, x16 *)
  0x4eeb8508; (* 0x0cf8: add v8.2d, v8.2d, v11.2d *)
  0x9b507e70; (* 0x0cfc: smulh x16, x19, x16 *)
  0xad403c6b; (* 0x0d00: ldp q11, q15, [x3] *)
  0xa93c444f; (* 0x0d04: stp x15, x17, [x2, #-64] *)
  0x6f7a156c; (* 0x0d08: usra v12.2d, v11.2d, #6 *)
  0xa93d404e; (* 0x0d0c: stp x14, x16, [x2, #-48] *)
  0xad4a446b; (* 0x0d10: ldp q11, q17, [x3, #320] *)
  0xa9463c0e; (* 0x0d14: ldp x14, x15, [x0, #96] *)
  0x6f7a156e; (* 0x0d18: usra v14.2d, v11.2d, #6 *)
  0xcb050130; (* 0x0d1c: sub x16, x9, x5 *)
  0x4eee858b; (* 0x0d20: add v11.2d, v12.2d, v14.2d *)
  0x9b107dd1; (* 0x0d24: mul x17, x14, x16 *)
  0x4eeb8508; (* 0x0d28: add v8.2d, v8.2d, v11.2d *)
  0x9b507dce; (* 0x0d2c: smulh x14, x14, x16 *)
  0xad7d306b; (* 0x0d30: ldp q11, q12, [x3, #-96] *)
  0xcb060150; (* 0x0d34: sub x16, x10, x6 *)
  0x6f7a156d; (* 0x0d38: usra v13.2d, v11.2d, #6 *)
  0x9b107df3; (* 0x0d3c: mul x19, x15, x16 *)
  0xad7e386b; (* 0x0d40: ldp q11, q14, [x3, #-64] *)
  0x9b507def; (* 0x0d44: smulh x15, x15, x16 *)
  0x6f7a1570; (* 0x0d48: usra v16.2d, v11.2d, #6 *)
  0xa9505010; (* 0x0d4c: ldp x16, x20, [x0, #256] *)
  0x4eee858b; (* 0x0d50: add v11.2d, v12.2d, v14.2d *)
  0xcb050155; (* 0x0d54: sub x21, x10, x5 *)
  0x4ef085ac; (* 0x0d58: add v12.2d, v13.2d, v16.2d *)
  0x4eec8529; (* 0x0d5c: add v9.2d, v9.2d, v12.2d *)
  0x9b157e16; (* 0x0d60: mul x22, x16, x21 *)
  0xad42346c; (* 0x0d64: ldp q12, q13, [x3, #64] *)
  0x9b557e10; (* 0x0d68: smulh x16, x16, x21 *)
  0x6f7a158f; (* 0x0d6c: usra v15.2d, v12.2d, #6 *)
  0xa93e5851; (* 0x0d70: stp x17, x22, [x2, #-32] *)
  0x4eed856b; (* 0x0d74: add v11.2d, v11.2d, v13.2d *)
  0xa93f404e; (* 0x0d78: stp x14, x16, [x2, #-16] *)
  0xad43346c; (* 0x0d7c: ldp q12, q13, [x3, #96] *)
  0xcb06012e; (* 0x0d80: sub x14, x9, x6 *)
  0x6f7a1591; (* 0x0d84: usra v17.2d, v12.2d, #6 *)
  0x9b0e7e90; (* 0x0d88: mul x16, x20, x14 *)
  0x4eed856b; (* 0x0d8c: add v11.2d, v11.2d, v13.2d *)
  0x9b4e7e8e; (* 0x0d90: smulh x14, x20, x14 *)
  0x4ef185ec; (* 0x0d94: add v12.2d, v15.2d, v17.2d *)
  0xa94d5011; (* 0x0d98: ldp x17, x20, [x0, #208] *)
  0x4eec8529; (* 0x0d9c: add v9.2d, v9.2d, v12.2d *)
  0xcb0901b5; (* 0x0da0: sub x21, x13, x9 *)
  0x4eca796c; (* 0x0da4: zip2 v12.2d, v11.2d, v10.2d *)
  0x9b157e36; (* 0x0da8: mul x22, x17, x21 *)
  0x6ef8458c; (* 0x0dac: ushl v12.2d, v12.2d, v24.2d *)
  0x9b557e31; (* 0x0db0: smulh x17, x17, x21 *)
  0x4eec84c6; (* 0x0db4: add v6.2d, v6.2d, v12.2d *)
  0xcb0a01b5; (* 0x0db8: sub x21, x13, x10 *)
  0x4eea856a; (* 0x0dbc: add v10.2d, v11.2d, v10.2d *)
  0x9b157e97; (* 0x0dc0: mul x23, x20, x21 *)
  0x4ee58545; (* 0x0dc4: add v5.2d, v10.2d, v5.2d *)
  0x9b557e94; (* 0x0dc8: smulh x20, x20, x21 *)
  0x4e3f1cca; (* 0x0dcc: and v10.16b, v6.16b, v31.16b *)
  0xa9004057; (* 0x0dd0: stp x23, x16, [x2] *)
  0x4e3f1ceb; (* 0x0dd4: and v11.16b, v7.16b, v31.16b *)
  0xa9013854; (* 0x0dd8: stp x20, x14, [x2, #16] *)
  0x4e3f1d0c; (* 0x0ddc: and v12.16b, v8.16b, v31.16b *)
  0xa94c400e; (* 0x0de0: ldp x14, x16, [x0, #192] *)
  0x4e3e1d2d; (* 0x0de4: and v13.16b, v9.16b, v30.16b *)
  0xcb0701b4; (* 0x0de8: sub x20, x13, x7 *)
  0x4e3d1cae; (* 0x0dec: and v14.16b, v5.16b, v29.16b *)
  0x9b147dd5; (* 0x0df0: mul x21, x14, x20 *)
  0x6f4604c6; (* 0x0df4: ushr v6.2d, v6.2d, #58 *)
  0x9b547dce; (* 0x0df8: smulh x14, x14, x20 *)
  0x6f4604e7; (* 0x0dfc: ushr v7.2d, v7.2d, #58 *)
  0xcb0801ad; (* 0x0e00: sub x13, x13, x8 *)
  0x6f460508; (* 0x0e04: ushr v8.2d, v8.2d, #58 *)
  0x9b0d7e14; (* 0x0e08: mul x20, x16, x13 *)
  0x6efc4529; (* 0x0e0c: ushl v9.2d, v9.2d, v28.2d *)
  0x9b4d7e0d; (* 0x0e10: smulh x13, x16, x13 *)
  0x6f4604a5; (* 0x0e14: ushr v5.2d, v5.2d, #58 *)
  0xa9025854; (* 0x0e18: stp x20, x22, [x2, #32] *)
  0x6e054125; (* 0x0e1c: ext v5.16b, v9.16b, v5.16b, #8 *)
  0xa903444d; (* 0x0e20: stp x13, x17, [x2, #48] *)
  0x4ee58545; (* 0x0e24: add v5.2d, v10.2d, v5.2d *)
  0xa952400d; (* 0x0e28: ldp x13, x16, [x0, #288] *)
  0x4ee68566; (* 0x0e2c: add v6.2d, v11.2d, v6.2d *)
  0xcb070151; (* 0x0e30: sub x17, x10, x7 *)
  0x4ee78587; (* 0x0e34: add v7.2d, v12.2d, v7.2d *)
  0x9b117db4; (* 0x0e38: mul x20, x13, x17 *)
  0x4ee885a8; (* 0x0e3c: add v8.2d, v13.2d, v8.2d *)
  0x9b517dad; (* 0x0e40: smulh x13, x13, x17 *)
  0x4ee985c9; (* 0x0e44: add v9.2d, v14.2d, v9.2d *)
  0xa9045053; (* 0x0e48: stp x19, x20, [x2, #64] *)
  0x4f4354a5; (* 0x0e4c: shl v5.2d, v5.2d, #3 *)
  0xa905344f; (* 0x0e50: stp x15, x13, [x2, #80] *)
  0x4f4354c6; (* 0x0e54: shl v6.2d, v6.2d, #3 *)
  0xcb08012d; (* 0x0e58: sub x13, x9, x8 *)
  0x4f4354e7; (* 0x0e5c: shl v7.2d, v7.2d, #3 *)
  0x9b0d7e0f; (* 0x0e60: mul x15, x16, x13 *)
  0x4f435508; (* 0x0e64: shl v8.2d, v8.2d, #3 *)
  0x9b4d7e0d; (* 0x0e68: smulh x13, x16, x13 *)
  0x4f435529; (* 0x0e6c: shl v9.2d, v9.2d, #3 *)
  0xa9484410; (* 0x0e70: ldp x16, x17, [x0, #128] *)
  0xad001885; (* 0x0e74: stp q5, q6, [x4] *)
  0xcb070133; (* 0x0e78: sub x19, x9, x7 *)
  0xad012087; (* 0x0e7c: stp q7, q8, [x4, #32] *)
  0x9b137e14; (* 0x0e80: mul x20, x16, x19 *)
  0x3d801089; (* 0x0e84: str q9, [x4, #64] *)
  0x9b537e10; (* 0x0e88: smulh x16, x16, x19 *)
  0x6ef644aa; (* 0x0e8c: ushl v10.2d, v5.2d, v22.2d *)
  0xa9063c54; (* 0x0e90: stp x20, x15, [x2, #96] *)
  0x6ef644cb; (* 0x0e94: ushl v11.2d, v6.2d, v22.2d *)
  0xa9073450; (* 0x0e98: stp x16, x13, [x2, #112] *)
  0x6ef644ec; (* 0x0e9c: ushl v12.2d, v7.2d, v22.2d *)
  0xcb08014d; (* 0x0ea0: sub x13, x10, x8 *)
  0x6ef6450d; (* 0x0ea4: ushl v13.2d, v8.2d, v22.2d *)
  0x4e080529; (* 0x0ea8: dup v9.2d, v9.d[0] *)
  0x9b0d7e2f; (* 0x0eac: mul x15, x17, x13 *)
  0x6ef64529; (* 0x0eb0: ushl v9.2d, v9.2d, v22.2d *)
  0x9b4d7e2d; (* 0x0eb4: smulh x13, x17, x13 *)
  0x6eeb854e; (* 0x0eb8: sub v14.2d, v10.2d, v11.2d *)
  0xa9494410; (* 0x0ebc: ldp x16, x17, [x0, #144] *)
  0x6eec854f; (* 0x0ec0: sub v15.2d, v10.2d, v12.2d *)
  0xcb070173; (* 0x0ec4: sub x19, x11, x7 *)
  0xad02bc8e; (* 0x0ec8: stp q14, q15, [x4, #80] *)
  0x9b137e14; (* 0x0ecc: mul x20, x16, x19 *)
  0x6eed854e; (* 0x0ed0: sub v14.2d, v10.2d, v13.2d *)
  0x9b537e10; (* 0x0ed4: smulh x16, x16, x19 *)
  0x6eec856f; (* 0x0ed8: sub v15.2d, v11.2d, v12.2d *)
  0xa908504f; (* 0x0edc: stp x15, x20, [x2, #128] *)
  0xad03bc8e; (* 0x0ee0: stp q14, q15, [x4, #112] *)
  0xa909404d; (* 0x0ee4: stp x13, x16, [x2, #144] *)
  0x6eed856e; (* 0x0ee8: sub v14.2d, v11.2d, v13.2d *)
  0xcb08018d; (* 0x0eec: sub x13, x12, x8 *)
  0x6eed858f; (* 0x0ef0: sub v15.2d, v12.2d, v13.2d *)
  0x9b0d7e2f; (* 0x0ef4: mul x15, x17, x13 *)
  0xad04bc8e; (* 0x0ef8: stp q14, q15, [x4, #144] *)
  0x9b4d7e2d; (* 0x0efc: smulh x13, x17, x13 *)
  0x6ee9854a; (* 0x0f00: sub v10.2d, v10.2d, v9.2d *)
  0xa9534410; (* 0x0f04: ldp x16, x17, [x0, #304] *)
  0x6ee9856b; (* 0x0f08: sub v11.2d, v11.2d, v9.2d *)
  0xcb070193; (* 0x0f0c: sub x19, x12, x7 *)
  0xad05ac8a; (* 0x0f10: stp q10, q11, [x4, #176] *)
  0x9b137e14; (* 0x0f14: mul x20, x16, x19 *)
  0x6ee9858a; (* 0x0f18: sub v10.2d, v12.2d, v9.2d *)
  0x9b537e10; (* 0x0f1c: smulh x16, x16, x19 *)
  0x6ee985a9; (* 0x0f20: sub v9.2d, v13.2d, v9.2d *)
  0xa90a5454; (* 0x0f24: stp x20, x21, [x2, #160] *)
  0xad06a48a; (* 0x0f28: stp q10, q9, [x4, #208] *)
  0xa90b3850; (* 0x0f2c: stp x16, x14, [x2, #176] *)
  0x6e0640c9; (* 0x0f30: ext v9.16b, v6.16b, v6.16b, #8 *)
  0xcb08016e; (* 0x0f34: sub x14, x11, x8 *)
  0x6ee984a9; (* 0x0f38: sub v9.2d, v5.2d, v9.2d *)
  0x9b0e7e30; (* 0x0f3c: mul x16, x17, x14 *)
  0x6e0740ea; (* 0x0f40: ext v10.16b, v7.16b, v7.16b, #8 *)
  0x9b4e7e2e; (* 0x0f44: smulh x14, x17, x14 *)
  0x6eea84ab; (* 0x0f48: sub v11.2d, v5.2d, v10.2d *)
  0xa90c3c50; (* 0x0f4c: stp x16, x15, [x2, #192] *)
  0xad07ac89; (* 0x0f50: stp q9, q11, [x4, #240] *)
  0xa90d344e; (* 0x0f54: stp x14, x13, [x2, #208] *)
  0x6e084109; (* 0x0f58: ext v9.16b, v8.16b, v8.16b, #8 *)
  0xa94f380d; (* 0x0f5c: ldp x13, x14, [x0, #240] *)
  0x6ee984ab; (* 0x0f60: sub v11.2d, v5.2d, v9.2d *)
  0xcb05010f; (* 0x0f64: sub x15, x8, x5 *)
  0x6eea84ca; (* 0x0f68: sub v10.2d, v6.2d, v10.2d *)
  0x9b0f7db0; (* 0x0f6c: mul x16, x13, x15 *)
  0xad08a88b; (* 0x0f70: stp q11, q10, [x4, #272] *)
  0x9b4f7dad; (* 0x0f74: smulh x13, x13, x15 *)
  0x6ee984ca; (* 0x0f78: sub v10.2d, v6.2d, v9.2d *)
  0xcb0600ef; (* 0x0f7c: sub x15, x7, x6 *)
  0x4f41554a; (* 0x0f80: shl v10.2d, v10.2d, #1 *)
  0x9b0f7dd1; (* 0x0f84: mul x17, x14, x15 *)
  0x6ee984e9; (* 0x0f88: sub v9.2d, v7.2d, v9.2d *)
  0x9b4f7dce; (* 0x0f8c: smulh x14, x14, x15 *)
  0x4f415529; (* 0x0f90: shl v9.2d, v9.2d, #1 *)
  0xa9544c0f; (* 0x0f94: ldp x15, x19, [x0, #320] *)
  0xad09a48a; (* 0x0f98: stp q10, q9, [x4, #304] *)
  0xcb090194; (* 0x0f9c: sub x20, x12, x9 *)
  0x4ec628a9; (* 0x0fa0: trn1 v9.2d, v5.2d, v6.2d *)
  0x9b147df5; (* 0x0fa4: mul x21, x15, x20 *)
  0x4ec668a5; (* 0x0fa8: trn2 v5.2d, v5.2d, v6.2d *)
  0x9b547def; (* 0x0fac: smulh x15, x15, x20 *)
  0x6ee58525; (* 0x0fb0: sub v5.2d, v9.2d, v5.2d *)
  0xa90e4055; (* 0x0fb4: stp x21, x16, [x2, #224] *)
  0x4ec828e6; (* 0x0fb8: trn1 v6.2d, v7.2d, v8.2d *)
  0xa90f344f; (* 0x0fbc: stp x15, x13, [x2, #240] *)
  0x4ec868e7; (* 0x0fc0: trn2 v7.2d, v7.2d, v8.2d *)
  0xcb0a016d; (* 0x0fc4: sub x13, x11, x10 *)
  0x6ee784c6; (* 0x0fc8: sub v6.2d, v6.2d, v7.2d *)
  0x9b0d7e6f; (* 0x0fcc: mul x15, x19, x13 *)
  0x4f4154c6; (* 0x0fd0: shl v6.2d, v6.2d, #1 *)
  0x9b4d7e6d; (* 0x0fd4: smulh x13, x19, x13 *)
  0xad0a9885; (* 0x0fd8: stp q5, q6, [x4, #336] *)
  0xa910444f; (* 0x0fdc: stp x15, x17, [x2, #256] *)
  0xa911384d; (* 0x0fe0: stp x13, x14, [x2, #272] *)
  0xa955380d; (* 0x0fe4: ldp x13, x14, [x0, #336] *)
  0xcb0500c5; (* 0x0fe8: sub x5, x6, x5 *)
  0x9b057da6; (* 0x0fec: mul x6, x13, x5 *)
  0x9b457da5; (* 0x0ff0: smulh x5, x13, x5 *)
  0xcb070107; (* 0x0ff4: sub x7, x8, x7 *)
  0x9b077dc8; (* 0x0ff8: mul x8, x14, x7 *)
  0x9b477dc7; (* 0x0ffc: smulh x7, x14, x7 *)
  0xa956380d; (* 0x1000: ldp x13, x14, [x0, #352] *)
  0xcb090149; (* 0x1004: sub x9, x10, x9 *)
  0x9b097daa; (* 0x1008: mul x10, x13, x9 *)
  0x9b497da9; (* 0x100c: smulh x9, x13, x9 *)
  0xa912184a; (* 0x1010: stp x10, x6, [x2, #288] *)
  0xa9131449; (* 0x1014: stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* 0x1018: sub x5, x12, x11 *)
  0x9b057dc6; (* 0x101c: mul x6, x14, x5 *)
  0x9b457dc5; (* 0x1020: smulh x5, x14, x5 *)
  0xa9142046; (* 0x1024: stp x6, x8, [x2, #320] *)
  0xa9151c45; (* 0x1028: stp x5, x7, [x2, #336] *)
  0xd2760042; (* 0x102c: eor x2, x2, #0x400 *)
  0xd65f03c0; (* 0x1030: ret *)
  0xd503201f; (* 0x1034: nop *)
  0xd503201f; (* 0x1038: nop *)
  0xd503201f; (* 0x103c: nop *)
  0xad400400; (* 0x1040: ldp q0, q1, [x0] *)
  0xad410c02; (* 0x1044: ldp q2, q3, [x0, #32] *)
  0x3dc01004; (* 0x1048: ldr q4, [x0, #64] *)
  0xad401825; (* 0x104c: ldp q5, q6, [x1] *)
  0xad412027; (* 0x1050: ldp q7, q8, [x1, #32] *)
  0x3dc01029; (* 0x1054: ldr q9, [x1, #64] *)
  0x4f4457ea; (* 0x1058: shl v10.2d, v31.2d, #4 *)
  0x4f4457cb; (* 0x105c: shl v11.2d, v30.2d, #4 *)
  0x4ee5840c; (* 0x1060: add v12.2d, v0.2d, v5.2d *)
  0x6ee58400; (* 0x1064: sub v0.2d, v0.2d, v5.2d *)
  0x4eea8400; (* 0x1068: add v0.2d, v0.2d, v10.2d *)
  0x4ee68425; (* 0x106c: add v5.2d, v1.2d, v6.2d *)
  0x6ee68421; (* 0x1070: sub v1.2d, v1.2d, v6.2d *)
  0x4eea8421; (* 0x1074: add v1.2d, v1.2d, v10.2d *)
  0x4ee78446; (* 0x1078: add v6.2d, v2.2d, v7.2d *)
  0x6ee78442; (* 0x107c: sub v2.2d, v2.2d, v7.2d *)
  0x4eea8442; (* 0x1080: add v2.2d, v2.2d, v10.2d *)
  0x4ee88467; (* 0x1084: add v7.2d, v3.2d, v8.2d *)
  0x6ee88463; (* 0x1088: sub v3.2d, v3.2d, v8.2d *)
  0x4eeb8463; (* 0x108c: add v3.2d, v3.2d, v11.2d *)
  0x4ee98488; (* 0x1090: add v8.2d, v4.2d, v9.2d *)
  0x6ee98484; (* 0x1094: sub v4.2d, v4.2d, v9.2d *)
  0x4eea8484; (* 0x1098: add v4.2d, v4.2d, v10.2d *)
  0x4f4357e9; (* 0x109c: shl v9.2d, v31.2d, #3 *)
  0x4f4357ca; (* 0x10a0: shl v10.2d, v30.2d, #3 *)
  0x4e291d8b; (* 0x10a4: and v11.16b, v12.16b, v9.16b *)
  0x4e291cad; (* 0x10a8: and v13.16b, v5.16b, v9.16b *)
  0x4e291cce; (* 0x10ac: and v14.16b, v6.16b, v9.16b *)
  0x4e2a1cef; (* 0x10b0: and v15.16b, v7.16b, v10.16b *)
  0x4e291d10; (* 0x10b4: and v16.16b, v8.16b, v9.16b *)
  0x6eeb858c; (* 0x10b8: sub v12.2d, v12.2d, v11.2d *)
  0x6eed84a5; (* 0x10bc: sub v5.2d, v5.2d, v13.2d *)
  0x6eee84c6; (* 0x10c0: sub v6.2d, v6.2d, v14.2d *)
  0x6eef84e7; (* 0x10c4: sub v7.2d, v7.2d, v15.2d *)
  0x6ef08508; (* 0x10c8: sub v8.2d, v8.2d, v16.2d *)
  0x6f46158d; (* 0x10cc: usra v13.2d, v12.2d, #58 *)
  0x6f4614ae; (* 0x10d0: usra v14.2d, v5.2d, #58 *)
  0x6f4614cf; (* 0x10d4: usra v15.2d, v6.2d, #58 *)
  0x6efc44e5; (* 0x10d8: ushl v5.2d, v7.2d, v28.2d *)
  0x6f460506; (* 0x10dc: ushr v6.2d, v8.2d, #58 *)
  0x4ee58607; (* 0x10e0: add v7.2d, v16.2d, v5.2d *)
  0x6e0640a5; (* 0x10e4: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58565; (* 0x10e8: add v5.2d, v11.2d, v5.2d *)
  0xad003485; (* 0x10ec: stp q5, q13, [x4] *)
  0xad013c8e; (* 0x10f0: stp q14, q15, [x4, #32] *)
  0x3d801087; (* 0x10f4: str q7, [x4, #64] *)
  0x4e291c05; (* 0x10f8: and v5.16b, v0.16b, v9.16b *)
  0x4e291c26; (* 0x10fc: and v6.16b, v1.16b, v9.16b *)
  0x4e291c47; (* 0x1100: and v7.16b, v2.16b, v9.16b *)
  0x4e2a1c68; (* 0x1104: and v8.16b, v3.16b, v10.16b *)
  0x4e291c89; (* 0x1108: and v9.16b, v4.16b, v9.16b *)
  0x6ee58400; (* 0x110c: sub v0.2d, v0.2d, v5.2d *)
  0x6ee68421; (* 0x1110: sub v1.2d, v1.2d, v6.2d *)
  0x6ee78442; (* 0x1114: sub v2.2d, v2.2d, v7.2d *)
  0x6ee88463; (* 0x1118: sub v3.2d, v3.2d, v8.2d *)
  0x6ee98484; (* 0x111c: sub v4.2d, v4.2d, v9.2d *)
  0x6f461406; (* 0x1120: usra v6.2d, v0.2d, #58 *)
  0x6f461427; (* 0x1124: usra v7.2d, v1.2d, #58 *)
  0x6f461448; (* 0x1128: usra v8.2d, v2.2d, #58 *)
  0x6efc4460; (* 0x112c: ushl v0.2d, v3.2d, v28.2d *)
  0x6f460481; (* 0x1130: ushr v1.2d, v4.2d, #58 *)
  0x4ee08522; (* 0x1134: add v2.2d, v9.2d, v0.2d *)
  0x6e014000; (* 0x1138: ext v0.16b, v0.16b, v1.16b, #8 *)
  0x4ee084a0; (* 0x113c: add v0.2d, v5.2d, v0.2d *)
  0xad0018a0; (* 0x1140: stp q0, q6, [x5] *)
  0xad0120a7; (* 0x1144: stp q7, q8, [x5, #32] *)
  0x3d8010a2; (* 0x1148: str q2, [x5, #64] *)
  0xd65f03c0; (* 0x114c: ret *)
  0xd503201f; (* 0x1150: nop *)
  0xd503201f; (* 0x1154: nop *)
  0xd503201f; (* 0x1158: nop *)
  0xd503201f; (* 0x115c: nop *)
  0xd503201f; (* 0x1160: nop *)
  0xd503201f; (* 0x1164: nop *)
  0xd503201f; (* 0x1168: nop *)
  0xd503201f; (* 0x116c: nop *)
  0xd503201f; (* 0x1170: nop *)
  0xd503201f; (* 0x1174: nop *)
  0xd503201f; (* 0x1178: nop *)
  0xd503201f; (* 0x117c: nop *)
  0xad400460; (* 0x1180: ldp q0, q1, [x3] *)
  0xad410c62; (* 0x1184: ldp q2, q3, [x3, #32] *)
  0xad401404; (* 0x1188: ldp q4, q5, [x0] *)
  0xad411c06; (* 0x118c: ldp q6, q7, [x0, #32] *)
  0x3dc01008; (* 0x1190: ldr q8, [x0, #64] *)
  0xad402829; (* 0x1194: ldp q9, q10, [x1] *)
  0xad41302b; (* 0x1198: ldp q11, q12, [x1, #32] *)
  0x3dc0102d; (* 0x119c: ldr q13, [x1, #64] *)
  0x6ee04484; (* 0x11a0: ushl v4.2d, v4.2d, v0.2d *)
  0x6e211d29; (* 0x11a4: eor v9.16b, v9.16b, v1.16b *)
  0x4ee98484; (* 0x11a8: add v4.2d, v4.2d, v9.2d *)
  0x4ee28484; (* 0x11ac: add v4.2d, v4.2d, v2.2d *)
  0x6ee044a5; (* 0x11b0: ushl v5.2d, v5.2d, v0.2d *)
  0x6e211d49; (* 0x11b4: eor v9.16b, v10.16b, v1.16b *)
  0x4ee984a5; (* 0x11b8: add v5.2d, v5.2d, v9.2d *)
  0x4ee284a5; (* 0x11bc: add v5.2d, v5.2d, v2.2d *)
  0x6ee044c6; (* 0x11c0: ushl v6.2d, v6.2d, v0.2d *)
  0x6e211d69; (* 0x11c4: eor v9.16b, v11.16b, v1.16b *)
  0x4ee984c6; (* 0x11c8: add v6.2d, v6.2d, v9.2d *)
  0x4ee284c6; (* 0x11cc: add v6.2d, v6.2d, v2.2d *)
  0x6ee044e7; (* 0x11d0: ushl v7.2d, v7.2d, v0.2d *)
  0x6e211d89; (* 0x11d4: eor v9.16b, v12.16b, v1.16b *)
  0x4ee984e7; (* 0x11d8: add v7.2d, v7.2d, v9.2d *)
  0x4ee384e3; (* 0x11dc: add v3.2d, v7.2d, v3.2d *)
  0x6ee04500; (* 0x11e0: ushl v0.2d, v8.2d, v0.2d *)
  0x6e211da1; (* 0x11e4: eor v1.16b, v13.16b, v1.16b *)
  0x4ee18400; (* 0x11e8: add v0.2d, v0.2d, v1.2d *)
  0x4ee28400; (* 0x11ec: add v0.2d, v0.2d, v2.2d *)
  0x4f4357e1; (* 0x11f0: shl v1.2d, v31.2d, #3 *)
  0x4f4357c2; (* 0x11f4: shl v2.2d, v30.2d, #3 *)
  0x4e211c87; (* 0x11f8: and v7.16b, v4.16b, v1.16b *)
  0x4e211ca8; (* 0x11fc: and v8.16b, v5.16b, v1.16b *)
  0x4e211cc9; (* 0x1200: and v9.16b, v6.16b, v1.16b *)
  0x4e221c62; (* 0x1204: and v2.16b, v3.16b, v2.16b *)
  0x4e211c01; (* 0x1208: and v1.16b, v0.16b, v1.16b *)
  0x6ee78484; (* 0x120c: sub v4.2d, v4.2d, v7.2d *)
  0x6ee884a5; (* 0x1210: sub v5.2d, v5.2d, v8.2d *)
  0x6ee984c6; (* 0x1214: sub v6.2d, v6.2d, v9.2d *)
  0x6ee28463; (* 0x1218: sub v3.2d, v3.2d, v2.2d *)
  0x6ee18400; (* 0x121c: sub v0.2d, v0.2d, v1.2d *)
  0x6f461488; (* 0x1220: usra v8.2d, v4.2d, #58 *)
  0x6f4614a9; (* 0x1224: usra v9.2d, v5.2d, #58 *)
  0x6f4614c2; (* 0x1228: usra v2.2d, v6.2d, #58 *)
  0x6efc4463; (* 0x122c: ushl v3.2d, v3.2d, v28.2d *)
  0x6f460400; (* 0x1230: ushr v0.2d, v0.2d, #58 *)
  0x4ee38421; (* 0x1234: add v1.2d, v1.2d, v3.2d *)
  0x6e004060; (* 0x1238: ext v0.16b, v3.16b, v0.16b, #8 *)
  0x4ee084e0; (* 0x123c: add v0.2d, v7.2d, v0.2d *)
  0xad002080; (* 0x1240: stp q0, q8, [x4] *)
  0xad010889; (* 0x1244: stp q9, q2, [x4, #32] *)
  0x3d801081; (* 0x1248: str q1, [x4, #64] *)
  0xd65f03c0; (* 0x124c: ret *)
  0xd503201f; (* 0x1250: nop *)
  0xd503201f; (* 0x1254: nop *)
  0xd503201f; (* 0x1258: nop *)
  0xd503201f; (* 0x125c: nop *)
  0xd503201f; (* 0x1260: nop *)
  0xd503201f; (* 0x1264: nop *)
  0xd503201f; (* 0x1268: nop *)
  0xd503201f; (* 0x126c: nop *)
  0xd503201f; (* 0x1270: nop *)
  0xd503201f; (* 0x1274: nop *)
  0xd503201f; (* 0x1278: nop *)
  0xd503201f; (* 0x127c: nop *)
  0xad4018a5; (* 0x1280: ldp q5, q6, [x5] *)
  0xad4120a7; (* 0x1284: ldp q7, q8, [x5, #32] *)
  0x3dc010a9; (* 0x1288: ldr q9, [x5, #64] *)
  0x6ef644aa; (* 0x128c: ushl v10.2d, v5.2d, v22.2d *)
  0x6ef644cb; (* 0x1290: ushl v11.2d, v6.2d, v22.2d *)
  0x6ef644ec; (* 0x1294: ushl v12.2d, v7.2d, v22.2d *)
  0x6ef6450d; (* 0x1298: ushl v13.2d, v8.2d, v22.2d *)
  0x4e080529; (* 0x129c: dup v9.2d, v9.d[0] *)
  0x6ef64529; (* 0x12a0: ushl v9.2d, v9.2d, v22.2d *)
  0x6eeb854e; (* 0x12a4: sub v14.2d, v10.2d, v11.2d *)
  0x6eec854f; (* 0x12a8: sub v15.2d, v10.2d, v12.2d *)
  0xad02bcae; (* 0x12ac: stp q14, q15, [x5, #80] *)
  0x6eed854e; (* 0x12b0: sub v14.2d, v10.2d, v13.2d *)
  0x6eec856f; (* 0x12b4: sub v15.2d, v11.2d, v12.2d *)
  0xad03bcae; (* 0x12b8: stp q14, q15, [x5, #112] *)
  0x6eed856e; (* 0x12bc: sub v14.2d, v11.2d, v13.2d *)
  0x6eed858f; (* 0x12c0: sub v15.2d, v12.2d, v13.2d *)
  0xad04bcae; (* 0x12c4: stp q14, q15, [x5, #144] *)
  0x6ee9854a; (* 0x12c8: sub v10.2d, v10.2d, v9.2d *)
  0x6ee9856b; (* 0x12cc: sub v11.2d, v11.2d, v9.2d *)
  0xad05acaa; (* 0x12d0: stp q10, q11, [x5, #176] *)
  0x6ee9858a; (* 0x12d4: sub v10.2d, v12.2d, v9.2d *)
  0x6ee985a9; (* 0x12d8: sub v9.2d, v13.2d, v9.2d *)
  0xad06a4aa; (* 0x12dc: stp q10, q9, [x5, #208] *)
  0x6e0640c9; (* 0x12e0: ext v9.16b, v6.16b, v6.16b, #8 *)
  0x6ee984a9; (* 0x12e4: sub v9.2d, v5.2d, v9.2d *)
  0x6e0740ea; (* 0x12e8: ext v10.16b, v7.16b, v7.16b, #8 *)
  0x6eea84ab; (* 0x12ec: sub v11.2d, v5.2d, v10.2d *)
  0xad07aca9; (* 0x12f0: stp q9, q11, [x5, #240] *)
  0x6e084109; (* 0x12f4: ext v9.16b, v8.16b, v8.16b, #8 *)
  0x6ee984ab; (* 0x12f8: sub v11.2d, v5.2d, v9.2d *)
  0x6eea84ca; (* 0x12fc: sub v10.2d, v6.2d, v10.2d *)
  0xad08a8ab; (* 0x1300: stp q11, q10, [x5, #272] *)
  0x6ee984ca; (* 0x1304: sub v10.2d, v6.2d, v9.2d *)
  0x4f41554a; (* 0x1308: shl v10.2d, v10.2d, #1 *)
  0x6ee984e9; (* 0x130c: sub v9.2d, v7.2d, v9.2d *)
  0x4f415529; (* 0x1310: shl v9.2d, v9.2d, #1 *)
  0xad09a4aa; (* 0x1314: stp q10, q9, [x5, #304] *)
  0x4ec628a9; (* 0x1318: trn1 v9.2d, v5.2d, v6.2d *)
  0x4ec668a5; (* 0x131c: trn2 v5.2d, v5.2d, v6.2d *)
  0x6ee58525; (* 0x1320: sub v5.2d, v9.2d, v5.2d *)
  0x4ec828e6; (* 0x1324: trn1 v6.2d, v7.2d, v8.2d *)
  0x4ec868e7; (* 0x1328: trn2 v7.2d, v7.2d, v8.2d *)
  0x6ee784c6; (* 0x132c: sub v6.2d, v6.2d, v7.2d *)
  0x4f4154c6; (* 0x1330: shl v6.2d, v6.2d, #1 *)
  0xad0a98a5; (* 0x1334: stp q5, q6, [x5, #336] *)
  0xd65f03c0; (* 0x1338: ret *)
  0xd503201f; (* 0x133c: nop *)
  0xa9b653f3; (* 0x1340: stp x19, x20, [sp, #-160]! *)
  0xa9015bf5; (* 0x1344: stp x21, x22, [sp, #16] *)
  0xa90263f7; (* 0x1348: stp x23, x24, [sp, #32] *)
  0xa9036bf9; (* 0x134c: stp x25, x26, [sp, #48] *)
  0xa90473fb; (* 0x1350: stp x27, x28, [sp, #64] *)
  0xa9057bfd; (* 0x1354: stp x29, x30, [sp, #80] *)
  0x6d0627e8; (* 0x1358: stp d8, d9, [sp, #96] *)
  0x6d072fea; (* 0x135c: stp d10, d11, [sp, #112] *)
  0x6d0837ec; (* 0x1360: stp d12, d13, [sp, #128] *)
  0x6d093fee; (* 0x1364: stp d14, d15, [sp, #144] *)
  0x910003fd; (* 0x1368: mov x29, sp *)
  0x910003e9; (* 0x136c: mov x9, sp *)
  0xd140092a; (* 0x1370: sub x10, x9, #0x2, lsl #12 *)
  0xd106014a; (* 0x1374: sub x10, x10, #0x180 *)
  0x9275d15f; (* 0x1378: and sp, x10, #0xfffffffffffff800 *)
  0x910c83ea; (* 0x137c: add x10, sp, #0x320 *)
  0xf9000140; (* 0x1380: str x0, [x10] *)
  0xf9000942; (* 0x1384: str x2, [x10, #16] *)
  0x910b43e9; (* 0x1388: add x9, sp, #0x2d0 *)
  0x6f00e405; (* 0x138c: movi v5.2d, #0x0 *)
  0xad001525; (* 0x1390: stp q5, q5, [x9] *)
  0xad011525; (* 0x1394: stp q5, q5, [x9, #32] *)
  0x3d801125; (* 0x1398: str q5, [x9, #64] *)
  0x9102804a; (* 0x139c: add x10, x2, #0xa0 *)
  0xad401945; (* 0x13a0: ldp q5, q6, [x10] *)
  0xad414147; (* 0x13a4: ldp q7, q16, [x10, #32] *)
  0x910d83e9; (* 0x13a8: add x9, sp, #0x360 *)
  0xad001925; (* 0x13ac: stp q5, q6, [x9] *)
  0xad014127; (* 0x13b0: stp q7, q16, [x9, #32] *)
  0xad421945; (* 0x13b4: ldp q5, q6, [x10, #64] *)
  0xad434147; (* 0x13b8: ldp q7, q16, [x10, #96] *)
  0x910e83e9; (* 0x13bc: add x9, sp, #0x3a0 *)
  0xad001925; (* 0x13c0: stp q5, q6, [x9] *)
  0xad014127; (* 0x13c4: stp q7, q16, [x9, #32] *)
  0xad441945; (* 0x13c8: ldp q5, q6, [x10, #128] *)
  0xad454147; (* 0x13cc: ldp q7, q16, [x10, #160] *)
  0x911b43e9; (* 0x13d0: add x9, sp, #0x6d0 *)
  0xad001925; (* 0x13d4: stp q5, q6, [x9] *)
  0xad014127; (* 0x13d8: stp q7, q16, [x9, #32] *)
  0xad461945; (* 0x13dc: ldp q5, q6, [x10, #192] *)
  0xad474147; (* 0x13e0: ldp q7, q16, [x10, #224] *)
  0x911c43e9; (* 0x13e4: add x9, sp, #0x710 *)
  0xad001925; (* 0x13e8: stp q5, q6, [x9] *)
  0xad014127; (* 0x13ec: stp q7, q16, [x9, #32] *)
  0xad481945; (* 0x13f0: ldp q5, q6, [x10, #256] *)
  0xad494147; (* 0x13f4: ldp q7, q16, [x10, #288] *)
  0x911d43e9; (* 0x13f8: add x9, sp, #0x750 *)
  0xad001925; (* 0x13fc: stp q5, q6, [x9] *)
  0xad014127; (* 0x1400: stp q7, q16, [x9, #32] *)
  0xaa0203e9; (* 0x1404: mov x9, x2 *)
  0xad405d36; (* 0x1408: ldp q22, q23, [x9] *)
  0xad416538; (* 0x140c: ldp q24, q25, [x9, #32] *)
  0xad426d3a; (* 0x1410: ldp q26, q27, [x9, #64] *)
  0xad43753c; (* 0x1414: ldp q28, q29, [x9, #96] *)
  0xad447d3e; (* 0x1418: ldp q30, q31, [x9, #128] *)
  0x6f00e400; (* 0x141c: movi v0.2d, #0x0 *)
  0x6f00e401; (* 0x1420: movi v1.2d, #0x0 *)
  0x6f00e402; (* 0x1424: movi v2.2d, #0x0 *)
  0x6f00e403; (* 0x1428: movi v3.2d, #0x0 *)
  0x6f00e404; (* 0x142c: movi v4.2d, #0x0 *)
  0xaa0103fb; (* 0x1430: mov x27, x1 *)
  0x914007fc; (* 0x1434: add x28, sp, #0x1, lsl #12 *)
  0x9120039c; (* 0x1438: add x28, x28, #0x800 *)
  0xd280005a; (* 0x143c: mov x26, #0x2 // #2 *)
  0x91000360; (* 0x1440: add x0, x27, #0x0 *)
  0x91028361; (* 0x1444: add x1, x27, #0xa0 *)
  0x91000384; (* 0x1448: add x4, x28, #0x0 *)
  0x91014385; (* 0x144c: add x5, x28, #0x50 *)
  0x97fffefc; (* 0x1450: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x91014385; (* 0x1454: add x5, x28, #0x50 *)
  0x97ffff8a; (* 0x1458: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x91050360; (* 0x145c: add x0, x27, #0x140 *)
  0x91078361; (* 0x1460: add x1, x27, #0x1e0 *)
  0x91070384; (* 0x1464: add x4, x28, #0x1c0 *)
  0x91084385; (* 0x1468: add x5, x28, #0x210 *)
  0x97fffef5; (* 0x146c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x91084385; (* 0x1470: add x5, x28, #0x210 *)
  0x97ffff83; (* 0x1474: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x91014360; (* 0x1478: add x0, x27, #0x50 *)
  0x9103c361; (* 0x147c: add x1, x27, #0xf0 *)
  0x910e0384; (* 0x1480: add x4, x28, #0x380 *)
  0x910f4385; (* 0x1484: add x5, x28, #0x3d0 *)
  0x97fffeee; (* 0x1488: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x91064360; (* 0x148c: add x0, x27, #0x190 *)
  0x9108c361; (* 0x1490: add x1, x27, #0x230 *)
  0x91108384; (* 0x1494: add x4, x28, #0x420 *)
  0x9111c385; (* 0x1498: add x5, x28, #0x470 *)
  0x97fffee9; (* 0x149c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x910a037b; (* 0x14a0: add x27, x27, #0x280 *)
  0x9113039c; (* 0x14a4: add x28, x28, #0x4c0 *)
  0xf100075a; (* 0x14a8: subs x26, x26, #0x1 *)
  0x54fffca1; (* 0x14ac: b.ne 1c40 <Lp521_jscalarmulbase_alt_cb_n1_1> // b.any *)
  0xaa1b03f8; (* 0x14b0: mov x24, x27 *)
  0x914007fc; (* 0x14b4: add x28, sp, #0x1, lsl #12 *)
  0x9120039c; (* 0x14b8: add x28, x28, #0x800 *)
  0x91400bfb; (* 0x14bc: add x27, sp, #0x2, lsl #12 *)
  0x914007f9; (* 0x14c0: add x25, sp, #0x1, lsl #12 *)
  0x91330339; (* 0x14c4: add x25, x25, #0xcc0 *)
  0x9105c3e2; (* 0x14c8: add x2, sp, #0x170 *)
  0x91014380; (* 0x14cc: add x0, x28, #0x50 *)
  0x91084381; (* 0x14d0: add x1, x28, #0x210 *)
  0x911e43e4; (* 0x14d4: add x4, sp, #0x790 *)
  0x97fffc1a; (* 0x14d8: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x91084380; (* 0x14dc: add x0, x28, #0x210 *)
  0x910f4381; (* 0x14e0: add x1, x28, #0x3d0 *)
  0x9137c3e4; (* 0x14e4: add x4, sp, #0xdf0 *)
  0x97fffd66; (* 0x14e8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x14ec: add x0, sp, #0xdf0 *)
  0x9137c3e1; (* 0x14f0: add x1, sp, #0xdf0 *)
  0x913d83e4; (* 0x14f4: add x4, sp, #0xf60 *)
  0x97fffd62; (* 0x14f8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x91014380; (* 0x14fc: add x0, x28, #0x50 *)
  0x9111c381; (* 0x1500: add x1, x28, #0x470 *)
  0xd13cc364; (* 0x1504: sub x4, x27, #0xf30 *)
  0x97fffd5e; (* 0x1508: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd13cc360; (* 0x150c: sub x0, x27, #0xf30 *)
  0x91000381; (* 0x1510: add x1, x28, #0x0 *)
  0xd1370364; (* 0x1514: sub x4, x27, #0xdc0 *)
  0x97fffd5a; (* 0x1518: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd13cc360; (* 0x151c: sub x0, x27, #0xf30 *)
  0x91070381; (* 0x1520: add x1, x28, #0x1c0 *)
  0xd1314364; (* 0x1524: sub x4, x27, #0xc50 *)
  0x97fffc06; (* 0x1528: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x152c: add x0, sp, #0xf60 *)
  0x913d83e1; (* 0x1530: add x1, sp, #0xf60 *)
  0xd1300364; (* 0x1534: sub x4, x27, #0xc00 *)
  0x97fffc02; (* 0x1538: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1314369; (* 0x153c: sub x9, x27, #0xc50 *)
  0xad401925; (* 0x1540: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1544: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1548: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x154c: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1550: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1554: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1558: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x155c: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1560: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1564: sub v4.2d, v18.2d, v17.2d *)
  0xd1370360; (* 0x1568: sub x0, x27, #0xdc0 *)
  0xd1370361; (* 0x156c: sub x1, x27, #0xdc0 *)
  0xd12ec364; (* 0x1570: sub x4, x27, #0xbb0 *)
  0x97fffaa3; (* 0x1574: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1300369; (* 0x1578: sub x9, x27, #0xc00 *)
  0xad401925; (* 0x157c: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1580: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1584: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1588: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x158c: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1590: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1594: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1598: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x159c: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x15a0: sub v4.2d, v18.2d, v17.2d *)
  0xd13cc360; (* 0x15a4: sub x0, x27, #0xf30 *)
  0x9137c3e1; (* 0x15a8: add x1, sp, #0xdf0 *)
  0xd12d8364; (* 0x15ac: sub x4, x27, #0xb60 *)
  0x97fffa94; (* 0x15b0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd12ec360; (* 0x15b4: sub x0, x27, #0xbb0 *)
  0xd1314361; (* 0x15b8: sub x1, x27, #0xc50 *)
  0x911b43e3; (* 0x15bc: add x3, sp, #0x6d0 *)
  0xd13cc364; (* 0x15c0: sub x4, x27, #0xf30 *)
  0x97fffeef; (* 0x15c4: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x91014320; (* 0x15c8: add x0, x25, #0x50 *)
  0x91084321; (* 0x15cc: add x1, x25, #0x210 *)
  0xd12c4364; (* 0x15d0: sub x4, x27, #0xb10 *)
  0x97fffd2b; (* 0x15d4: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd12d8360; (* 0x15d8: sub x0, x27, #0xb60 *)
  0xd1300361; (* 0x15dc: sub x1, x27, #0xc00 *)
  0x911b43e3; (* 0x15e0: add x3, sp, #0x6d0 *)
  0xd13b8364; (* 0x15e4: sub x4, x27, #0xee0 *)
  0x97fffee6; (* 0x15e8: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd12ec360; (* 0x15ec: sub x0, x27, #0xbb0 *)
  0xd12d8361; (* 0x15f0: sub x1, x27, #0xb60 *)
  0xd13a4364; (* 0x15f4: sub x4, x27, #0xe90 *)
  0xd1390365; (* 0x15f8: sub x5, x27, #0xe40 *)
  0x97fffe91; (* 0x15fc: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd12c4360; (* 0x1600: sub x0, x27, #0xb10 *)
  0x910e0381; (* 0x1604: add x1, x28, #0x380 *)
  0xd1268364; (* 0x1608: sub x4, x27, #0x9a0 *)
  0x97fffd1d; (* 0x160c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd12c4360; (* 0x1610: sub x0, x27, #0xb10 *)
  0x91108381; (* 0x1614: add x1, x28, #0x420 *)
  0xd1314364; (* 0x1618: sub x4, x27, #0xc50 *)
  0x97fffbc9; (* 0x161c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1268360; (* 0x1620: sub x0, x27, #0x9a0 *)
  0xd1390361; (* 0x1624: sub x1, x27, #0xe40 *)
  0xd1300364; (* 0x1628: sub x4, x27, #0xc00 *)
  0x97fffbc5; (* 0x162c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x1630: add x0, sp, #0xf60 *)
  0xd13cc361; (* 0x1634: sub x1, x27, #0xf30 *)
  0xd12ec364; (* 0x1638: sub x4, x27, #0xbb0 *)
  0x97fffd11; (* 0x163c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd1314369; (* 0x1640: sub x9, x27, #0xc50 *)
  0xad400520; (* 0x1644: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1648: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x164c: ldr q4, [x9, #64] *)
  0xd1370360; (* 0x1650: sub x0, x27, #0xdc0 *)
  0xd13b8361; (* 0x1654: sub x1, x27, #0xee0 *)
  0x913d83e4; (* 0x1658: add x4, sp, #0xf60 *)
  0x97fffa69; (* 0x165c: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1300369; (* 0x1660: sub x9, x27, #0xc00 *)
  0xad400520; (* 0x1664: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1668: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x166c: ldr q4, [x9, #64] *)
  0xd12ec360; (* 0x1670: sub x0, x27, #0xbb0 *)
  0xd12ec361; (* 0x1674: sub x1, x27, #0xbb0 *)
  0x913ec3e4; (* 0x1678: add x4, sp, #0xfb0 *)
  0x97fffa61; (* 0x167c: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x9137c3e0; (* 0x1680: add x0, sp, #0xdf0 *)
  0xd1390361; (* 0x1684: sub x1, x27, #0xe40 *)
  0xd1400764; (* 0x1688: sub x4, x27, #0x1, lsl #12 *)
  0x97fffbad; (* 0x168c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x1690: add x0, sp, #0xf60 *)
  0x913ec3e1; (* 0x1694: add x1, sp, #0xfb0 *)
  0x9137c3e4; (* 0x1698: add x4, sp, #0xdf0 *)
  0x913903e5; (* 0x169c: add x5, sp, #0xe40 *)
  0x97fffe68; (* 0x16a0: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1268360; (* 0x16a4: sub x0, x27, #0x9a0 *)
  0x913903e1; (* 0x16a8: add x1, sp, #0xe40 *)
  0x913a43e4; (* 0x16ac: add x4, sp, #0xe90 *)
  0x97fffba4; (* 0x16b0: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1400760; (* 0x16b4: sub x0, x27, #0x1, lsl #12 *)
  0x910b43e1; (* 0x16b8: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x16bc: add x3, sp, #0x750 *)
  0xd1390364; (* 0x16c0: sub x4, x27, #0xe40 *)
  0x97fffeaf; (* 0x16c4: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd1390365; (* 0x16c8: sub x5, x27, #0xe40 *)
  0x97fffeed; (* 0x16cc: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd1390360; (* 0x16d0: sub x0, x27, #0xe40 *)
  0xd13a4361; (* 0x16d4: sub x1, x27, #0xe90 *)
  0x913b83e4; (* 0x16d8: add x4, sp, #0xee0 *)
  0x97fffce9; (* 0x16dc: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913a43e0; (* 0x16e0: add x0, sp, #0xe90 *)
  0x910b43e1; (* 0x16e4: add x1, sp, #0x2d0 *)
  0x911c43e3; (* 0x16e8: add x3, sp, #0x710 *)
  0xd13ec364; (* 0x16ec: sub x4, x27, #0xfb0 *)
  0x97fffea4; (* 0x16f0: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd13ec365; (* 0x16f4: sub x5, x27, #0xfb0 *)
  0x97fffee2; (* 0x16f8: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd1390360; (* 0x16fc: sub x0, x27, #0xe40 *)
  0xd12ec361; (* 0x1700: sub x1, x27, #0xbb0 *)
  0x913903e4; (* 0x1704: add x4, sp, #0xe40 *)
  0x97fffb8e; (* 0x1708: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913b83e0; (* 0x170c: add x0, sp, #0xee0 *)
  0x913b83e1; (* 0x1710: add x1, sp, #0xee0 *)
  0xd1390364; (* 0x1714: sub x4, x27, #0xe40 *)
  0x97fffcda; (* 0x1718: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913903e9; (* 0x171c: add x9, sp, #0xe40 *)
  0xad401925; (* 0x1720: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1724: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1728: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x172c: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1730: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1734: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1738: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x173c: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1740: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1744: sub v4.2d, v18.2d, v17.2d *)
  0xd13ec360; (* 0x1748: sub x0, x27, #0xfb0 *)
  0x91084321; (* 0x174c: add x1, x25, #0x210 *)
  0x912403e4; (* 0x1750: add x4, sp, #0x900 *)
  0x97fffa2b; (* 0x1754: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1390360; (* 0x1758: sub x0, x27, #0xe40 *)
  0x9137c3e1; (* 0x175c: add x1, sp, #0xdf0 *)
  0x912c43e4; (* 0x1760: add x4, sp, #0xb10 *)
  0x97fffcc7; (* 0x1764: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x912403e0; (* 0x1768: add x0, sp, #0x900 *)
  0x913903e1; (* 0x176c: add x1, sp, #0xe40 *)
  0x911b43e3; (* 0x1770: add x3, sp, #0x6d0 *)
  0x9137c3e4; (* 0x1774: add x4, sp, #0xdf0 *)
  0x97fffe82; (* 0x1778: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x91014320; (* 0x177c: add x0, x25, #0x50 *)
  0xd13ec361; (* 0x1780: sub x1, x27, #0xfb0 *)
  0x913903e4; (* 0x1784: add x4, sp, #0xe40 *)
  0x97fffb6e; (* 0x1788: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x91014320; (* 0x178c: add x0, x25, #0x50 *)
  0x912c43e1; (* 0x1790: add x1, sp, #0xb10 *)
  0x913203e4; (* 0x1794: add x4, sp, #0xc80 *)
  0x97fffcba; (* 0x1798: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913b83e0; (* 0x179c: add x0, sp, #0xee0 *)
  0x9137c3e1; (* 0x17a0: add x1, sp, #0xdf0 *)
  0x912683e4; (* 0x17a4: add x4, sp, #0x9a0 *)
  0x97fffcb6; (* 0x17a8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913903e9; (* 0x17ac: add x9, sp, #0xe40 *)
  0xad400520; (* 0x17b0: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x17b4: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x17b8: ldr q4, [x9, #64] *)
  0xd28001da; (* 0x17bc: mov x26, #0xe // #14 *)
  0xaa1c03e9; (* 0x17c0: mov x9, x28 *)
  0xaa1903fc; (* 0x17c4: mov x28, x25 *)
  0xaa0903f9; (* 0x17c8: mov x25, x9 *)
  0xf90197fa; (* 0x17cc: str x26, [sp, #808] *)
  0x912683e0; (* 0x17d0: add x0, sp, #0x9a0 *)
  0x912683e1; (* 0x17d4: add x1, sp, #0x9a0 *)
  0x912543e4; (* 0x17d8: add x4, sp, #0x950 *)
  0x97fffa09; (* 0x17dc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x912c43e0; (* 0x17e0: add x0, sp, #0xb10 *)
  0x910f4381; (* 0x17e4: add x1, x28, #0x3d0 *)
  0x9137c3e4; (* 0x17e8: add x4, sp, #0xdf0 *)
  0x97fffca5; (* 0x17ec: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x91000300; (* 0x17f0: add x0, x24, #0x0 *)
  0x91028301; (* 0x17f4: add x1, x24, #0xa0 *)
  0x91000324; (* 0x17f8: add x4, x25, #0x0 *)
  0x91014325; (* 0x17fc: add x5, x25, #0x50 *)
  0x97fffe10; (* 0x1800: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x913203e0; (* 0x1804: add x0, sp, #0xc80 *)
  0x9111c381; (* 0x1808: add x1, x28, #0x470 *)
  0x913d83e4; (* 0x180c: add x4, sp, #0xf60 *)
  0x97fffc9c; (* 0x1810: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x91014325; (* 0x1814: add x5, x25, #0x50 *)
  0x97fffe9a; (* 0x1818: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x9137c3e0; (* 0x181c: add x0, sp, #0xdf0 *)
  0x91000381; (* 0x1820: add x1, x28, #0x0 *)
  0xd13cc364; (* 0x1824: sub x4, x27, #0xf30 *)
  0x97fffc96; (* 0x1828: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x91050300; (* 0x182c: add x0, x24, #0x140 *)
  0x91078301; (* 0x1830: add x1, x24, #0x1e0 *)
  0x91070324; (* 0x1834: add x4, x25, #0x1c0 *)
  0x91084325; (* 0x1838: add x5, x25, #0x210 *)
  0x97fffe01; (* 0x183c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x9137c3e0; (* 0x1840: add x0, sp, #0xdf0 *)
  0x91070381; (* 0x1844: add x1, x28, #0x1c0 *)
  0xd1370364; (* 0x1848: sub x4, x27, #0xdc0 *)
  0x97fffb3d; (* 0x184c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x91014300; (* 0x1850: add x0, x24, #0x50 *)
  0x9103c301; (* 0x1854: add x1, x24, #0xf0 *)
  0x910e0324; (* 0x1858: add x4, x25, #0x380 *)
  0x910f4325; (* 0x185c: add x5, x25, #0x3d0 *)
  0x97fffdf8; (* 0x1860: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x913d83e0; (* 0x1864: add x0, sp, #0xf60 *)
  0x913d83e1; (* 0x1868: add x1, sp, #0xf60 *)
  0xd135c364; (* 0x186c: sub x4, x27, #0xd70 *)
  0x97fffb34; (* 0x1870: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x91064300; (* 0x1874: add x0, x24, #0x190 *)
  0x9108c301; (* 0x1878: add x1, x24, #0x230 *)
  0x91108324; (* 0x187c: add x4, x25, #0x420 *)
  0x9111c325; (* 0x1880: add x5, x25, #0x470 *)
  0x97fffdef; (* 0x1884: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x910a0318; (* 0x1888: add x24, x24, #0x280 *)
  0xd1370369; (* 0x188c: sub x9, x27, #0xdc0 *)
  0xad401925; (* 0x1890: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1894: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1898: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x189c: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x18a0: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x18a4: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x18a8: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x18ac: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x18b0: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x18b4: sub v4.2d, v18.2d, v17.2d *)
  0xd13cc360; (* 0x18b8: sub x0, x27, #0xf30 *)
  0xd13cc361; (* 0x18bc: sub x1, x27, #0xf30 *)
  0xd1348364; (* 0x18c0: sub x4, x27, #0xd20 *)
  0x97fff9cf; (* 0x18c4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd135c369; (* 0x18c8: sub x9, x27, #0xd70 *)
  0xad401925; (* 0x18cc: ldp q5, q6, [x9] *)
  0xad414127; (* 0x18d0: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x18d4: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x18d8: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x18dc: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x18e0: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x18e4: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x18e8: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x18ec: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x18f0: sub v4.2d, v18.2d, v17.2d *)
  0x9137c3e0; (* 0x18f4: add x0, sp, #0xdf0 *)
  0x912683e1; (* 0x18f8: add x1, sp, #0x9a0 *)
  0xd1334364; (* 0x18fc: sub x4, x27, #0xcd0 *)
  0x97fff9c0; (* 0x1900: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1348360; (* 0x1904: sub x0, x27, #0xd20 *)
  0xd1370361; (* 0x1908: sub x1, x27, #0xdc0 *)
  0x911b43e3; (* 0x190c: add x3, sp, #0x6d0 *)
  0x9137c3e4; (* 0x1910: add x4, sp, #0xdf0 *)
  0x97fffe1b; (* 0x1914: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd1348360; (* 0x1918: sub x0, x27, #0xd20 *)
  0x912403e1; (* 0x191c: add x1, sp, #0x900 *)
  0x913903e4; (* 0x1920: add x4, sp, #0xe40 *)
  0xd1320365; (* 0x1924: sub x5, x27, #0xc80 *)
  0x97fffdc6; (* 0x1928: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1320365; (* 0x192c: sub x5, x27, #0xc80 *)
  0x97fffe54; (* 0x1930: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x91014320; (* 0x1934: add x0, x25, #0x50 *)
  0x91084321; (* 0x1938: add x1, x25, #0x210 *)
  0xd12c4364; (* 0x193c: sub x4, x27, #0xb10 *)
  0x97fffc50; (* 0x1940: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd1334360; (* 0x1944: sub x0, x27, #0xcd0 *)
  0xd135c361; (* 0x1948: sub x1, x27, #0xd70 *)
  0x911b43e3; (* 0x194c: add x3, sp, #0x6d0 *)
  0x913a43e4; (* 0x1950: add x4, sp, #0xe90 *)
  0x97fffe0b; (* 0x1954: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd1334360; (* 0x1958: sub x0, x27, #0xcd0 *)
  0x912403e1; (* 0x195c: add x1, sp, #0x900 *)
  0x913b83e4; (* 0x1960: add x4, sp, #0xee0 *)
  0xd1370365; (* 0x1964: sub x5, x27, #0xdc0 *)
  0x97fffdb6; (* 0x1968: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd12c4360; (* 0x196c: sub x0, x27, #0xb10 *)
  0x910e0381; (* 0x1970: add x1, x28, #0x380 *)
  0xd1268364; (* 0x1974: sub x4, x27, #0x9a0 *)
  0x97fffc42; (* 0x1978: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd12c4360; (* 0x197c: sub x0, x27, #0xb10 *)
  0x91108381; (* 0x1980: add x1, x28, #0x420 *)
  0xd135c364; (* 0x1984: sub x4, x27, #0xd70 *)
  0x97fffaee; (* 0x1988: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1320360; (* 0x198c: sub x0, x27, #0xc80 *)
  0xd1370361; (* 0x1990: sub x1, x27, #0xdc0 *)
  0xd1348364; (* 0x1994: sub x4, x27, #0xd20 *)
  0x97fffaea; (* 0x1998: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x199c: add x0, sp, #0xf60 *)
  0x9137c3e1; (* 0x19a0: add x1, sp, #0xdf0 *)
  0xd12c4364; (* 0x19a4: sub x4, x27, #0xb10 *)
  0x97fffc36; (* 0x19a8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd135c369; (* 0x19ac: sub x9, x27, #0xd70 *)
  0xad400520; (* 0x19b0: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x19b4: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x19b8: ldr q4, [x9, #64] *)
  0xd13cc360; (* 0x19bc: sub x0, x27, #0xf30 *)
  0x913a43e1; (* 0x19c0: add x1, sp, #0xe90 *)
  0x9137c3e4; (* 0x19c4: add x4, sp, #0xdf0 *)
  0x97fff98e; (* 0x19c8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1348369; (* 0x19cc: sub x9, x27, #0xd20 *)
  0xad400520; (* 0x19d0: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x19d4: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x19d8: ldr q4, [x9, #64] *)
  0xd12c4360; (* 0x19dc: sub x0, x27, #0xb10 *)
  0xd12c4361; (* 0x19e0: sub x1, x27, #0xb10 *)
  0x913a43e4; (* 0x19e4: add x4, sp, #0xe90 *)
  0x97fff986; (* 0x19e8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x9137c3e0; (* 0x19ec: add x0, sp, #0xdf0 *)
  0x912543e1; (* 0x19f0: add x1, sp, #0x950 *)
  0x913cc3e4; (* 0x19f4: add x4, sp, #0xf30 *)
  0x913e03e5; (* 0x19f8: add x5, sp, #0xf80 *)
  0x97fffd91; (* 0x19fc: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x913e03e5; (* 0x1a00: add x5, sp, #0xf80 *)
  0x97fffe1f; (* 0x1a04: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x913e03e0; (* 0x1a08: add x0, sp, #0xf80 *)
  0xd1370361; (* 0x1a0c: sub x1, x27, #0xdc0 *)
  0x9137c3e4; (* 0x1a10: add x4, sp, #0xdf0 *)
  0x97fffacb; (* 0x1a14: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913a43e0; (* 0x1a18: add x0, sp, #0xe90 *)
  0x912543e1; (* 0x1a1c: add x1, sp, #0x950 *)
  0x913e03e4; (* 0x1a20: add x4, sp, #0xf80 *)
  0x913f43e5; (* 0x1a24: add x5, sp, #0xfd0 *)
  0x97fffd86; (* 0x1a28: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1320360; (* 0x1a2c: sub x0, x27, #0xc80 *)
  0x913f43e1; (* 0x1a30: add x1, sp, #0xfd0 *)
  0xd13f8364; (* 0x1a34: sub x4, x27, #0xfe0 *)
  0x97fffc12; (* 0x1a38: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x1a3c: add x0, sp, #0xdf0 *)
  0x910b43e1; (* 0x1a40: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x1a44: add x3, sp, #0x750 *)
  0xd139c364; (* 0x1a48: sub x4, x27, #0xe70 *)
  0x97fffdcd; (* 0x1a4c: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd139c365; (* 0x1a50: sub x5, x27, #0xe70 *)
  0x97fffe0b; (* 0x1a54: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd139c360; (* 0x1a58: sub x0, x27, #0xe70 *)
  0x913903e1; (* 0x1a5c: add x1, sp, #0xe40 *)
  0xd1340364; (* 0x1a60: sub x4, x27, #0xd00 *)
  0x97fffc07; (* 0x1a64: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd139c360; (* 0x1a68: sub x0, x27, #0xe70 *)
  0x913b83e1; (* 0x1a6c: add x1, sp, #0xee0 *)
  0x9137c3e4; (* 0x1a70: add x4, sp, #0xdf0 *)
  0x97fffab3; (* 0x1a74: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd13f8360; (* 0x1a78: sub x0, x27, #0xfe0 *)
  0xd13f8361; (* 0x1a7c: sub x1, x27, #0xfe0 *)
  0x913903e4; (* 0x1a80: add x4, sp, #0xe40 *)
  0x97fffaaf; (* 0x1a84: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x9137c3e9; (* 0x1a88: add x9, sp, #0xdf0 *)
  0xad401925; (* 0x1a8c: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1a90: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1a94: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1a98: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1a9c: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1aa0: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1aa4: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1aa8: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1aac: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1ab0: sub v4.2d, v18.2d, v17.2d *)
  0xd1340360; (* 0x1ab4: sub x0, x27, #0xd00 *)
  0xd1340361; (* 0x1ab8: sub x1, x27, #0xd00 *)
  0x913a43e4; (* 0x1abc: add x4, sp, #0xe90 *)
  0x97fff950; (* 0x1ac0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913903e9; (* 0x1ac4: add x9, sp, #0xe40 *)
  0xad401925; (* 0x1ac8: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1acc: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1ad0: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1ad4: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1ad8: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1adc: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1ae0: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1ae4: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1ae8: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1aec: sub v4.2d, v18.2d, v17.2d *)
  0xd139c360; (* 0x1af0: sub x0, x27, #0xe70 *)
  0xd12c4361; (* 0x1af4: sub x1, x27, #0xb10 *)
  0x913b83e4; (* 0x1af8: add x4, sp, #0xee0 *)
  0x97fff941; (* 0x1afc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913a43e0; (* 0x1b00: add x0, sp, #0xe90 *)
  0x9137c3e1; (* 0x1b04: add x1, sp, #0xdf0 *)
  0x911b43e3; (* 0x1b08: add x3, sp, #0x6d0 *)
  0x913f43e4; (* 0x1b0c: add x4, sp, #0xfd0 *)
  0x97fffd9c; (* 0x1b10: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x912683e0; (* 0x1b14: add x0, sp, #0x9a0 *)
  0xd12c4361; (* 0x1b18: sub x1, x27, #0xb10 *)
  0xd139c364; (* 0x1b1c: sub x4, x27, #0xe70 *)
  0x97fffbd8; (* 0x1b20: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913b83e0; (* 0x1b24: add x0, sp, #0xee0 *)
  0x913903e1; (* 0x1b28: add x1, sp, #0xe40 *)
  0x911b43e3; (* 0x1b2c: add x3, sp, #0x6d0 *)
  0x9137c3e4; (* 0x1b30: add x4, sp, #0xdf0 *)
  0x97fffd93; (* 0x1b34: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x913a43e0; (* 0x1b38: add x0, sp, #0xe90 *)
  0x913b83e1; (* 0x1b3c: add x1, sp, #0xee0 *)
  0x913903e4; (* 0x1b40: add x4, sp, #0xe40 *)
  0xd12e4365; (* 0x1b44: sub x5, x27, #0xb90 *)
  0x97fffd3e; (* 0x1b48: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd12e4365; (* 0x1b4c: sub x5, x27, #0xb90 *)
  0x97fffdcc; (* 0x1b50: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd139c360; (* 0x1b54: sub x0, x27, #0xe70 *)
  0x913cc3e1; (* 0x1b58: add x1, sp, #0xf30 *)
  0x913a43e4; (* 0x1b5c: add x4, sp, #0xe90 *)
  0x97fffa78; (* 0x1b60: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd139c360; (* 0x1b64: sub x0, x27, #0xe70 *)
  0x913e03e1; (* 0x1b68: add x1, sp, #0xf80 *)
  0x913b83e4; (* 0x1b6c: add x4, sp, #0xee0 *)
  0x97fffa74; (* 0x1b70: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd12e4360; (* 0x1b74: sub x0, x27, #0xb90 *)
  0xd1268361; (* 0x1b78: sub x1, x27, #0x9a0 *)
  0x913cc3e4; (* 0x1b7c: add x4, sp, #0xf30 *)
  0x97fffa70; (* 0x1b80: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd13f8360; (* 0x1b84: sub x0, x27, #0xfe0 *)
  0x913f43e1; (* 0x1b88: add x1, sp, #0xfd0 *)
  0xd139c364; (* 0x1b8c: sub x4, x27, #0xe70 *)
  0x97fffbbc; (* 0x1b90: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913b83e9; (* 0x1b94: add x9, sp, #0xee0 *)
  0xad400520; (* 0x1b98: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1b9c: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x1ba0: ldr q4, [x9, #64] *)
  0xd1340360; (* 0x1ba4: sub x0, x27, #0xd00 *)
  0x9137c3e1; (* 0x1ba8: add x1, sp, #0xdf0 *)
  0x913e03e4; (* 0x1bac: add x4, sp, #0xf80 *)
  0x97fff914; (* 0x1bb0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913cc3e9; (* 0x1bb4: add x9, sp, #0xf30 *)
  0xad400520; (* 0x1bb8: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1bbc: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x1bc0: ldr q4, [x9, #64] *)
  0xd139c360; (* 0x1bc4: sub x0, x27, #0xe70 *)
  0xd139c361; (* 0x1bc8: sub x1, x27, #0xe70 *)
  0x9137c3e4; (* 0x1bcc: add x4, sp, #0xdf0 *)
  0x97fff90c; (* 0x1bd0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd12e4360; (* 0x1bd4: sub x0, x27, #0xb90 *)
  0x913a43e1; (* 0x1bd8: add x1, sp, #0xe90 *)
  0x913b83e4; (* 0x1bdc: add x4, sp, #0xee0 *)
  0x97fffa58; (* 0x1be0: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913e03e0; (* 0x1be4: add x0, sp, #0xf80 *)
  0x9137c3e1; (* 0x1be8: add x1, sp, #0xdf0 *)
  0x913a43e4; (* 0x1bec: add x4, sp, #0xe90 *)
  0x913cc3e5; (* 0x1bf0: add x5, sp, #0xf30 *)
  0x97fffd13; (* 0x1bf4: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1268360; (* 0x1bf8: sub x0, x27, #0x9a0 *)
  0x913cc3e1; (* 0x1bfc: add x1, sp, #0xf30 *)
  0x9137c3e4; (* 0x1c00: add x4, sp, #0xdf0 *)
  0x97fffa4f; (* 0x1c04: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913b83e0; (* 0x1c08: add x0, sp, #0xee0 *)
  0x910b43e1; (* 0x1c0c: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x1c10: add x3, sp, #0x750 *)
  0x913cc3e4; (* 0x1c14: add x4, sp, #0xf30 *)
  0x97fffd5a; (* 0x1c18: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x913cc3e5; (* 0x1c1c: add x5, sp, #0xf30 *)
  0x97fffd98; (* 0x1c20: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x913cc3e0; (* 0x1c24: add x0, sp, #0xf30 *)
  0x913903e1; (* 0x1c28: add x1, sp, #0xe40 *)
  0xd1340364; (* 0x1c2c: sub x4, x27, #0xd00 *)
  0x97fffb94; (* 0x1c30: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x1c34: add x0, sp, #0xdf0 *)
  0x910b43e1; (* 0x1c38: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x1c3c: add x3, sp, #0x750 *)
  0xd12e4364; (* 0x1c40: sub x4, x27, #0xb90 *)
  0x97fffd4f; (* 0x1c44: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd12e4365; (* 0x1c48: sub x5, x27, #0xb90 *)
  0x97fffd8d; (* 0x1c4c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x913cc3e0; (* 0x1c50: add x0, sp, #0xf30 *)
  0xd139c361; (* 0x1c54: sub x1, x27, #0xe70 *)
  0x9137c3e4; (* 0x1c58: add x4, sp, #0xdf0 *)
  0x97fffa39; (* 0x1c5c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1340360; (* 0x1c60: sub x0, x27, #0xd00 *)
  0xd1340361; (* 0x1c64: sub x1, x27, #0xd00 *)
  0x913b83e4; (* 0x1c68: add x4, sp, #0xee0 *)
  0x97fffb85; (* 0x1c6c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e9; (* 0x1c70: add x9, sp, #0xdf0 *)
  0xad401925; (* 0x1c74: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1c78: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1c7c: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1c80: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1c84: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1c88: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1c8c: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1c90: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1c94: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1c98: sub v4.2d, v18.2d, v17.2d *)
  0xd12e4360; (* 0x1c9c: sub x0, x27, #0xb90 *)
  0x91084321; (* 0x1ca0: add x1, x25, #0x210 *)
  0x912403e4; (* 0x1ca4: add x4, sp, #0x900 *)
  0x97fff8d6; (* 0x1ca8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913b83e0; (* 0x1cac: add x0, sp, #0xee0 *)
  0x913a43e1; (* 0x1cb0: add x1, sp, #0xe90 *)
  0x912c43e4; (* 0x1cb4: add x4, sp, #0xb10 *)
  0x97fffb72; (* 0x1cb8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x912403e0; (* 0x1cbc: add x0, sp, #0x900 *)
  0x9137c3e1; (* 0x1cc0: add x1, sp, #0xdf0 *)
  0x911b43e3; (* 0x1cc4: add x3, sp, #0x6d0 *)
  0x913903e4; (* 0x1cc8: add x4, sp, #0xe40 *)
  0x97fffd2d; (* 0x1ccc: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x91014320; (* 0x1cd0: add x0, x25, #0x50 *)
  0xd12e4361; (* 0x1cd4: sub x1, x27, #0xb90 *)
  0x9137c3e4; (* 0x1cd8: add x4, sp, #0xdf0 *)
  0x97fffa19; (* 0x1cdc: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x91014320; (* 0x1ce0: add x0, x25, #0x50 *)
  0x912c43e1; (* 0x1ce4: add x1, sp, #0xb10 *)
  0x913203e4; (* 0x1ce8: add x4, sp, #0xc80 *)
  0x97fffb65; (* 0x1cec: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd1340360; (* 0x1cf0: sub x0, x27, #0xd00 *)
  0x913903e1; (* 0x1cf4: add x1, sp, #0xe40 *)
  0x912683e4; (* 0x1cf8: add x4, sp, #0x9a0 *)
  0x97fffb61; (* 0x1cfc: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e9; (* 0x1d00: add x9, sp, #0xdf0 *)
  0xad400520; (* 0x1d04: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1d08: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x1d0c: ldr q4, [x9, #64] *)
  0xf94197fa; (* 0x1d10: ldr x26, [sp, #808] *)
  0xf100075a; (* 0x1d14: subs x26, x26, #0x1 *)
  0x54ffd541; (* 0x1d18: b.ne 1fc0 <Lp521_jscalarmulbase_alt_cb_n2_1> // b.any *)
  0xaa1c03e9; (* 0x1d1c: mov x9, x28 *)
  0xaa1903fc; (* 0x1d20: mov x28, x25 *)
  0xaa0903f9; (* 0x1d24: mov x25, x9 *)
  0x912683e0; (* 0x1d28: add x0, sp, #0x9a0 *)
  0x912683e1; (* 0x1d2c: add x1, sp, #0x9a0 *)
  0x912543e4; (* 0x1d30: add x4, sp, #0x950 *)
  0x97fff8b3; (* 0x1d34: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x912c43e0; (* 0x1d38: add x0, sp, #0xb10 *)
  0x910f4381; (* 0x1d3c: add x1, x28, #0x3d0 *)
  0x9137c3e4; (* 0x1d40: add x4, sp, #0xdf0 *)
  0x97fffb4f; (* 0x1d44: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913203e0; (* 0x1d48: add x0, sp, #0xc80 *)
  0x9111c381; (* 0x1d4c: add x1, x28, #0x470 *)
  0x913d83e4; (* 0x1d50: add x4, sp, #0xf60 *)
  0x97fffb4b; (* 0x1d54: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x1d58: add x0, sp, #0xdf0 *)
  0x91000381; (* 0x1d5c: add x1, x28, #0x0 *)
  0xd13cc364; (* 0x1d60: sub x4, x27, #0xf30 *)
  0x97fffb47; (* 0x1d64: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x1d68: add x0, sp, #0xdf0 *)
  0x91070381; (* 0x1d6c: add x1, x28, #0x1c0 *)
  0xd1370364; (* 0x1d70: sub x4, x27, #0xdc0 *)
  0x97fff9f3; (* 0x1d74: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x1d78: add x0, sp, #0xf60 *)
  0x913d83e1; (* 0x1d7c: add x1, sp, #0xf60 *)
  0xd135c364; (* 0x1d80: sub x4, x27, #0xd70 *)
  0x97fff9ef; (* 0x1d84: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1370369; (* 0x1d88: sub x9, x27, #0xdc0 *)
  0xad401925; (* 0x1d8c: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1d90: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1d94: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1d98: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1d9c: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1da0: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1da4: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1da8: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1dac: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1db0: sub v4.2d, v18.2d, v17.2d *)
  0xd13cc360; (* 0x1db4: sub x0, x27, #0xf30 *)
  0xd13cc361; (* 0x1db8: sub x1, x27, #0xf30 *)
  0xd1348364; (* 0x1dbc: sub x4, x27, #0xd20 *)
  0x97fff890; (* 0x1dc0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd135c369; (* 0x1dc4: sub x9, x27, #0xd70 *)
  0xad401925; (* 0x1dc8: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1dcc: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1dd0: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1dd4: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1dd8: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1ddc: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1de0: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1de4: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1de8: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1dec: sub v4.2d, v18.2d, v17.2d *)
  0x9137c3e0; (* 0x1df0: add x0, sp, #0xdf0 *)
  0x912683e1; (* 0x1df4: add x1, sp, #0x9a0 *)
  0xd1334364; (* 0x1df8: sub x4, x27, #0xcd0 *)
  0x97fff881; (* 0x1dfc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1348360; (* 0x1e00: sub x0, x27, #0xd20 *)
  0xd1370361; (* 0x1e04: sub x1, x27, #0xdc0 *)
  0x911b43e3; (* 0x1e08: add x3, sp, #0x6d0 *)
  0x9137c3e4; (* 0x1e0c: add x4, sp, #0xdf0 *)
  0x97fffcdc; (* 0x1e10: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd1348360; (* 0x1e14: sub x0, x27, #0xd20 *)
  0x912403e1; (* 0x1e18: add x1, sp, #0x900 *)
  0x913903e4; (* 0x1e1c: add x4, sp, #0xe40 *)
  0xd1320365; (* 0x1e20: sub x5, x27, #0xc80 *)
  0x97fffc87; (* 0x1e24: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1320365; (* 0x1e28: sub x5, x27, #0xc80 *)
  0x97fffd15; (* 0x1e2c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x911e43e0; (* 0x1e30: add x0, sp, #0x790 *)
  0x911e43e1; (* 0x1e34: add x1, sp, #0x790 *)
  0xd12c4364; (* 0x1e38: sub x4, x27, #0xb10 *)
  0x97fffb11; (* 0x1e3c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd1334360; (* 0x1e40: sub x0, x27, #0xcd0 *)
  0xd135c361; (* 0x1e44: sub x1, x27, #0xd70 *)
  0x911b43e3; (* 0x1e48: add x3, sp, #0x6d0 *)
  0x913a43e4; (* 0x1e4c: add x4, sp, #0xe90 *)
  0x97fffccc; (* 0x1e50: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd1334360; (* 0x1e54: sub x0, x27, #0xcd0 *)
  0x912403e1; (* 0x1e58: add x1, sp, #0x900 *)
  0x913b83e4; (* 0x1e5c: add x4, sp, #0xee0 *)
  0xd1370365; (* 0x1e60: sub x5, x27, #0xdc0 *)
  0x97fffc77; (* 0x1e64: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd12c4360; (* 0x1e68: sub x0, x27, #0xb10 *)
  0x910e0381; (* 0x1e6c: add x1, x28, #0x380 *)
  0x911e43e4; (* 0x1e70: add x4, sp, #0x790 *)
  0x97fff9b3; (* 0x1e74: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd12c4360; (* 0x1e78: sub x0, x27, #0xb10 *)
  0x91108381; (* 0x1e7c: add x1, x28, #0x420 *)
  0xd135c364; (* 0x1e80: sub x4, x27, #0xd70 *)
  0x97fff9af; (* 0x1e84: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd1320360; (* 0x1e88: sub x0, x27, #0xc80 *)
  0xd1370361; (* 0x1e8c: sub x1, x27, #0xdc0 *)
  0xd1348364; (* 0x1e90: sub x4, x27, #0xd20 *)
  0x97fff9ab; (* 0x1e94: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913d83e0; (* 0x1e98: add x0, sp, #0xf60 *)
  0x9137c3e1; (* 0x1e9c: add x1, sp, #0xdf0 *)
  0xd12c4364; (* 0x1ea0: sub x4, x27, #0xb10 *)
  0x97fffaf7; (* 0x1ea4: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd135c369; (* 0x1ea8: sub x9, x27, #0xd70 *)
  0xad400520; (* 0x1eac: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1eb0: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x1eb4: ldr q4, [x9, #64] *)
  0xd13cc360; (* 0x1eb8: sub x0, x27, #0xf30 *)
  0x913a43e1; (* 0x1ebc: add x1, sp, #0xe90 *)
  0x9137c3e4; (* 0x1ec0: add x4, sp, #0xdf0 *)
  0x97fff84f; (* 0x1ec4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd1348369; (* 0x1ec8: sub x9, x27, #0xd20 *)
  0xad400520; (* 0x1ecc: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x1ed0: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x1ed4: ldr q4, [x9, #64] *)
  0xd12c4360; (* 0x1ed8: sub x0, x27, #0xb10 *)
  0xd12c4361; (* 0x1edc: sub x1, x27, #0xb10 *)
  0x913a43e4; (* 0x1ee0: add x4, sp, #0xe90 *)
  0x97fff847; (* 0x1ee4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x9137c3e0; (* 0x1ee8: add x0, sp, #0xdf0 *)
  0x912543e1; (* 0x1eec: add x1, sp, #0x950 *)
  0x913cc3e4; (* 0x1ef0: add x4, sp, #0xf30 *)
  0x913e03e5; (* 0x1ef4: add x5, sp, #0xf80 *)
  0x97fffc52; (* 0x1ef8: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0x913e03e5; (* 0x1efc: add x5, sp, #0xf80 *)
  0x97fffce0; (* 0x1f00: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x913e03e0; (* 0x1f04: add x0, sp, #0xf80 *)
  0xd1370361; (* 0x1f08: sub x1, x27, #0xdc0 *)
  0x9137c3e4; (* 0x1f0c: add x4, sp, #0xdf0 *)
  0x97fff98c; (* 0x1f10: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913a43e0; (* 0x1f14: add x0, sp, #0xe90 *)
  0x912543e1; (* 0x1f18: add x1, sp, #0x950 *)
  0x913e03e4; (* 0x1f1c: add x4, sp, #0xf80 *)
  0x913f43e5; (* 0x1f20: add x5, sp, #0xfd0 *)
  0x97fffc47; (* 0x1f24: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd1320360; (* 0x1f28: sub x0, x27, #0xc80 *)
  0x913f43e1; (* 0x1f2c: add x1, sp, #0xfd0 *)
  0xd13f8364; (* 0x1f30: sub x4, x27, #0xfe0 *)
  0x97fffad3; (* 0x1f34: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x9137c3e0; (* 0x1f38: add x0, sp, #0xdf0 *)
  0x910b43e1; (* 0x1f3c: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x1f40: add x3, sp, #0x750 *)
  0xd139c364; (* 0x1f44: sub x4, x27, #0xe70 *)
  0x97fffc8e; (* 0x1f48: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd139c365; (* 0x1f4c: sub x5, x27, #0xe70 *)
  0x97fffccc; (* 0x1f50: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd139c360; (* 0x1f54: sub x0, x27, #0xe70 *)
  0x913903e1; (* 0x1f58: add x1, sp, #0xe40 *)
  0xd1340364; (* 0x1f5c: sub x4, x27, #0xd00 *)
  0x97fffac8; (* 0x1f60: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0xd139c360; (* 0x1f64: sub x0, x27, #0xe70 *)
  0x913b83e1; (* 0x1f68: add x1, sp, #0xee0 *)
  0x9137c3e4; (* 0x1f6c: add x4, sp, #0xdf0 *)
  0x97fff974; (* 0x1f70: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd13f8360; (* 0x1f74: sub x0, x27, #0xfe0 *)
  0xd13f8361; (* 0x1f78: sub x1, x27, #0xfe0 *)
  0x913903e4; (* 0x1f7c: add x4, sp, #0xe40 *)
  0x97fff970; (* 0x1f80: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x9137c3e9; (* 0x1f84: add x9, sp, #0xdf0 *)
  0xad401925; (* 0x1f88: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1f8c: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1f90: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1f94: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1f98: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1f9c: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1fa0: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1fa4: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1fa8: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1fac: sub v4.2d, v18.2d, v17.2d *)
  0xd1340360; (* 0x1fb0: sub x0, x27, #0xd00 *)
  0xd1340361; (* 0x1fb4: sub x1, x27, #0xd00 *)
  0x913a43e4; (* 0x1fb8: add x4, sp, #0xe90 *)
  0x97fff811; (* 0x1fbc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913903e9; (* 0x1fc0: add x9, sp, #0xe40 *)
  0xad401925; (* 0x1fc4: ldp q5, q6, [x9] *)
  0xad414127; (* 0x1fc8: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x1fcc: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x1fd0: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x1fd4: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x1fd8: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x1fdc: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x1fe0: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x1fe4: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x1fe8: sub v4.2d, v18.2d, v17.2d *)
  0xd139c360; (* 0x1fec: sub x0, x27, #0xe70 *)
  0xd12c4361; (* 0x1ff0: sub x1, x27, #0xb10 *)
  0x913b83e4; (* 0x1ff4: add x4, sp, #0xee0 *)
  0x97fff802; (* 0x1ff8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913a43e0; (* 0x1ffc: add x0, sp, #0xe90 *)
  0x9137c3e1; (* 0x2000: add x1, sp, #0xdf0 *)
  0x911b43e3; (* 0x2004: add x3, sp, #0x6d0 *)
  0x913f43e4; (* 0x2008: add x4, sp, #0xfd0 *)
  0x97fffc5d; (* 0x200c: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x912683e0; (* 0x2010: add x0, sp, #0x9a0 *)
  0xd12c4361; (* 0x2014: sub x1, x27, #0xb10 *)
  0xd139c364; (* 0x2018: sub x4, x27, #0xe70 *)
  0x97fffa99; (* 0x201c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913b83e0; (* 0x2020: add x0, sp, #0xee0 *)
  0x913903e1; (* 0x2024: add x1, sp, #0xe40 *)
  0x911b43e3; (* 0x2028: add x3, sp, #0x6d0 *)
  0x9137c3e4; (* 0x202c: add x4, sp, #0xdf0 *)
  0x97fffc54; (* 0x2030: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x913a43e0; (* 0x2034: add x0, sp, #0xe90 *)
  0x913b83e1; (* 0x2038: add x1, sp, #0xee0 *)
  0x913903e4; (* 0x203c: add x4, sp, #0xe40 *)
  0xd12e4365; (* 0x2040: sub x5, x27, #0xb90 *)
  0x97fffbff; (* 0x2044: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd12e4365; (* 0x2048: sub x5, x27, #0xb90 *)
  0x97fffc8d; (* 0x204c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd139c360; (* 0x2050: sub x0, x27, #0xe70 *)
  0x913cc3e1; (* 0x2054: add x1, sp, #0xf30 *)
  0x913a43e4; (* 0x2058: add x4, sp, #0xe90 *)
  0x97fff939; (* 0x205c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd139c360; (* 0x2060: sub x0, x27, #0xe70 *)
  0x913e03e1; (* 0x2064: add x1, sp, #0xf80 *)
  0x913b83e4; (* 0x2068: add x4, sp, #0xee0 *)
  0x97fff935; (* 0x206c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd12e4360; (* 0x2070: sub x0, x27, #0xb90 *)
  0xd12e4361; (* 0x2074: sub x1, x27, #0xb90 *)
  0x913cc3e4; (* 0x2078: add x4, sp, #0xf30 *)
  0x97fff931; (* 0x207c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0xd13f8360; (* 0x2080: sub x0, x27, #0xfe0 *)
  0x913f43e1; (* 0x2084: add x1, sp, #0xfd0 *)
  0x913e03e4; (* 0x2088: add x4, sp, #0xf80 *)
  0x97fff92d; (* 0x208c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913b83e9; (* 0x2090: add x9, sp, #0xee0 *)
  0xad400520; (* 0x2094: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x2098: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x209c: ldr q4, [x9, #64] *)
  0xd1340360; (* 0x20a0: sub x0, x27, #0xd00 *)
  0x9137c3e1; (* 0x20a4: add x1, sp, #0xdf0 *)
  0x913f43e4; (* 0x20a8: add x4, sp, #0xfd0 *)
  0x97fff7d5; (* 0x20ac: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x913e03e0; (* 0x20b0: add x0, sp, #0xf80 *)
  0x910b43e1; (* 0x20b4: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x20b8: add x3, sp, #0x750 *)
  0xd13f8364; (* 0x20bc: sub x4, x27, #0xfe0 *)
  0x97fffc30; (* 0x20c0: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd13f8365; (* 0x20c4: sub x5, x27, #0xfe0 *)
  0x97fffc6e; (* 0x20c8: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0x913cc3e9; (* 0x20cc: add x9, sp, #0xf30 *)
  0xad400520; (* 0x20d0: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x20d4: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x20d8: ldr q4, [x9, #64] *)
  0xd13f8360; (* 0x20dc: sub x0, x27, #0xfe0 *)
  0x913903e1; (* 0x20e0: add x1, sp, #0xe40 *)
  0x9137c3e4; (* 0x20e4: add x4, sp, #0xdf0 *)
  0x97fff7c6; (* 0x20e8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd13f8360; (* 0x20ec: sub x0, x27, #0xfe0 *)
  0xd12e4361; (* 0x20f0: sub x1, x27, #0xb90 *)
  0x913903e4; (* 0x20f4: add x4, sp, #0xe40 *)
  0x97fff912; (* 0x20f8: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913f43e0; (* 0x20fc: add x0, sp, #0xfd0 *)
  0x9137c3e1; (* 0x2100: add x1, sp, #0xdf0 *)
  0x913b83e4; (* 0x2104: add x4, sp, #0xee0 *)
  0xd13f8365; (* 0x2108: sub x5, x27, #0xfe0 *)
  0x97fffbcd; (* 0x210c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  0xd13f8365; (* 0x2110: sub x5, x27, #0xfe0 *)
  0x97fffc5b; (* 0x2114: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  0xd13f8360; (* 0x2118: sub x0, x27, #0xfe0 *)
  0xd13f8361; (* 0x211c: sub x1, x27, #0xfe0 *)
  0xd139c364; (* 0x2120: sub x4, x27, #0xe70 *)
  0x97fffa57; (* 0x2124: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  0x913903e9; (* 0x2128: add x9, sp, #0xe40 *)
  0xad401925; (* 0x212c: ldp q5, q6, [x9] *)
  0xad414127; (* 0x2130: ldp q7, q16, [x9, #32] *)
  0x3dc01131; (* 0x2134: ldr q17, [x9, #64] *)
  0x4f4457f2; (* 0x2138: shl v18.2d, v31.2d, #4 *)
  0x4f4457d3; (* 0x213c: shl v19.2d, v30.2d, #4 *)
  0x6ee58640; (* 0x2140: sub v0.2d, v18.2d, v5.2d *)
  0x6ee68641; (* 0x2144: sub v1.2d, v18.2d, v6.2d *)
  0x6ee78642; (* 0x2148: sub v2.2d, v18.2d, v7.2d *)
  0x6ef08663; (* 0x214c: sub v3.2d, v19.2d, v16.2d *)
  0x6ef18644; (* 0x2150: sub v4.2d, v18.2d, v17.2d *)
  0xd139c360; (* 0x2154: sub x0, x27, #0xe70 *)
  0x913b83e1; (* 0x2158: add x1, sp, #0xee0 *)
  0x912403e4; (* 0x215c: add x4, sp, #0x900 *)
  0x97fff7a8; (* 0x2160: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0xd12e4360; (* 0x2164: sub x0, x27, #0xb90 *)
  0x913a43e1; (* 0x2168: add x1, sp, #0xe90 *)
  0x9137c3e4; (* 0x216c: add x4, sp, #0xdf0 *)
  0x97fff8f4; (* 0x2170: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x912403e0; (* 0x2174: add x0, sp, #0x900 *)
  0x913903e1; (* 0x2178: add x1, sp, #0xe40 *)
  0x911b43e3; (* 0x217c: add x3, sp, #0x6d0 *)
  0x913a43e4; (* 0x2180: add x4, sp, #0xe90 *)
  0x97fffbff; (* 0x2184: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0xd13f8360; (* 0x2188: sub x0, x27, #0xfe0 *)
  0x913a43e1; (* 0x218c: add x1, sp, #0xe90 *)
  0x913903e4; (* 0x2190: add x4, sp, #0xe40 *)
  0x97fff8eb; (* 0x2194: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  0x913903e0; (* 0x2198: add x0, sp, #0xe40 *)
  0x910b43e1; (* 0x219c: add x1, sp, #0x2d0 *)
  0x911d43e3; (* 0x21a0: add x3, sp, #0x750 *)
  0x913a43e4; (* 0x21a4: add x4, sp, #0xe90 *)
  0x97fffbf6; (* 0x21a8: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  0x9137c3e9; (* 0x21ac: add x9, sp, #0xdf0 *)
  0xad400520; (* 0x21b0: ldp q0, q1, [x9] *)
  0xad410d22; (* 0x21b4: ldp q2, q3, [x9, #32] *)
  0x3dc01124; (* 0x21b8: ldr q4, [x9, #64] *)
  0x911e43e0; (* 0x21bc: add x0, sp, #0x790 *)
  0x911e43e1; (* 0x21c0: add x1, sp, #0x790 *)
  0x912543e4; (* 0x21c4: add x4, sp, #0x950 *)
  0x97fff78e; (* 0x21c8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  0x910c83e9; (* 0x21cc: add x9, sp, #0x320 *)
  0xf9400120; (* 0x21d0: ldr x0, [x9] *)
  0x912403ea; (* 0x21d4: add x10, sp, #0x900 *)
  0xad401945; (* 0x21d8: ldp q5, q6, [x10] *)
  0xad414147; (* 0x21dc: ldp q7, q16, [x10, #32] *)
  0x3dc01151; (* 0x21e0: ldr q17, [x10, #64] *)
  0xad001805; (* 0x21e4: stp q5, q6, [x0] *)
  0xad014007; (* 0x21e8: stp q7, q16, [x0, #32] *)
  0x3d801011; (* 0x21ec: str q17, [x0, #64] *)
  0x912543ea; (* 0x21f0: add x10, sp, #0x950 *)
  0xad401945; (* 0x21f4: ldp q5, q6, [x10] *)
  0xad414147; (* 0x21f8: ldp q7, q16, [x10, #32] *)
  0x3dc01151; (* 0x21fc: ldr q17, [x10, #64] *)
  0xad029805; (* 0x2200: stp q5, q6, [x0, #80] *)
  0xad03c007; (* 0x2204: stp q7, q16, [x0, #112] *)
  0x3d802411; (* 0x2208: str q17, [x0, #144] *)
  0x913a43ea; (* 0x220c: add x10, sp, #0xe90 *)
  0xad401945; (* 0x2210: ldp q5, q6, [x10] *)
  0xad414147; (* 0x2214: ldp q7, q16, [x10, #32] *)
  0x3dc01151; (* 0x2218: ldr q17, [x10, #64] *)
  0xad051805; (* 0x221c: stp q5, q6, [x0, #160] *)
  0xad064007; (* 0x2220: stp q7, q16, [x0, #192] *)
  0x3d803811; (* 0x2224: str q17, [x0, #224] *)
  0x910003bf; (* 0x2228: mov sp, x29 *)
  0x6d493fee; (* 0x222c: ldp d14, d15, [sp, #144] *)
  0x6d4837ec; (* 0x2230: ldp d12, d13, [sp, #128] *)
  0x6d472fea; (* 0x2234: ldp d10, d11, [sp, #112] *)
  0x6d4627e8; (* 0x2238: ldp d8, d9, [sp, #96] *)
  0xa9457bfd; (* 0x223c: ldp x29, x30, [sp, #80] *)
  0xa94473fb; (* 0x2240: ldp x27, x28, [sp, #64] *)
  0xa9436bf9; (* 0x2244: ldp x25, x26, [sp, #48] *)
  0xa94263f7; (* 0x2248: ldp x23, x24, [sp, #32] *)
  0xa9415bf5; (* 0x224c: ldp x21, x22, [sp, #16] *)
  0xa8ca53f3; (* 0x2250: ldp x19, x20, [sp], #160 *)
  0xd65f03c0; (* 0x2254: ret *)
  0xd503201f; (* 0x2258: nop *)
  0xd503201f; (* 0x225c: nop *)
  0xd503201f; (* 0x2260: nop *)
  0xd503201f; (* 0x2264: nop *)
  0xd503201f; (* 0x2268: nop *)
  0xd503201f; (* 0x226c: nop *)
  0xd503201f; (* 0x2270: nop *)
  0xd503201f; (* 0x2274: nop *)
  0xd503201f; (* 0x2278: nop *)
  0xd503201f  (* 0x227c: nop *)
]));;
let P521_CBM_EXEC = ARM_MK_EXEC_RULE p521_cbm_mc;;

(* The first 480 bytes of the table (the leaf constants and the five lin1
   records), as a number (little-endian), from the .rodata of
   arm/p521/p521_jscalarmulbase_alt.o. *)

let p521_cbm_hdr = new_definition
 `p521_cbm_hdr = 24818486179837250374626158052012314949480380765078874335313593049013804891830269571718822518826956541614686326718837141428854573626313978261853245041806429694673124313270865167203520292437012819006338122903602888360521172068760546529499926217886667947417609178912200978247136237903166606041049071753602841182566885265737838038696197070773194159497247138599557397747922809856083506854699533385708531174214132643793959792853342316597523631627264202703966014681627242857453662255258373894617662218666341926308853740939103301388056115598714522804414472209647419215008192121279436394927790642100232713862200706642095633881102837262984646280779228090982423666497491127337859233542407226737984296743274239578604457245918732652910579810518293689129909748805905111497889225060557989743639628936089571017280024849717290626144562055379629016224310866527605502129952834462911841415049597285878867761575793360680769060991418993467831992549384992983678877308916548040683007933861984725859070919394742172107219620423163413351554225274880`;;

(* ========================================================================= *)
(* cb_main proof: definitions and lemmas (field value of a slot, the extra   *)
(* terms in Q0-Q4, memory views).                                            *)
(* ========================================================================= *)

(* The field value of an R-form, and the identity used to name the           *)
(* intermediate bindings that a fused call does not store (the let-chain     *)
(* matcher needs a node fact whose left side is not an operation).           *)

let p521_cb_fe = new_definition
 `p521_cb_fe (x:num) = &(p521_hyb_val x) rem &p_521`;;

let p521_cb_id = new_definition
 `p521_cb_id (x:int) = x`;;

(* ------------------------------------------------------------------------- *)
(* Words, limbs and the extra terms.                                         *)
(* ------------------------------------------------------------------------- *)

let P521_CBM_VAL_JOIN = prove
 (`!h:int64 l:int64. val(word_join h l:int128) = 2 EXP 64 * val h + val l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `l:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let P521_CBM_QNUM_JOIN = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9:int64.
     p521_cb_qnum (word_join w1 w0) (word_join w3 w2) (word_join w5 w4)
                  (word_join w7 w6) (word_join w9 w8) =
     bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]`,
  REWRITE_TAC[p521_cb_qnum; P521_CBM_VAL_JOIN; bignum_of_wordlist] THEN
  ARITH_TAC);;

let P521_CBM_LIMB_WORDLIST = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9:int64.
     let l = bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9] in
     p521_hyb_limb l 0 = val w0 DIV 8 /\ p521_hyb_limb l 1 = val w2 DIV 8 /\
     p521_hyb_limb l 2 = val w4 DIV 8 /\ p521_hyb_limb l 3 = val w6 DIV 8 /\
     p521_hyb_limb l 4 = val w8 DIV 8 /\ p521_hyb_limb l 5 = val w1 DIV 8 /\
     p521_hyb_limb l 6 = val w3 DIV 8 /\ p521_hyb_limb l 7 = val w5 DIV 8 /\
     p521_hyb_limb l 8 = val w7 DIV 8`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[p521_hyb_limb; p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let P521_CBM_LIMB59 = prove
 (`!e. p521_hyb_carried e ==> !k. k <= 8 ==> p521_hyb_limb e k < 2 EXP 59`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_carried] THEN STRIP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [UNDISCH_TAC `p521_hyb_limb e 0 < 2 EXP 58 + 128` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 8` THENL
   [UNDISCH_TAC `p521_hyb_limb e 8 < 2 EXP 57 + 64` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `!k. 1 <= k /\ k <= 7 ==> p521_hyb_limb e k < 2 EXP 58 + 64` THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_ARITH_TAC);;

(* The extra term loaded from a slot e ("add"): Q_j = the words 2j, 2j+1.   *)

let P521_CBM_ADDQ = prove
 (`!e. (!k. k <= 8
            ==> p521_hyb_limb
                 (p521_cb_qnum
                   (word_join (word(bigdigit e 1):int64) (word(bigdigit e 0):int64))
                   (word_join (word(bigdigit e 3):int64) (word(bigdigit e 2):int64))
                   (word_join (word(bigdigit e 5):int64) (word(bigdigit e 4):int64))
                   (word_join (word(bigdigit e 7):int64) (word(bigdigit e 6):int64))
                   (word_join (word(bigdigit e 9):int64) (word(bigdigit e 8):int64)))
                 k = p521_hyb_limb e k) /\
       p521_hyb_val
        (p521_cb_qnum
          (word_join (word(bigdigit e 1):int64) (word(bigdigit e 0):int64))
          (word_join (word(bigdigit e 3):int64) (word(bigdigit e 2):int64))
          (word_join (word(bigdigit e 5):int64) (word(bigdigit e 4):int64))
          (word_join (word(bigdigit e 7):int64) (word(bigdigit e 6):int64))
          (word_join (word(bigdigit e 9):int64) (word(bigdigit e 8):int64))) =
       p521_hyb_val e`,
  GEN_TAC THEN REWRITE_TAC[P521_CBM_QNUM_JOIN] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPECL
   (map (fun i -> mk_comb(`word:num->int64`,
          mk_comb(mk_comb(`bigdigit`,`e:num`),mk_small_numeral i))) (0--9))
   P521_CBM_LIMB_WORDLIST)) THEN
  REWRITE_TAC[VAL_WORD_BIGDIGIT] THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  ASM_REWRITE_TAC[p521_hyb_val; p521_hyb_limb; p521_hyb_rword] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The extra term 2p - e ("sub"): Q_j = 16*M58 - words lanewise (the hi lane *)
(* of Q3: 16*M57), after P521_LIN_CANON_TAC.                                 *)

let P521_CBM_SUBW = prove
 (`!c w. w MOD 8 = 0 /\ c MOD 8 = 0 /\ w <= c /\ c < 2 EXP 64
         ==> val(word_sub (word c) (word w):int64) DIV 8 + w DIV 8 = c DIV 8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub (word c) (word w):int64) = c - w` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(word c:int64) = c /\ val(word w:int64) = w`
     (fun th -> REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[VAL_WORD_EQ_EQ; DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MOD_EQ_0]) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN SUBST_ALL_TAC o
    check (is_exists o concl))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "<=" o concl)) THEN
  REWRITE_TAC[ARITH_RULE `a * 8 = 8 * a`; GSYM LEFT_SUB_DISTRIB] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC);;

let P521_CBM_FORALL8 = prove
 (`!P. (!k. k <= 8 ==> P k) <=>
       P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\ P 8`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]);;

let P521_CBM_FORALL17 = prove
 (`!P. (!k. 1 <= k /\ k <= 7 ==> P k) <=>
       P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 7 <=>
    k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`] THEN
  REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2]);;

let P521_CBM_LIMB_WL = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9:int64.
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 0 = val w0 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 1 = val w2 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 2 = val w4 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 3 = val w6 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 4 = val w8 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 5 = val w1 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 6 = val w3 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 7 = val w5 DIV 8 /\
     p521_hyb_limb (bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9]) 8 = val w7 DIV 8`,
  REPEAT GEN_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC_ALL P521_CBM_LIMB_WORDLIST)) THEN
  REWRITE_TAC[]);;

let P521_CBM_SUBQ = prove
 (`!e. p521_hyb_carried e
       ==> (!k. k <= 8
                ==> p521_hyb_limb
                     (p521_cb_qnum
                       (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 1)):int64)
                                  (word_sub (word 4611686018427387888) (word(bigdigit e 0)):int64))
                       (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 3)):int64)
                                  (word_sub (word 4611686018427387888) (word(bigdigit e 2)):int64))
                       (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 5)):int64)
                                  (word_sub (word 4611686018427387888) (word(bigdigit e 4)):int64))
                       (word_join (word_sub (word 2305843009213693936) (word(bigdigit e 7)):int64)
                                  (word_sub (word 4611686018427387888) (word(bigdigit e 6)):int64))
                       (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 9)):int64)
                                  (word_sub (word 4611686018427387888) (word(bigdigit e 8)):int64)))
                     k < 2 EXP 59) /\
           &(p521_hyb_val
              (p521_cb_qnum
                (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 1)):int64)
                           (word_sub (word 4611686018427387888) (word(bigdigit e 0)):int64))
                (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 3)):int64)
                           (word_sub (word 4611686018427387888) (word(bigdigit e 2)):int64))
                (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 5)):int64)
                           (word_sub (word 4611686018427387888) (word(bigdigit e 4)):int64))
                (word_join (word_sub (word 2305843009213693936) (word(bigdigit e 7)):int64)
                           (word_sub (word 4611686018427387888) (word(bigdigit e 6)):int64))
                (word_join (word_sub (word 4611686018427387888) (word(bigdigit e 9)):int64)
                           (word_sub (word 4611686018427387888) (word(bigdigit e 8)):int64)))):int =
           &2 * &p_521 - &(p521_hyb_val e)`,
  GEN_TAC THEN
  REWRITE_TAC[p521_hyb_carried; P521_CBM_FORALL8; P521_CBM_FORALL17] THEN
  REWRITE_TAC[P521_CBM_QNUM_JOIN; p521_hyb_val; P521_CBM_LIMB_WL] THEN
  REWRITE_TAC[p521_hyb_limb; p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  MAP_EVERY (fun (c,j) ->
    MP_TAC(SPECL [mk_small_numeral c; mk_comb(mk_comb(`bigdigit`,`e:num`),
                  mk_small_numeral j)] P521_CBM_SUBW))
   [4611686018427387888,0; 4611686018427387888,1; 4611686018427387888,2;
    4611686018427387888,3; 4611686018427387888,4; 4611686018427387888,5;
    4611686018427387888,6; 2305843009213693936,7; 4611686018427387888,8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RDIV_LT_EQ; ARITH_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p_521] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_CLAUSES]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN ASM_INT_ARITH_TAC);;

let P521_CBM_ALIGNED_16 = prove
 (`!x:int64. aligned 2048 x ==> aligned 16 x`,
  REWRITE_TAC[aligned; DIMINDEX_64] THEN GEN_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (q ==> r) ==> (p /\ q ==> b /\ r)`) THEN CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV;
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] DIVIDES_TRANS) THEN CONV_TAC DIVIDES_CONV]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Memory views: the 16-byte words of a slot, merging them back, the zero    *)
(* R-form, and the 16-byte words of a constant block.                        *)
(* ------------------------------------------------------------------------- *)

let P521_CBM_B64 = prove
 (`!a v s j. read (memory :> bytes(a,80)) s = v /\ j < 10
             ==> read (memory :> bytes64 (word_add a (word(8 * j)))) s =
                 word(bigdigit v j)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  ASM_REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY; WORD_VAL]);;

let P521_CBM_B128 = prove
 (`!a v s k. read (memory :> bytes(a,80)) s = v /\ k < 5
             ==> read (memory :> bytes128 (word_add a (word(16 * k)))) s =
                 word_join (word(bigdigit v (2 * k + 1)):int64)
                           (word(bigdigit v (2 * k)):int64)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `16 * k + 8 = 8 * (2 * k + 1)`;
              ARITH_RULE `16 * k = 8 * (2 * k)`] THEN
  BINOP_TAC THEN MATCH_MP_TAC P521_CBM_B64 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let P521_CBM_B128_OF = prove
 (`!a n v s k. read (memory :> bytes(a,n)) s = v /\ 16 * (k + 1) <= n
               ==> read (memory :> bytes128 (word_add a (word(16 * k)))) s =
                   word((v DIV 2 EXP (128 * k)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `128 * k = 8 * (16 * k)`; ARITH_RULE `128 = 8 * 16`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_CBM_READ_SPLIT128 = prove
 (`!a s n. read (memory :> bytes(a,16 * (n + 1))) s =
           val(read (memory :> bytes128 a) s) +
           2 EXP 128 * read (memory :> bytes(word_add a (word 16),16 * n)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * (n + 1) = 16 + 16 * n`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128; ARITH_RULE `128 = 8 * 16`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT]);;

let P521_CBM_LOWDIGITS_CONV =
  let c0, cs = CONJ_PAIR LOWDIGITS_CLAUSES in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("lowdigits",_),v),n) when is_numeral n ->
        let k = dest_small_numeral n in
        if k = 0 then REWR_CONV c0 tm else
        let th = SYM(NUM_ADD_CONV(mk_binop `(+):num->num->num`
                    (mk_small_numeral(k-1)) `1`)) in
        (RAND_CONV (K th) THENC REWR_CONV cs THENC RAND_CONV conv) tm
    | _ -> failwith "P521_CBM_LOWDIGITS_CONV" in
  conv;;

let P521_CBM_READ_SPLIT128_N n =
  let th = SPEC (mk_small_numeral n)
            (SPEC `s:armstate` (SPEC `a:int64` P521_CBM_READ_SPLIT128)) in
  CONV_RULE(ONCE_DEPTH_CONV (fun t ->
    if is_binop `( * ):num->num->num` t && lhand t = `16` then NUM_REDUCE_CONV t
    else failwith "")) th;;

let P521_CBM_MERGE_CONV =
  let addrconv = TRY_CONV(GEN_REWRITE_CONV I [GSYM WORD_ADD_ASSOC] THENC
                          RAND_CONV WORD_ADD_CONV) in
  let inner c = RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV c))) in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
           Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),n)))),s)
        when is_numeral n && dest_small_numeral n mod 16 = 0 ->
        let k = dest_small_numeral n / 16 in
        if k = 0 then failwith "P521_CBM_MERGE_CONV" else
        let th = INST [a,`a:int64`; s,`s:armstate`]
                   (P521_CBM_READ_SPLIT128_N (k - 1)) in
        if k = 1 then
          (REWR_CONV th THENC
           RAND_CONV(RAND_CONV(REWRITE_CONV[READ_COMPONENT_COMPOSE;
                                            READ_BYTES_TRIVIAL])) THENC
           REWRITE_CONV[MULT_CLAUSES; ADD_CLAUSES]) tm
        else
          (REWR_CONV th THENC
           RAND_CONV(RAND_CONV(inner(LAND_CONV addrconv))) THENC
           RAND_CONV(RAND_CONV conv)) tm
    | _ -> failwith "P521_CBM_MERGE_CONV" in
  conv;;

let P521_CBM_MERGE80 = prove
 (`!a v s.
     v < 2 EXP 640 /\
     read (memory :> bytes128 a) s =
       word_join (word(bigdigit v 1):int64) (word(bigdigit v 0):int64) /\
     read (memory :> bytes128 (word_add a (word 16))) s =
       word_join (word(bigdigit v 3):int64) (word(bigdigit v 2):int64) /\
     read (memory :> bytes128 (word_add a (word 32))) s =
       word_join (word(bigdigit v 5):int64) (word(bigdigit v 4):int64) /\
     read (memory :> bytes128 (word_add a (word 48))) s =
       word_join (word(bigdigit v 7):int64) (word(bigdigit v 6):int64) /\
     read (memory :> bytes128 (word_add a (word 64))) s =
       word_join (word(bigdigit v 9):int64) (word(bigdigit v 8):int64)
     ==> read (memory :> bytes(a,80)) s = v`,
  REPEAT STRIP_TAC THEN CONV_TAC(LAND_CONV P521_CBM_MERGE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[P521_CBM_VAL_JOIN; VAL_WORD_BIGDIGIT] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP LOWDIGITS_SELF (REWRITE_RULE[ARITH_RULE `640 = 64 * 10`] th))]) THEN
  CONV_TAC(RAND_CONV P521_CBM_LOWDIGITS_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_HYB_VAL_0 = prove
 (`p521_hyb_val 0 = 0`,
  REWRITE_TAC[p521_hyb_val; p521_hyb_limb; BIGDIGIT_0] THEN ARITH_TAC);;

let P521_HYB_CARRIED_0 = prove
 (`p521_hyb_carried 0`,
  REWRITE_TAC[p521_hyb_carried; p521_hyb_limb; BIGDIGIT_0] THEN ARITH_TAC);;

prioritize_num();;

(* ========================================================================= *)
(* cb_main proof: the call driver. A segment of cb_main is simulated by a    *)
(* list of actions: plain steps, extra-term loads, and the calls of the      *)
(* leaves, lins and cb_lform with ARM_SUBROUTINE_SIM_TAC, whose outputs are  *)
(* renamed to fixed variable names. The driver keeps the state number, the   *)
(* room parity and the pending product of the leaf pipeline in references    *)
(* (set by CBM_INIT_TAC; the tactics are applied in sequence, one goal).     *)
(* ========================================================================= *)

let CBM_LEAF_M_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0, p521_hyb_cb_leaf_m_mc,
   P521_HYB_CB_LEAF_M_SUBR_CORRECT);;
let CBM_LEAF_M0_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0x540, p521_hyb_cb_leaf_m0_mc,
   P521_HYB_CB_LEAF_M0_SUBR_CORRECT);;
let CBM_LEAF_M0J_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0x540, p521_hyb_cb_leaf_m0_mc,
   P521_HYB_CB_LEAF_M0_JUNK_SUBR_CORRECT);;
let CBM_LEAF_ML_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0xa80, p521_hyb_cb_leaf_mL_mc,
   P521_HYB_CB_LEAF_ML_SUBR_CORRECT);;
let CBM_LIN_BF_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0x1040, p521_hyb_cb_lin_bf_mc,
   P521_HYB_CB_LIN_BF_CORRECT);;
let CBM_LIN1_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0x1180, p521_hyb_cb_lin1_mc,
   P521_HYB_CB_LIN1_CORRECT);;
let CBM_LFORM_TAC = ARM_SUBROUTINE_SIM_TAC
  (p521_cbm_mc, P521_CBM_EXEC, 0x1280, p521_hyb_cb_lform_mc,
   P521_HYB_CB_LFORM_SUBR_CORRECT);;

let cbm_n = ref 0;;
let cbm_par = ref 0;;
let cbm_pend = ref (None : (term * term) option);;
let cbm_trace = ref true;;

let cbm_state () = mk_var("s"^string_of_int(!cbm_n),`:armstate`);;

let CBM_INIT_TAC n par pend : tactic = fun gl ->
  cbm_n := n; cbm_par := par; cbm_pend := pend; ALL_TAC gl;;

let cbm_room k =
  if k = 0 then `sp2:int64` else `word_add (sp2:int64) (word 1024)`;;

(* the value of register (or component) c in the current state *)
let cbm_comp_val c ((asl,w):goal) =
  let s = cbm_state () in
  let t = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,c),s) in
  try rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                                is_eq c && lhs c = t) asl)))
  with Failure _ -> failwith ("cbm_comp_val: " ^ string_of_term t);;

let cbm_mem_tm =
  let tpl = `read (memory :> bytes(a:int64,k)) (s:armstate)` in
  fun a k s -> subst [a,`a:int64`; mk_small_numeral k,`k:num`; s,`s:armstate`] tpl;;

let cbm_mem_val a k ((asl,w):goal) =
  let t = cbm_mem_tm a k (cbm_state ()) in
  try Some(rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                                is_eq c && lhs c = t) asl))))
  with Failure _ -> None;;

let cbm_is_lform t =
  match t with Comb(Const("p521_cb_lform",_),_) -> true | _ -> false;;

(* ARM_STEPS_TAC over k plain instructions *)
let CBM_STEPS_TAC k : tactic = fun gl ->
  if k = 0 then ALL_TAC gl else
  let n = !cbm_n in
  cbm_n := n + k;
  ARM_STEPS_TAC P521_CBM_EXEC ((n+1)--(n+k)) gl;;

(* rename the free variable v to nm everywhere *)
let CBM_RENAME_TAC (v:term) (nm:string) : tactic = fun (asl,w as gl) ->
  let v' = mk_var(nm, type_of v) in
  if v = v' then ALL_TAC gl else
  let hs = filter (fun (_,th) -> vfree_in v (concl th)) asl in
  (MAP_EVERY (fun (_,th) -> UNDISCH_TAC (concl th)) hs THEN
   SPEC_TAC(v,v') THEN X_GEN_TAC v' THEN REPEAT DISCH_TAC) gl;;

(* rename the value of the 80-byte slot at address a (a variable) *)
let CBM_RENAME_SLOT_TAC a nm : tactic = fun gl ->
  match cbm_mem_val a 80 gl with
    Some v when is_var v -> CBM_RENAME_TAC v nm gl
  | _ -> failwith ("CBM_RENAME_SLOT_TAC: no variable at " ^ string_of_term a);;

let cbm_il_mem r k =
  subst [r,`r:(armstate,int64)component`]
   (if k = 80 then `read (memory :> bytes(read r s,80)) s`
    else `read (memory :> bytes(read r s,368)) s`);;

let cbm_regs = [`read X0 s`; `read X1 s`; `read X4 s`];;
let cbm_qregs = [`read Q0 s`; `read Q1 s`; `read Q2 s`; `read Q3 s`; `read Q4 s`];;

(* A leaf call (the bl already stepped): kind "m", "m0", "m0j" or "mL", the *)
(* output (finish of the pending product) renamed to out.                   *)
let CBM_LEAF_TAC kind (out:string) : tactic = fun gl ->
  let n = !cbm_n + 1 in
  let rn = cbm_room !cbm_par and ro = cbm_room (1 - !cbm_par) in
  let x0v = cbm_comp_val `X0` gl and x1v = cbm_comp_val `X1` gl
  and x4v = cbm_comp_val `X4` gl in
  let newpend =
    match cbm_mem_val x0v 368 gl, cbm_mem_val x1v 80 gl with
      Some la, Some b when cbm_is_lform la -> Some(rand la, b)
    | _ -> None in
  let cd = match !cbm_pend with
      Some(c,d) -> [c;d]
    | None -> if kind = "m0j" then [] else
              failwith "CBM_LEAF_TAC: junk pending product needs m0j" in
  let base = cbm_regs @ [rn; ro; cbm_il_mem `X0` 368; cbm_il_mem `X1` 80] in
  let tac, il =
    match kind with
      "m" -> CBM_LEAF_M_TAC, base @ cd @ cbm_qregs @ [`pc:num`; `read X30 s`]
    | "m0" -> CBM_LEAF_M0_TAC, base @ cd @ [`pc + 1344`; `read X30 s`]
    | "m0j" -> CBM_LEAF_M0J_TAC, base @ [`pc + 1344`; `read X30 s`]
    | "mL" -> CBM_LEAF_ML_TAC, base @ cd @ [`pc + 2688`; `read X30 s`]
    | _ -> failwith "CBM_LEAF_TAC: kind" in
  cbm_n := n; cbm_par := 1 - !cbm_par; cbm_pend := newpend;
  (tac il n THEN
   (if kind = "m0j" then ALL_TAC else CBM_RENAME_SLOT_TAC x4v out)) gl;;

let CBM_LIN_BF_TAC' (outu:string) (outv:string) : tactic = fun gl ->
  let n = !cbm_n + 1 in
  let x4v = cbm_comp_val `X4` gl and x5v = cbm_comp_val `X5` gl in
  let il = [`read X0 s`; `read X1 s`; `read X4 s`; `read X5 s`;
            cbm_il_mem `X0` 80; cbm_il_mem `X1` 80; `pc + 4160`; `read X30 s`] in
  cbm_n := n;
  (CBM_LIN_BF_TAC il n THEN CBM_RENAME_SLOT_TAC x4v outu THEN
   CBM_RENAME_SLOT_TAC x5v outv) gl;;

let CBM_LIN1_TAC' (sh:int) (ng:bool) (out:string) : tactic = fun gl ->
  let n = !cbm_n + 1 in
  let x4v = cbm_comp_val `X4` gl in
  let il = [`read X3 s`; `read X0 s`; `read X1 s`; `read X4 s`;
            mk_small_numeral sh; (if ng then `T` else `F`);
            cbm_il_mem `X0` 80; cbm_il_mem `X1` 80; `pc + 4480`; `read X30 s`] in
  cbm_n := n;
  (CBM_LIN1_TAC il n THEN CBM_RENAME_SLOT_TAC x4v out) gl;;

let CBM_LFORM_TAC' : tactic = fun gl ->
  let n = !cbm_n + 1 in
  let il = [`read X5 s`; cbm_il_mem `X5` 80; `pc + 4736`; `read X30 s`] in
  cbm_n := n;
  CBM_LFORM_TAC il n gl;;

(* ------------------------------------------------------------------------- *)
(* Extra terms: the 16-byte words of a slot (before its ldp/ldr q loads),   *)
(* and the limb bound and value of the extra term (after the loads, before  *)
(* the leaf_m call).                                                         *)
(* ------------------------------------------------------------------------- *)

let cbm_xval = ref (`0`);;

let cbm_norm_addr_rule =
  CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THENC
            ONCE_DEPTH_CONV NUM_REDUCE_CONV) o
  REWRITE_RULE[WORD_ADD_0; MULT_CLAUSES];;

let CBM_XLOAD_TAC (a:term) (vname:string) : tactic = fun (asl,w as gl) ->
  let s = cbm_state () in
  let t = cbm_mem_tm a 80 s in
  let th80 = snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = t) asl) in
  let v = rhs(concl th80) in
  cbm_xval := v;
  let one k =
    let th = SPECL [a; v; s; mk_small_numeral k] P521_CBM_B128 in
    let th' = MP th (CONJ th80 (EQT_ELIM(NUM_REDUCE_CONV
                (mk_binop `(<):num->num->bool` (mk_small_numeral k) `5`)))) in
    cbm_norm_addr_rule th' in
  MAP_EVERY (ASSUME_TAC o one) (0--4) gl;;

let cbm_mentions_bigdigit v tm =
  can (find_term (fun t -> match t with
         Comb(Comb(Const("bigdigit",_),x),_) -> x = v | _ -> false)) tm;;

let cbm_is_b128_fact th =
  let c = concl th in
  is_eq c && (match lhs c with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
          Comb(Const("bytes128",_),_))),_) -> true
   | _ -> false);;

let CBM_XDROP_TAC : tactic = fun (asl,w) ->
  let v = !cbm_xval in
  ALL_TAC (filter (fun (_,th) -> not (cbm_is_b128_fact th &&
                                      cbm_mentions_bigdigit v (rhs(concl th)))) asl, w);;

let cbm_carried v asl =
  let t = mk_comb(`p521_hyb_carried`, v) in
  snd(find (fun (_,th) -> concl th = t) asl);;

let P521_CBM_LIMB59_TRANSFER = prove
 (`!q e. (!k. k <= 8 ==> p521_hyb_limb q k = p521_hyb_limb e k) /\
         p521_hyb_carried e
         ==> !k. k <= 8 ==> p521_hyb_limb q k < 2 EXP 59`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP P521_CBM_LIMB59)) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let CBM_XDONE_TAC (kind:string) (vname:string) : tactic = fun (asl,w as gl) ->
  let v = !cbm_xval in
  let cth = cbm_carried v asl in
  if kind = "add" then
    let th = SPEC v P521_CBM_ADDQ in
    let l1, l2 = CONJ_PAIR th in
    let bnd = MATCH_MP P521_CBM_LIMB59_TRANSFER (CONJ l1 cth) in
    (CBM_XDROP_TAC THEN ASSUME_TAC bnd THEN ASSUME_TAC l2) gl
  else
    (P521_LIN_CANON_TAC THEN CBM_XDROP_TAC THEN
     MP_TAC(MATCH_MP P521_CBM_SUBQ cth) THEN
     DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) gl;;

(* ------------------------------------------------------------------------- *)
(* Node facts: from the congruence of a call's output v, prove the given     *)
(* node facts (field values), then drop the congruence and the extra-term    *)
(* facts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let cbm_is_cong_of v tm =
  match strip_comb tm with
    Const("==",_), [x; _; _] ->
      (match x with
         Comb(Const("int_of_num",_),Comb(Const("p521_hyb_val",_),y)) -> y = v
       | _ -> false)
  | _ -> false;;

let cbm_is_qnum_fact th =
  let c = concl th in
  can (find_term (fun t -> match t with
         Comb(Comb(Comb(Comb(Comb(Const("p521_cb_qnum",_),_),_),_),_),_) -> true
       | _ -> false)) c &&
  not (can (find_term (fun t -> match t with
         Comb(Const("read",_),_) -> true | _ -> false)) c);;

let CBM_NODE_PROVE =
  let defs = [p521_cb_fe; p521_cb_id; p521_comb_add; p521_comb_sub;
              p521_comb_mul; p521_comb_sqr; p521_comb_dbl; p521_comb_dsub;
              p521_comb_quad] in
  fun cth fact ->
    let th = prove(mk_imp(concl cth, fact),
      DISCH_TAC THEN REWRITE_TAC defs THEN
      CONV_TAC(BINOP_CONV INT_REM_DOWN_CONV) THEN REWRITE_TAC[INT_REM_EQ] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[P521_HYB_VAL_0] THEN
      CONV_TAC INTEGER_RULE) in
    MP th cth;;

let CBM_NODE_TAC (out:string) (facts:term list) : tactic = fun (asl,w as gl) ->
  let v = mk_var(out, `:num`) in
  let (_,cth) = try find (fun (_,th) -> cbm_is_cong_of v (concl th)) asl
    with Failure _ -> failwith ("CBM_NODE_TAC: no congruence for " ^ out) in
  let qths = map snd (filter (fun (_,th) -> cbm_is_qnum_fact th) asl) in
  let cth' = REWRITE_RULE (P521_HYB_VAL_0 :: qths) cth in
  let nths = map (CBM_NODE_PROVE cth') facts in
  let asl' = filter (fun (_,th) -> not (concl th = concl cth) &&
                                   not (cbm_is_qnum_fact th)) asl in
  MAP_EVERY ASSUME_TAC nths (asl',w);;

let CBM_IDFACT_TAC (t:term) : tactic =
  ASSUME_TAC(prove(t, REWRITE_TAC[p521_cb_id]));;

(* ------------------------------------------------------------------------- *)
(* The end of a segment: match the let-chain against the node facts (plus    *)
(* the virtual identity facts of the bindings the segment does not compute), *)
(* drop the node facts (they would expand the field values recursively),     *)
(* and prove the postcondition with the given existential witnesses.         *)
(* ------------------------------------------------------------------------- *)

let cbm_is_node th =
  let c = concl th in
  is_eq c &&
  (match lhs c with
     Comb(Const("p521_cb_fe",_),_) -> true
   | Comb(Const("p521_cb_id",_),_) -> true
   | _ -> false);;

let cbm_node_var th =
  match lhs(concl th) with
    Comb(Const("p521_cb_fe",_),v) -> v
  | _ -> failwith "cbm_node_var";;

(* rewrite with ths and the assumptions other than the node facts (except
   those of the variables in keep); the node facts stay in the assumptions
   (the chain theorem has them as hypotheses) but are not used, since they
   would expand the field values recursively *)
let CBM_REWRITE_NONODE_TAC (keep:term list) (ths:thm list) : tactic =
  fun (asl,w as gl) ->
  let drop th = cbm_is_node th &&
                not (can cbm_node_var th && mem (cbm_node_var th) keep) in
  REWRITE_TAC (ths @ filter (fun th -> not (drop th)) (map snd asl)) gl;;

(* the chain theorem: args the chain arguments, virt the virtual identity
   facts, specials the variables (e.g. c_nS) whose node facts are then used
   to rewrite the arguments into their state form *)
let cbm_chain_thm def (args:term list) (virt:term list) (specials:term list) asl =
  let nodes = map snd (filter (fun (_,th) -> cbm_is_node th) asl) in
  let vths = map (fun t -> prove(t, REWRITE_TAC[p521_cb_id])) virt in
  let th = P521_COMB_LET_MATCH def args (vths @ nodes) in
  let sths = map (fun v -> find (fun th -> can cbm_node_var th &&
                                   cbm_node_var th = v) nodes) specials in
  PURE_REWRITE_RULE sths (PURE_REWRITE_RULE[p521_cb_id] th);;

let CBM_FINAL_TAC def (args:term list) (virt:term list) (specials:term list)
                  (wit:term list) (keep:term list) : tactic =
  fun (asl,w as gl) ->
  let thc = cbm_chain_thm def args virt specials asl in
  (ENSURES_FINAL_STATE_TAC THEN CBM_REWRITE_NONODE_TAC keep [] THEN
   MAP_EVERY EXISTS_TAC wit THEN CBM_REWRITE_NONODE_TAC keep [thc]) gl;;

(* the start of a body/last segment: the pending product (rm, rt) and the
   extra term pe in Q0-Q4 (limb bound and value) *)
let CBM_LOOP_INIT_TAC par (rm:term) (rt:term) (pe:term) : tactic =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_16) THEN
  CBM_INIT_TAC 0 par (Some(rm, rt)) THEN
  (fun g -> cbm_xval := pe; ALL_TAC g) THEN
  CBM_XDONE_TAC "add" "pe";;

(* ------------------------------------------------------------------------- *)
(* The output copy at the end of cb_main: the three R-forms X, N, Z at       *)
(* sp2 + 2304, 2384, 3728 to outp, outp + 80, outp + 160.                    *)
(* ------------------------------------------------------------------------- *)

let P521_CBM_READ80_BOUND = prove
 (`!a s v. read (memory :> bytes(a,80)) s = v ==> v < 2 EXP 640`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `640 = 8 * 80`) THEN REWRITE_TAC[READ_BYTES_BOUND]);;

let cbm_is_read80_of v th =
  let c = concl th in
  is_eq c && rhs c = v &&
  (match lhs c with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes",_),Comb(Comb(Const(",",_),_),k)))),_) ->
       k = `80`
   | _ -> false);;

let CBM_MERGE_OUT_TAC (a:term) (v:term) : tactic = fun (asl,w as gl) ->
  let s = cbm_state () in
  let bth = MATCH_MP P521_CBM_READ80_BOUND
              (snd(find (fun (_,th) -> cbm_is_read80_of v th) asl)) in
  let th0 = SPECL [a; v; s] P521_CBM_MERGE80 in
  let th1 = CONV_RULE (LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) th0 in
  (MP_TAC th1 THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN (ACCEPT_TAC bth ORELSE FIRST_ASSUM ACCEPT_TAC);
     DISCH_TAC]) gl;;

let CBM_COPY_TAC : tactic =
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 2304)` "x" THEN
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 2384)` "n" THEN
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3728)` "z" THEN
  CBM_STEPS_TAC 23 THEN
  (fun (asl,w as gl) ->
     let s = cbm_state () in
     let v a = rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                 is_eq c && lhs c = cbm_mem_tm a 80 s) asl))) in
     let vx = v `word_add (sp2:int64) (word 2304)`
     and vn = v `word_add (sp2:int64) (word 2384)`
     and vz = v `word_add (sp2:int64) (word 3728)` in
     (CBM_MERGE_OUT_TAC `outp:int64` vx THEN
      CBM_MERGE_OUT_TAC `word_add (outp:int64) (word 80)` vn THEN
      CBM_MERGE_OUT_TAC `word_add (outp:int64) (word 160)` vz) gl);;

(* ------------------------------------------------------------------------- *)
(* The prep segment: the 30 words of the table header, and the zero slot     *)
(* and the lin1 records once they have been stored.                          *)
(* ------------------------------------------------------------------------- *)

let CBM_HDR_TAC (tb:term) : tactic = fun (asl,w as gl) ->
  let s = cbm_state () in
  let th = snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && rhs c = `p521_cbm_hdr`) asl) in
  let th' = CONV_RULE(RAND_CONV(REWR_CONV p521_cbm_hdr)) th in
  let v = rhs(concl th') in
  let one k =
    let t = SPECL [tb; `480`; v; s; mk_small_numeral k] P521_CBM_B128_OF in
    let a = rand(lhand(concl t)) in
    let t' = MP t (CONJ th' (EQT_ELIM(NUM_REDUCE_CONV a))) in
    CONV_RULE(RAND_CONV(RAND_CONV(TRY_CONV NUM_REDUCE_CONV))) (cbm_norm_addr_rule t') in
  MAP_EVERY (ASSUME_TAC o one) (0--29) gl;;

let CBM_MEM_NUMERAL_TAC (t:term) : tactic =
  SUBGOAL_THEN t ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV P521_CBM_MERGE_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[P521_LINS_CB_LIN1_RECORDS; bignum_of_wordlist; VAL_WORD;
                DIMINDEX_128; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let CBM_PRO_FRAME_TAC : tactic = fun (asl,w as gl) ->
  let s = cbm_state () in
  let ad k = mk_comb(mk_comb(`word_add:int64->int64->int64`, `sp2:int64`),
                     mk_comb(`word:num->int64`, mk_small_numeral k)) in
  let zero = mk_eq(cbm_mem_tm (ad 720) 80 s, `0`) in
  let recs = [864, `p521_lins_cb_lin1_record 0 F`;
              928, `p521_lins_cb_lin1_record 0 T`;
              1744, `p521_lins_cb_lin1_record 1 T`;
              1808, `p521_lins_cb_lin1_record 1 F`;
              1872, `p521_lins_cb_lin1_record 2 F`] in
  let rect (k, r) = mk_eq(cbm_mem_tm (ad k) 64 s, r) in
  EVERY (map CBM_MEM_NUMERAL_TAC (zero :: map rect recs)) gl;;

let CBM_FINAL_NOCHAIN_TAC (wit:term list) (keep:term list) : tactic =
  ENSURES_FINAL_STATE_TAC THEN CBM_REWRITE_NONODE_TAC keep [] THEN
  MAP_EVERY EXISTS_TAC wit THEN CBM_REWRITE_NONODE_TAC keep [];;

(* the simulator writes the loaded constant 2^64 of Q22 as word(2 EXP 64) *)
let CBM_Q22_FIX_TAC : tactic =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV(fun t ->
    if t = `2 EXP 64` then NUM_REDUCE_CONV t else failwith "")));;

(* ========================================================================= *)
(* cb_main proof: pieces of the segment statements (as strings).            *)
(* ========================================================================= *)

prioritize_num();;

let cbm_and = String.concat " /\\\n  ";;

let cbm_consts_pre = cbm_and
 ["read Q22 s = word 18446744073709551616";
  "read Q23 s = word 18446744073709551610";
  "read Q24 s = word 1";
  "read Q25 s = word 0";
  "read Q26 s = word 316356262996809977751106080346722009088";
  "read Q27 s = word 47852207848256971261110430892071845879";
  "read Q28 s = word 340282366920938462430356939304033320902";
  "read Q29 s = word 288230376151711743";
  "read Q30 s = word 2658455991569831727649100423002849279";
  "read Q31 s = word 5316911983139663473456714543563538431"];;

let cbm_addr k = if k = 0 then "sp2" else Printf.sprintf "word_add sp2 (word %d)" k;;

let cbm_slot80 k v = Printf.sprintf "read (memory :> bytes(%s,80)) s = %s" (cbm_addr k) v;;
let cbm_slotL k v = cbm_and [cbm_slot80 k v;
  Printf.sprintf "read (memory :> bytes(%s,368)) s = p521_cb_lform %s" (cbm_addr k) v];;

let cbm_frame_pre = cbm_and
 [cbm_slot80 720 "0";
  "read (memory :> bytes(word_add sp2 (word 864),64)) s = p521_lins_cb_lin1_record 0 F";
  "read (memory :> bytes(word_add sp2 (word 928),64)) s = p521_lins_cb_lin1_record 0 T";
  "read (memory :> bytes(word_add sp2 (word 1744),64)) s = p521_lins_cb_lin1_record 1 T";
  "read (memory :> bytes(word_add sp2 (word 1808),64)) s = p521_lins_cb_lin1_record 1 F";
  "read (memory :> bytes(word_add sp2 (word 1872),64)) s = p521_lins_cb_lin1_record 2 F"];;

let cbm_qwords v = cbm_and (map (fun k ->
  Printf.sprintf "read Q%d s = word_join (word(bigdigit %s %d):int64) (word(bigdigit %s %d):int64)"
    k v (2*k+1) v (2*k)) (0--4));;

let cbm_room_fact par rm rt =
  (* par = parity of X2: X2 = sp2 + 368 + 1024 par; the pending room is the
     other one *)
  Printf.sprintf "read (memory :> bytes(%s,720)) s = p521_cb_room (p521_cb_lform %s) %s"
    (if par = 0 then "word_add sp2 (word 1024)" else "sp2") rm rt;;

let cbm_carried_s vs = cbm_and (map (fun v -> "p521_hyb_carried " ^ v) vs);;

let cbm_fe v = "p521_cb_fe " ^ v;;

(* the state at a loop head: slots, pending room, extra term in Q0-Q4 *)
let cbm_state_facts par (xr,rm,rt,pe,fn,l0,l1) = cbm_and
 [cbm_slot80 2304 xr; cbm_slotL 2464 fn; cbm_slotL 2832 l0; cbm_slotL 3200 l1;
  cbm_room_fact par rm rt; cbm_qwords pe];;

let cbm_state_value (xr,rm,rt,pe,fn,l0,l1) =
  Printf.sprintf "(p521_cb_fe %s, p521_comb_add (p521_comb_mul (p521_cb_fe %s) (p521_cb_fe %s)) (p521_cb_fe %s), p521_cb_fe %s, p521_cb_fe %s, p521_cb_fe %s)"
    xr rm rt pe fn l0 l1;;

let cbm_regs_mc =
  "MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;\n" ^
  "           X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;\n" ^
  "           X28; X30] ,,\n" ^
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14;\n" ^
  "           Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,\n" ^
  "MAYCHANGE [events]";;

let cbm_slots_mc = "memory :> bytes(sp2,720); memory :> bytes(word_add sp2 (word 1024),720);\n" ^
                   "           memory :> bytes(word_add sp2 (word 1936),4208)";;

(* area slots *)
let cbm_area_offs = [0,"sA"; 80,"d0"; 448,"sB"; 528,"d1"; 896,"rA"; 976,"eA";
                     1056,"rB"; 1136,"eB"];;

(* The prep segment: from region 0x137c (after the 2048-alignment of SP) to *)
(* the start of the begin chain at region 0x14b0. It stores the output and  *)
(* table pointers, makes the zero slot, copies the lin1 records, loads the   *)
(* leaf constants and prepares the areas A (column 15) and B (column 14)     *)
(* from the 16 entries at ep.                                                *)

let cbm_pro_evars = map (fun k -> "e" ^ string_of_int k) (0--15);;

let cbm_pro_vars = "pc sp2 outp ep tb " ^ String.concat " " cbm_pro_evars;;

let cbm_pro_entries = cbm_and (map (fun k ->
  if k = 0 then "read (memory :> bytes(ep,80)) s = e0" else
  Printf.sprintf "read (memory :> bytes(word_add ep (word %d),80)) s = e%d" (80*k) k)
  (0--15));;

(* area slot facts, with L-forms for d0 and d1 *)
let cbm_area8 base pre = cbm_and
 [cbm_slot80 base (pre ^ "sA"); cbm_slotL (base + 80) (pre ^ "d0");
  cbm_slot80 (base + 448) (pre ^ "sB"); cbm_slotL (base + 528) (pre ^ "d1");
  cbm_slot80 (base + 896) (pre ^ "rA"); cbm_slot80 (base + 976) (pre ^ "eA");
  cbm_slot80 (base + 1056) (pre ^ "rB"); cbm_slot80 (base + 1136) (pre ^ "eB")];;

(* node facts of an area from the 8 entries e(k0) .. e(k0+7) *)
let cbm_area_nodes pre k0 =
  let e k = "p521_cb_fe e" ^ string_of_int (k0 + k) in
  cbm_and
   [Printf.sprintf "p521_cb_fe %ssA = p521_comb_add (%s) (%s)" pre (e 0) (e 2);
    Printf.sprintf "p521_cb_fe %sd0 = p521_comb_sub (%s) (%s)" pre (e 0) (e 2);
    Printf.sprintf "p521_cb_fe %ssB = p521_comb_add (%s) (%s)" pre (e 4) (e 6);
    Printf.sprintf "p521_cb_fe %sd1 = p521_comb_sub (%s) (%s)" pre (e 4) (e 6);
    Printf.sprintf "p521_cb_fe %srA = p521_comb_add (%s) (%s)" pre (e 1) (e 3);
    Printf.sprintf "p521_cb_fe %seA = p521_comb_sub (%s) (%s)" pre (e 1) (e 3);
    Printf.sprintf "p521_cb_fe %srB = p521_comb_add (%s) (%s)" pre (e 5) (e 7);
    Printf.sprintf "p521_cb_fe %seB = p521_comb_sub (%s) (%s)" pre (e 5) (e 7)];;

let cbm_area_names pre = map (fun n -> pre ^ n)
  ["sA"; "d0"; "sB"; "d1"; "rA"; "eA"; "rB"; "eB"];;

let cbm_pro_goal = parse_term ("
 !" ^ cbm_pro_vars ^ ".
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (ep,1280) (sp2,8576) /\\ nonoverlapping (tb,480) (sp2,8576) /\\
   " ^ cbm_carried_s cbm_pro_evars ^ "
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read (memory :> bytes(tb,480)) s = p521_cbm_hdr /\\
         " ^ cbm_pro_entries ^ ")
    (\\s. read PC s = word (pc + 0x14b0) /\\
         read X27 s = word_add ep (word 1280) /\\
         read (memory :> bytes64(word_add sp2 (word 800))) s = outp /\\
         " ^ cbm_consts_pre ^ " /\\
         " ^ cbm_frame_pre ^ " /\\
         ?" ^ String.concat " " (cbm_area_names "a_" @ cbm_area_names "b_") ^ ".
           " ^ cbm_area8 6144 "a_" ^ " /\\
           " ^ cbm_area8 7360 "b_" ^ " /\\
           " ^ cbm_carried_s (cbm_area_names "a_" @ cbm_area_names "b_") ^ " /\\
           " ^ cbm_area_nodes "a_" 0 ^ " /\\
           " ^ cbm_area_nodes "b_" 8 ^ ")
    (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                X28; X30] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14;
                Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;
                Q28; Q29; Q30; Q31] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(sp2,8576)])");;

let cbm_pro_wit = map (fun n -> mk_var(n,`:num`)) (cbm_area_names "a_" @ cbm_area_names "b_");;

(* segment pro: 12 calls, 41 actions *)
(* final memory: *)
(*   ep+0 R e0 *)
(*   ep+80 R e1 *)
(*   ep+160 R e2 *)
(*   ep+240 R e3 *)
(*   ep+320 R e4 *)
(*   ep+400 R e5 *)
(*   ep+480 R e6 *)
(*   ep+560 R e7 *)
(*   ep+640 R e8 *)
(*   ep+720 R e9 *)
(*   ep+800 R e10 *)
(*   ep+880 R e11 *)
(*   ep+960 R e12 *)
(*   ep+1040 R e13 *)
(*   ep+1120 R e14 *)
(*   ep+1200 R e15 *)
(*   sp2+720 R 0 *)
(*   sp2+6144 R a_sA *)
(*   sp2+6224 L a_d0 *)
(*   sp2+6592 R a_sB *)
(*   sp2+6672 L a_d1 *)
(*   sp2+7040 R a_rA *)
(*   sp2+7120 R a_eA *)
(*   sp2+7200 R a_rB *)
(*   sp2+7280 R a_eB *)
(*   sp2+7360 R b_sA *)
(*   sp2+7440 L b_d0 *)
(*   sp2+7808 R b_sB *)
(*   sp2+7888 L b_d1 *)
(*   sp2+8256 R b_rA *)
(*   sp2+8336 R b_eA *)
(*   sp2+8416 R b_rB *)
(*   sp2+8496 R b_eB *)
(* final pending: None, parity 0 *)
(* final q: q0=None q1=None q2=None q3=None q4=None *)
let cbm_seg_pro = [
  CBM_STEPS_TAC 54;
  CBM_LIN_BF_TAC' "a_sA" "a_d0";
  CBM_NODE_TAC "a_sA" [`p521_cb_fe a_sA = p521_comb_add (p521_cb_fe e0) (p521_cb_fe e2)`];
  CBM_NODE_TAC "a_d0" [`p521_cb_fe a_d0 = p521_comb_sub (p521_cb_fe e0) (p521_cb_fe e2)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "a_sB" "a_d1";
  CBM_NODE_TAC "a_sB" [`p521_cb_fe a_sB = p521_comb_add (p521_cb_fe e4) (p521_cb_fe e6)`];
  CBM_NODE_TAC "a_d1" [`p521_cb_fe a_d1 = p521_comb_sub (p521_cb_fe e4) (p521_cb_fe e6)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "a_rA" "a_eA";
  CBM_NODE_TAC "a_rA" [`p521_cb_fe a_rA = p521_comb_add (p521_cb_fe e1) (p521_cb_fe e3)`];
  CBM_NODE_TAC "a_eA" [`p521_cb_fe a_eA = p521_comb_sub (p521_cb_fe e1) (p521_cb_fe e3)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "a_rB" "a_eB";
  CBM_NODE_TAC "a_rB" [`p521_cb_fe a_rB = p521_comb_add (p521_cb_fe e5) (p521_cb_fe e7)`];
  CBM_NODE_TAC "a_eB" [`p521_cb_fe a_eB = p521_comb_sub (p521_cb_fe e5) (p521_cb_fe e7)`];
  CBM_STEPS_TAC 9;
  CBM_LIN_BF_TAC' "b_sA" "b_d0";
  CBM_NODE_TAC "b_sA" [`p521_cb_fe b_sA = p521_comb_add (p521_cb_fe e8) (p521_cb_fe e10)`];
  CBM_NODE_TAC "b_d0" [`p521_cb_fe b_d0 = p521_comb_sub (p521_cb_fe e8) (p521_cb_fe e10)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "b_sB" "b_d1";
  CBM_NODE_TAC "b_sB" [`p521_cb_fe b_sB = p521_comb_add (p521_cb_fe e12) (p521_cb_fe e14)`];
  CBM_NODE_TAC "b_d1" [`p521_cb_fe b_d1 = p521_comb_sub (p521_cb_fe e12) (p521_cb_fe e14)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "b_rA" "b_eA";
  CBM_NODE_TAC "b_rA" [`p521_cb_fe b_rA = p521_comb_add (p521_cb_fe e9) (p521_cb_fe e11)`];
  CBM_NODE_TAC "b_eA" [`p521_cb_fe b_eA = p521_comb_sub (p521_cb_fe e9) (p521_cb_fe e11)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "b_rB" "b_eB";
  CBM_NODE_TAC "b_rB" [`p521_cb_fe b_rB = p521_comb_add (p521_cb_fe e13) (p521_cb_fe e15)`];
  CBM_NODE_TAC "b_eB" [`p521_cb_fe b_eB = p521_comb_sub (p521_cb_fe e13) (p521_cb_fe e15)`];
  CBM_STEPS_TAC 4];;
let cbm_seg_pro_virtual = [
  ];;

(* PRO: region 0x137c -> 0x14b0 (the prep loop cb_n1_1, unrolled). *)
(* The constant Q22 is loaded as word(2 EXP 64): CBM_Q22_FIX_TAC after *)
(* the first 54 steps, so the cb_lform precondition is found.         *)

let P521_CBM_PRO = prove
 (cbm_pro_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  CBM_INIT_TAC 0 0 None THEN CBM_HDR_TAC `tb:int64` THEN
  hd cbm_seg_pro THEN CBM_Q22_FIX_TAC THEN CBM_PRO_FRAME_TAC THEN
  EVERY (tl cbm_seg_pro) THEN
  CBM_FINAL_NOCHAIN_TAC cbm_pro_wit cbm_pro_wit);;

(* The begin segment: from region 0x14b0 to the loop head 0x17c0. *)

let cbm_begin_vars = "pc sp2 bp0 a_sA a_d0 a_sB a_d1 a_rA a_eA a_rB a_eB b_d0 b_d1 ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3 vx0 vx1 vx2 vx3";;

let cbm_begin_goal = parse_term ("
 !" ^ cbm_begin_vars ^ ".
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   " ^ cbm_carried_s ["a_sA";"a_d0";"a_sB";"a_d1";"a_rA";"a_eA";"a_rB";"a_eB";"b_d0";"b_d1"] ^ " /\\
   p521_cb_fe a_sA = p521_comb_add ux0 ux1 /\\ p521_cb_fe a_d0 = p521_comb_sub ux0 ux1 /\\
   p521_cb_fe a_sB = p521_comb_add ux2 ux3 /\\ p521_cb_fe a_d1 = p521_comb_sub ux2 ux3 /\\
   p521_cb_fe a_rA = p521_comb_add uy0 uy1 /\\ p521_cb_fe a_eA = p521_comb_sub uy0 uy1 /\\
   p521_cb_fe a_rB = p521_comb_add uy2 uy3 /\\ p521_cb_fe a_eB = p521_comb_sub uy2 uy3 /\\
   p521_cb_fe b_d0 = p521_comb_sub vx0 vx1 /\\ p521_cb_fe b_d1 = p521_comb_sub vx2 vx3
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x14b0) /\\ read SP s = sp2 /\\ read X27 s = bp0 /\\
         " ^ cbm_consts_pre ^ " /\\
         " ^ cbm_frame_pre ^ " /\\
         " ^ cbm_and [cbm_slot80 6144 "a_sA"; cbm_slotL 6224 "a_d0"; cbm_slot80 6592 "a_sB";
                      cbm_slotL 6672 "a_d1"; cbm_slot80 7040 "a_rA"; cbm_slot80 7120 "a_eA";
                      cbm_slot80 7200 "a_rB"; cbm_slot80 7280 "a_eB";
                      cbm_slotL 7440 "b_d0"; cbm_slotL 7888 "b_d1"] ^ ")
    (\\s. read PC s = word (pc + 0x17c0) /\\
         read X2 s = word_add sp2 (word 368) /\\ read X24 s = bp0 /\\
         read X25 s = word_add sp2 (word 7360) /\\ read X26 s = word 14 /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word 6144) /\\
         ?xr rm rt pe fn l0 l1.
           " ^ cbm_state_facts 0 ("xr","rm","rt","pe","fn","l0","l1") ^ " /\\
           " ^ cbm_carried_s ["xr";"rm";"rt";"pe";"fn";"l0";"l1"] ^ " /\\
           p521_comb_begin ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3 vx0 vx1 vx2 vx3 =
           " ^ cbm_state_value ("xr","rm","rt","pe","fn","l0","l1") ^ ")
    (" ^ cbm_regs_mc ^ " ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ "])");;

(* segment begin: 35 calls, 127 actions *)
(* final memory: *)
(*   sp2+720 R 0 *)
(*   sp2+2304 R c_XR *)
(*   sp2+2464 L c_Fn *)
(*   sp2+2832 L c_L0n *)
(*   sp2+3200 L c_L1n *)
(*   sp2+3568 R c_Rt *)
(*   sp2+3648 R c_Rn2 *)
(*   sp2+3728 R c_gH *)
(*   sp2+3808 L c_Rm *)
(*   sp2+4176 L c_Z *)
(*   sp2+4544 L c_qk *)
(*   sp2+5040 R c_An2 *)
(*   sp2+5120 R c_Bn2 *)
(*   sp2+5200 L c_k *)
(*   sp2+5728 L c_dd *)
(*   sp2+6144 R a_sA *)
(*   sp2+6224 L a_d0 *)
(*   sp2+6592 R a_sB *)
(*   sp2+6672 L a_d1 *)
(*   sp2+7040 R a_rA *)
(*   sp2+7120 R a_eA *)
(*   sp2+7200 R a_rB *)
(*   sp2+7280 R a_eB *)
(*   sp2+7360 R b_sA *)
(*   sp2+7440 L b_d0 *)
(*   sp2+7808 R b_sB *)
(*   sp2+7888 L b_d1 *)
(*   sp2+8256 R b_rA *)
(*   sp2+8336 R b_eA *)
(*   sp2+8416 R b_rB *)
(*   sp2+8496 R b_eB *)
(* final pending: (c_Rm[Rm], c_Rt[Rt]), parity 0 *)
(* final q: q0=('w', c_Rn2[Rn2], 0) q1=('w', c_Rn2[Rn2], 1) q2=('w', c_Rn2[Rn2], 2) q3=('w', c_Rn2[Rn2], 3) q4=('w', c_Rn2[Rn2], 4) *)
(* chain begin bindings not computed: ['Rn1', 'NR'] *)
let cbm_seg_begin = [
  CBM_STEPS_TAC 11;
  CBM_LEAF_TAC "m0j" "junk";
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_g";
  CBM_NODE_TAC "c_g" [`p521_cb_fe c_g = p521_comb_mul (p521_cb_fe a_d0) (p521_cb_fe a_d1)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Am";
  CBM_NODE_TAC "c_Am" [`p521_cb_fe c_Am = p521_comb_mul (p521_cb_fe a_eA) (p521_cb_fe a_d1)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FF";
  CBM_NODE_TAC "c_FF" [`p521_cb_fe c_FF = p521_comb_sqr (p521_cb_fe c_g)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Bm";
  CBM_NODE_TAC "c_Bm" [`p521_cb_fe c_Bm = p521_comb_mul (p521_cb_fe a_eB) (p521_cb_fe a_d0)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Aw";
  CBM_NODE_TAC "c_Aw" [`p521_cb_fe c_Aw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe a_sA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bw";
  CBM_NODE_TAC "c_Bw" [`p521_cb_fe c_Bw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe a_sB)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 5040)` "c_Aw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Aw";
  CBM_LEAF_TAC "m" "c_XA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am)) = p521_comb_sqr (p521_cb_fe c_Am)`;
  CBM_NODE_TAC "c_XA" [`p521_cb_fe c_XA = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am))) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 5120)` "c_Bw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Bw";
  CBM_LEAF_TAC "m" "c_XB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm)) = p521_comb_sqr (p521_cb_fe c_Bm)`;
  CBM_NODE_TAC "c_XB" [`p521_cb_fe c_XB = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm))) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_At";
  CBM_NODE_TAC "c_At" [`p521_cb_fe c_At = p521_comb_dsub (p521_cb_fe c_XA) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FFF";
  CBM_NODE_TAC "c_FFF" [`p521_cb_fe c_FFF = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe c_g)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Bt";
  CBM_NODE_TAC "c_Bt" [`p521_cb_fe c_Bt = p521_comb_dsub (p521_cb_fe c_XB) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sR" "c_H";
  CBM_NODE_TAC "c_sR" [`p521_cb_fe c_sR = p521_comb_add (p521_cb_fe c_XA) (p521_cb_fe c_XB)`];
  CBM_NODE_TAC "c_H" [`p521_cb_fe c_H = p521_comb_sub (p521_cb_fe c_XA) (p521_cb_fe c_XB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_dd";
  CBM_NODE_TAC "c_dd" [`p521_cb_fe c_dd = p521_comb_mul (p521_cb_fe b_d0) (p521_cb_fe b_d1)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_An2";
  CBM_NODE_TAC "c_An2" [`p521_cb_fe c_An2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe a_rA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bn2";
  CBM_NODE_TAC "c_Bn2" [`p521_cb_fe c_Bn2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe a_rB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_k";
  CBM_NODE_TAC "c_k" [`p521_cb_fe c_k = p521_comb_mul (p521_cb_fe c_H) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 5040)` "c_An2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_An2";
  CBM_LEAF_TAC "m" "c_NA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)) = p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)`;
  CBM_NODE_TAC "c_NA" [`p521_cb_fe c_NA = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At))) (p521_cb_fe c_An2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 5120)` "c_Bn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Bn2";
  CBM_LEAF_TAC "m" "c_NB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)) = p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)`;
  CBM_NODE_TAC "c_NB" [`p521_cb_fe c_NB = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt))) (p521_cb_fe c_Bn2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_kk";
  CBM_NODE_TAC "c_kk" [`p521_cb_fe c_kk = p521_comb_sqr (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rR" "c_eR";
  CBM_NODE_TAC "c_rR" [`p521_cb_fe c_rR = p521_comb_add (p521_cb_fe c_NA) (p521_cb_fe c_NB)`];
  CBM_NODE_TAC "c_eR" [`p521_cb_fe c_eR = p521_comb_sub (p521_cb_fe c_NA) (p521_cb_fe c_NB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_gH";
  CBM_NODE_TAC "c_gH" [`p521_cb_fe c_gH = p521_comb_mul (p521_cb_fe c_g) (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_q";
  CBM_NODE_TAC "c_q" [`p521_cb_fe c_q = p521_comb_quad (p521_cb_fe c_kk)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Rm";
  CBM_NODE_TAC "c_Rm" [`p521_cb_fe c_Rm = p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 false "c_Z";
  CBM_NODE_TAC "c_Z" [`p521_cb_fe c_Z = p521_comb_dbl (p521_cb_fe c_gH)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rw";
  CBM_NODE_TAC "c_Rw" [`p521_cb_fe c_Rw = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_sR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_qk";
  CBM_NODE_TAC "c_qk" [`p521_cb_fe c_qk = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Rw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Rw";
  CBM_LEAF_TAC "m" "c_XR";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm)) = p521_comb_sqr (p521_cb_fe c_Rm)`;
  CBM_NODE_TAC "c_XR" [`p521_cb_fe c_XR = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm))) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L0n";
  CBM_NODE_TAC "c_L0n" [`p521_cb_fe c_L0n = p521_comb_mul (p521_cb_fe b_d1) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Rt";
  CBM_NODE_TAC "c_Rt" [`p521_cb_fe c_Rt = p521_comb_dsub (p521_cb_fe c_XR) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rn2";
  CBM_NODE_TAC "c_Rn2" [`p521_cb_fe c_Rn2 = p521_comb_mul (p521_cb_fe c_qk) (p521_cb_fe c_rR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L1n";
  CBM_NODE_TAC "c_L1n" [`p521_cb_fe c_L1n = p521_comb_mul (p521_cb_fe b_d0) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Fn";
  CBM_NODE_TAC "c_Fn" [`p521_cb_fe c_Fn = p521_comb_mul (p521_cb_fe b_d0) (p521_cb_fe c_L0n)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Rn2";
  CBM_STEPS_TAC 4];;
let cbm_seg_begin_virtual = [
  `p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)) = p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)`;
  `p521_cb_id (p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)) = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)`];;
let cbm_seg_begin_wit = [`c_XR:num`; `c_Rm:num`; `c_Rt:num`; `c_Rn2:num`; `c_Fn:num`; `c_L0n:num`; `c_L1n:num`];;

(* The begin segment theorem.                                               *)

let cbm_begin_args = [`ux0:int`; `uy0:int`; `ux1:int`; `uy1:int`; `ux2:int`;
  `uy2:int`; `ux3:int`; `uy3:int`; `vx0:int`; `vx1:int`; `vx2:int`; `vx3:int`];;

let P521_CBM_BEGIN = prove
 (cbm_begin_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC P521_HYB_CARRIED_0 THEN CBM_INIT_TAC 0 0 None THEN
  EVERY cbm_seg_begin THEN
  CBM_FINAL_TAC p521_comb_begin cbm_begin_args cbm_seg_begin_virtual []
    cbm_seg_begin_wit []);;

(* The column-loop body (parity p): from the loop head (region 0x17c0) to   *)
(* the b.ne (region 0x1d18). p = 0: X2 = sp2 + 368, current area B (7360),  *)
(* other area A (6144); p = 1: X2 = sp2 + 1392, current A, other B.         *)

let cbm_body_vars = "pc sp2 bp (n:int64) i_xr i_rm i_rt i_pe i_fn i_l0 i_l1 i_sA i_sB i_rA i_eA i_rB i_eB e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3";;

let cbm_area6 base pre = cbm_and
 [cbm_slot80 base (pre ^ "sA"); cbm_slot80 (base + 448) (pre ^ "sB");
  cbm_slot80 (base + 896) (pre ^ "rA"); cbm_slot80 (base + 976) (pre ^ "eA");
  cbm_slot80 (base + 1056) (pre ^ "rB"); cbm_slot80 (base + 1136) (pre ^ "eB")];;

let cbm_entries = cbm_and (map (fun k ->
  if k = 0 then "read (memory :> bytes(bp,80)) s = e_0" else
  Printf.sprintf "read (memory :> bytes(word_add bp (word %d),80)) s = e_%d" (80*k) k)
  (0--7));;

let cbm_body_goal p =
  let cur = if p = 0 then 7360 else 6144 and oth = if p = 0 then 6144 else 7360 in
  let x2 k = if k = 0 then "word_add sp2 (word 368)" else "word_add sp2 (word 1392)" in
  parse_term ("
 !" ^ cbm_body_vars ^ ".
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (bp,640) (sp2,8576) /\\
   " ^ cbm_carried_s ["i_xr";"i_rm";"i_rt";"i_pe";"i_fn";"i_l0";"i_l1";
                    "i_sA";"i_sB";"i_rA";"i_eA";"i_rB";"i_eB";
                    "e_0";"e_1";"e_2";"e_3";"e_4";"e_5";"e_6";"e_7"] ^ " /\\
   p521_cb_fe i_sA = p521_comb_add ux0 ux1 /\\ p521_cb_fe i_sB = p521_comb_add ux2 ux3 /\\
   p521_cb_fe i_rA = p521_comb_add uy0 uy1 /\\ p521_cb_fe i_eA = p521_comb_sub uy0 uy1 /\\
   p521_cb_fe i_rB = p521_comb_add uy2 uy3 /\\ p521_cb_fe i_eB = p521_comb_sub uy2 uy3
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x17c0) /\\ read SP s = sp2 /\\
         read X2 s = " ^ x2 p ^ " /\\ read X24 s = bp /\\
         read X25 s = word_add sp2 (word " ^ string_of_int cur ^ ") /\\
         read X26 s = n /\\ read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word " ^ string_of_int oth ^ ") /\\
         " ^ cbm_consts_pre ^ " /\\
         " ^ cbm_frame_pre ^ " /\\
         " ^ cbm_state_facts p ("i_xr","i_rm","i_rt","i_pe","i_fn","i_l0","i_l1") ^ " /\\
         " ^ cbm_area6 cur "i_" ^ " /\\
         " ^ cbm_entries ^ ")
    (\\s. read PC s = word (pc + 0x1d18) /\\
         read X2 s = " ^ x2 (1 - p) ^ " /\\
         read X24 s = word_add bp (word 640) /\\
         read X25 s = word_add sp2 (word " ^ string_of_int oth ^ ") /\\
         read X26 s = word_sub n (word 1) /\\
         read ZF s = (val (word_sub n (word 1)) = 0) /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word " ^ string_of_int cur ^ ") /\\
         ?xr rm rt pe fn l0 l1 n_sA n_sB n_rA n_eA n_rB n_eB.
           " ^ cbm_state_facts (1 - p) ("xr","rm","rt","pe","fn","l0","l1") ^ " /\\
           " ^ cbm_area6 oth "n_" ^ " /\\
           " ^ cbm_carried_s ["xr";"rm";"rt";"pe";"fn";"l0";"l1";
                            "n_sA";"n_sB";"n_rA";"n_eA";"n_rB";"n_eB"] ^ " /\\
           p521_comb_col (p521_cb_fe i_xr)
             (p521_comb_add (p521_comb_mul (p521_cb_fe i_rm) (p521_cb_fe i_rt)) (p521_cb_fe i_pe))
             (p521_cb_fe i_fn) (p521_cb_fe i_l0) (p521_cb_fe i_l1)
             ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3
             (p521_cb_fe e_0) (p521_cb_fe e_2) (p521_cb_fe e_4) (p521_cb_fe e_6) =
           " ^ cbm_state_value ("xr","rm","rt","pe","fn","l0","l1") ^ " /\\
           p521_cb_fe n_sA = p521_comb_add (p521_cb_fe e_0) (p521_cb_fe e_2) /\\
           p521_cb_fe n_sB = p521_comb_add (p521_cb_fe e_4) (p521_cb_fe e_6) /\\
           p521_cb_fe n_rA = p521_comb_add (p521_cb_fe e_1) (p521_cb_fe e_3) /\\
           p521_cb_fe n_eA = p521_comb_sub (p521_cb_fe e_1) (p521_cb_fe e_3) /\\
           p521_cb_fe n_rB = p521_comb_add (p521_cb_fe e_5) (p521_cb_fe e_7) /\\
           p521_cb_fe n_eB = p521_comb_sub (p521_cb_fe e_5) (p521_cb_fe e_7))
    (" ^ cbm_regs_mc ^ " ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ ";
                memory :> bytes(word_add sp2 (word " ^ string_of_int oth ^ "),1216);
                memory :> bytes(word_add sp2 (word 808),8)])");;

let cbm_col_args = [`p521_cb_fe i_xr`; `p521_cb_fe c_nS`; `p521_cb_fe i_fn`;
  `p521_cb_fe i_l0`; `p521_cb_fe i_l1`; `ux0:int`; `uy0:int`; `ux1:int`;
  `uy1:int`; `ux2:int`; `uy2:int`; `ux3:int`; `uy3:int`; `p521_cb_fe e_0`;
  `p521_cb_fe e_2`; `p521_cb_fe e_4`; `p521_cb_fe e_6`];;

let cbm_body_nvars = [`n_sA:num`; `n_sB:num`; `n_rA:num`; `n_eA:num`;
                      `n_rB:num`; `n_eB:num`];;

(* segment body0: 64 calls, 234 actions *)
(* final memory: *)
(*   bp+0 R e_0 *)
(*   bp+80 R e_1 *)
(*   bp+160 R e_2 *)
(*   bp+240 R e_3 *)
(*   bp+320 R e_4 *)
(*   bp+400 R e_5 *)
(*   bp+480 R e_6 *)
(*   bp+560 R e_7 *)
(*   sp2+720 R 0 *)
(*   sp2+2304 R c_XR *)
(*   sp2+2384 R c_nS *)
(*   sp2+2464 L c_Fn *)
(*   sp2+2832 L c_L0n *)
(*   sp2+3200 L c_L1n *)
(*   sp2+3568 R c_Rn2 *)
(*   sp2+3648 R c_Rt *)
(*   sp2+3728 R c_rR *)
(*   sp2+3808 L c_qk *)
(*   sp2+4496 L c_k *)
(*   sp2+4864 L c_Rm *)
(*   sp2+5232 L c_Z *)
(*   sp2+5728 L c_dd *)
(*   sp2+6144 R n_sA *)
(*   sp2+6224 L c_d2 *)
(*   sp2+6592 R n_sB *)
(*   sp2+6672 R c_d3 *)
(*   sp2+7040 R n_rA *)
(*   sp2+7120 R n_eA *)
(*   sp2+7200 R n_rB *)
(*   sp2+7280 R n_eB *)
(*   sp2+7360 R i_sA *)
(*   sp2+7808 R i_sB *)
(*   sp2+8256 R i_rA *)
(*   sp2+8336 R i_eA *)
(*   sp2+8416 R i_rB *)
(*   sp2+8496 R i_eB *)
(* final pending: (c_Rm[Rm], c_Rt[Rt]), parity 1 *)
(* final q: q0=('w', c_Rn2[Rn2], 0) q1=('w', c_Rn2[Rn2], 1) q2=('w', c_Rn2[Rn2], 2) q3=('w', c_Rn2[Rn2], 3) q4=('w', c_Rn2[Rn2], 4) *)
(* chain col bindings not computed: ['Rn1', 'NR'] *)
let cbm_seg_body0 = [
  CBM_STEPS_TAC 8;
  CBM_LEAF_TAC "m" "c_nS";
  CBM_NODE_TAC "c_nS" [`p521_cb_fe c_nS = p521_comb_add (p521_comb_mul (p521_cb_fe i_rm) (p521_cb_fe i_rt)) (p521_cb_fe i_pe)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FF";
  CBM_NODE_TAC "c_FF" [`p521_cb_fe c_FF = p521_comb_sqr (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_sA" "c_d2";
  CBM_NODE_TAC "n_sA" [`p521_cb_fe n_sA = p521_comb_add (p521_cb_fe e_0) (p521_cb_fe e_2)`];
  CBM_NODE_TAC "c_d2" [`p521_cb_fe c_d2 = p521_comb_sub (p521_cb_fe e_0) (p521_cb_fe e_2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Am";
  CBM_NODE_TAC "c_Am" [`p521_cb_fe c_Am = p521_comb_mul (p521_cb_fe i_eA) (p521_cb_fe i_l0)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Bm";
  CBM_NODE_TAC "c_Bm" [`p521_cb_fe c_Bm = p521_comb_mul (p521_cb_fe i_eB) (p521_cb_fe i_l1)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_sB" "c_d3";
  CBM_NODE_TAC "n_sB" [`p521_cb_fe n_sB = p521_comb_add (p521_cb_fe e_4) (p521_cb_fe e_6)`];
  CBM_NODE_TAC "c_d3" [`p521_cb_fe c_d3 = p521_comb_sub (p521_cb_fe e_4) (p521_cb_fe e_6)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Aw";
  CBM_NODE_TAC "c_Aw" [`p521_cb_fe c_Aw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sA)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_rA" "n_eA";
  CBM_NODE_TAC "n_rA" [`p521_cb_fe n_rA = p521_comb_add (p521_cb_fe e_1) (p521_cb_fe e_3)`];
  CBM_NODE_TAC "n_eA" [`p521_cb_fe n_eA = p521_comb_sub (p521_cb_fe e_1) (p521_cb_fe e_3)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bw";
  CBM_NODE_TAC "c_Bw" [`p521_cb_fe c_Bw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sB)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_rB" "n_eB";
  CBM_NODE_TAC "n_rB" [`p521_cb_fe n_rB = p521_comb_add (p521_cb_fe e_5) (p521_cb_fe e_7)`];
  CBM_NODE_TAC "n_eB" [`p521_cb_fe n_eB = p521_comb_sub (p521_cb_fe e_5) (p521_cb_fe e_7)`];
  CBM_STEPS_TAC 2;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4672)` "c_Aw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Aw";
  CBM_LEAF_TAC "m" "c_XA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am)) = p521_comb_sqr (p521_cb_fe c_Am)`;
  CBM_NODE_TAC "c_XA" [`p521_cb_fe c_XA = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am))) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_Bw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Bw";
  CBM_LEAF_TAC "m" "c_XB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm)) = p521_comb_sqr (p521_cb_fe c_Bm)`;
  CBM_NODE_TAC "c_XB" [`p521_cb_fe c_XB = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm))) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_At";
  CBM_NODE_TAC "c_At" [`p521_cb_fe c_At = p521_comb_dsub (p521_cb_fe c_XA) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sU" "c_h0";
  CBM_NODE_TAC "c_sU" [`p521_cb_fe c_sU = p521_comb_add (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h0" [`p521_cb_fe c_h0 = p521_comb_sub (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FFF";
  CBM_NODE_TAC "c_FFF" [`p521_cb_fe c_FFF = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Bt";
  CBM_NODE_TAC "c_Bt" [`p521_cb_fe c_Bt = p521_comb_dsub (p521_cb_fe c_XB) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sV" "c_h1";
  CBM_NODE_TAC "c_sV" [`p521_cb_fe c_sV = p521_comb_add (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h1" [`p521_cb_fe c_h1 = p521_comb_sub (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_dd";
  CBM_NODE_TAC "c_dd" [`p521_cb_fe c_dd = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_d3)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_An2";
  CBM_NODE_TAC "c_An2" [`p521_cb_fe c_An2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bn2";
  CBM_NODE_TAC "c_Bn2" [`p521_cb_fe c_Bn2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_e";
  CBM_NODE_TAC "c_e" [`p521_cb_fe c_e = p521_comb_mul (p521_cb_fe c_h0) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_An2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_An2";
  CBM_LEAF_TAC "m" "c_NA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)) = p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)`;
  CBM_NODE_TAC "c_NA" [`p521_cb_fe c_NA = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At))) (p521_cb_fe c_An2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4832)` "c_Bn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Bn2";
  CBM_LEAF_TAC "m" "c_NB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)) = p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)`;
  CBM_NODE_TAC "c_NB" [`p521_cb_fe c_NB = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt))) (p521_cb_fe c_Bn2)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rU" "c_eU";
  CBM_NODE_TAC "c_rU" [`p521_cb_fe c_rU = p521_comb_add (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eU" [`p521_cb_fe c_eU = p521_comb_sub (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_ee";
  CBM_NODE_TAC "c_ee" [`p521_cb_fe c_ee = p521_comb_sqr (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rV" "c_eV";
  CBM_NODE_TAC "c_rV" [`p521_cb_fe c_rV = p521_comb_add (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eV" [`p521_cb_fe c_eV = p521_comb_sub (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Um";
  CBM_NODE_TAC "c_Um" [`p521_cb_fe c_Um = p521_comb_mul (p521_cb_fe c_eU) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_W";
  CBM_NODE_TAC "c_W" [`p521_cb_fe c_W = p521_comb_quad (p521_cb_fe c_ee)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Vm";
  CBM_NODE_TAC "c_Vm" [`p521_cb_fe c_Vm = p521_comb_mul (p521_cb_fe c_eV) (p521_cb_fe c_h0)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Uw";
  CBM_NODE_TAC "c_Uw" [`p521_cb_fe c_Uw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vw";
  CBM_NODE_TAC "c_Vw" [`p521_cb_fe c_Vw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sV)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Uw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Uw";
  CBM_LEAF_TAC "m" "c_XU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um)) = p521_comb_sqr (p521_cb_fe c_Um)`;
  CBM_NODE_TAC "c_XU" [`p521_cb_fe c_XU = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um))) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Vw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Vw";
  CBM_LEAF_TAC "m" "c_XV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm)) = p521_comb_sqr (p521_cb_fe c_Vm)`;
  CBM_NODE_TAC "c_XV" [`p521_cb_fe c_XV = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm))) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Ut";
  CBM_NODE_TAC "c_Ut" [`p521_cb_fe c_Ut = p521_comb_dsub (p521_cb_fe c_XU) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_We";
  CBM_NODE_TAC "c_We" [`p521_cb_fe c_We = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Vt";
  CBM_NODE_TAC "c_Vt" [`p521_cb_fe c_Vt = p521_comb_dsub (p521_cb_fe c_XV) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sR" "c_H";
  CBM_NODE_TAC "c_sR" [`p521_cb_fe c_sR = p521_comb_add (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_NODE_TAC "c_H" [`p521_cb_fe c_H = p521_comb_sub (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Fe";
  CBM_NODE_TAC "c_Fe" [`p521_cb_fe c_Fe = p521_comb_mul (p521_cb_fe i_fn) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Un2";
  CBM_NODE_TAC "c_Un2" [`p521_cb_fe c_Un2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vn2";
  CBM_NODE_TAC "c_Vn2" [`p521_cb_fe c_Vn2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rV)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_k";
  CBM_NODE_TAC "c_k" [`p521_cb_fe c_k = p521_comb_mul (p521_cb_fe c_H) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3808)` "c_Un2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Un2";
  CBM_LEAF_TAC "m" "c_NU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)) = p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)`;
  CBM_NODE_TAC "c_NU" [`p521_cb_fe c_NU = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut))) (p521_cb_fe c_Un2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3888)` "c_Vn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Vn2";
  CBM_LEAF_TAC "m" "c_NV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)) = p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)`;
  CBM_NODE_TAC "c_NV" [`p521_cb_fe c_NV = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt))) (p521_cb_fe c_Vn2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_kk";
  CBM_NODE_TAC "c_kk" [`p521_cb_fe c_kk = p521_comb_sqr (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rR" "c_eR";
  CBM_NODE_TAC "c_rR" [`p521_cb_fe c_rR = p521_comb_add (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_NODE_TAC "c_eR" [`p521_cb_fe c_eR = p521_comb_sub (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_FeH";
  CBM_NODE_TAC "c_FeH" [`p521_cb_fe c_FeH = p521_comb_mul (p521_cb_fe c_Fe) (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_q";
  CBM_NODE_TAC "c_q" [`p521_cb_fe c_q = p521_comb_quad (p521_cb_fe c_kk)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Rm";
  CBM_NODE_TAC "c_Rm" [`p521_cb_fe c_Rm = p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_Z";
  CBM_NODE_TAC "c_Z" [`p521_cb_fe c_Z = p521_comb_quad (p521_cb_fe c_FeH)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rw";
  CBM_NODE_TAC "c_Rw" [`p521_cb_fe c_Rw = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_sR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_qk";
  CBM_NODE_TAC "c_qk" [`p521_cb_fe c_qk = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Rw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Rw";
  CBM_LEAF_TAC "m" "c_XR";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm)) = p521_comb_sqr (p521_cb_fe c_Rm)`;
  CBM_NODE_TAC "c_XR" [`p521_cb_fe c_XR = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm))) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L0n";
  CBM_NODE_TAC "c_L0n" [`p521_cb_fe c_L0n = p521_comb_mul (p521_cb_fe c_d3) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Rt";
  CBM_NODE_TAC "c_Rt" [`p521_cb_fe c_Rt = p521_comb_dsub (p521_cb_fe c_XR) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rn2";
  CBM_NODE_TAC "c_Rn2" [`p521_cb_fe c_Rn2 = p521_comb_mul (p521_cb_fe c_qk) (p521_cb_fe c_rR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L1n";
  CBM_NODE_TAC "c_L1n" [`p521_cb_fe c_L1n = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Fn";
  CBM_NODE_TAC "c_Fn" [`p521_cb_fe c_Fn = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_L0n)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Rn2";
  CBM_STEPS_TAC 5];;
let cbm_seg_body0_virtual = [
  `p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)) = p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)`;
  `p521_cb_id (p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)) = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)`];;
let cbm_seg_body0_wit = [`c_XR:num`; `c_Rm:num`; `c_Rt:num`; `c_Rn2:num`; `c_Fn:num`; `c_L0n:num`; `c_L1n:num`];;

(* segment body1: 64 calls, 234 actions *)
(* final memory: *)
(*   bp+0 R e_0 *)
(*   bp+80 R e_1 *)
(*   bp+160 R e_2 *)
(*   bp+240 R e_3 *)
(*   bp+320 R e_4 *)
(*   bp+400 R e_5 *)
(*   bp+480 R e_6 *)
(*   bp+560 R e_7 *)
(*   sp2+720 R 0 *)
(*   sp2+2304 R c_XR *)
(*   sp2+2384 R c_nS *)
(*   sp2+2464 L c_Fn *)
(*   sp2+2832 L c_L0n *)
(*   sp2+3200 L c_L1n *)
(*   sp2+3568 R c_Rn2 *)
(*   sp2+3648 R c_Rt *)
(*   sp2+3728 R c_rR *)
(*   sp2+3808 L c_qk *)
(*   sp2+4496 L c_k *)
(*   sp2+4864 L c_Rm *)
(*   sp2+5232 L c_Z *)
(*   sp2+5728 L c_dd *)
(*   sp2+6144 R i_sA *)
(*   sp2+6592 R i_sB *)
(*   sp2+7040 R i_rA *)
(*   sp2+7120 R i_eA *)
(*   sp2+7200 R i_rB *)
(*   sp2+7280 R i_eB *)
(*   sp2+7360 R n_sA *)
(*   sp2+7440 L c_d2 *)
(*   sp2+7808 R n_sB *)
(*   sp2+7888 R c_d3 *)
(*   sp2+8256 R n_rA *)
(*   sp2+8336 R n_eA *)
(*   sp2+8416 R n_rB *)
(*   sp2+8496 R n_eB *)
(* final pending: (c_Rm[Rm], c_Rt[Rt]), parity 0 *)
(* final q: q0=('w', c_Rn2[Rn2], 0) q1=('w', c_Rn2[Rn2], 1) q2=('w', c_Rn2[Rn2], 2) q3=('w', c_Rn2[Rn2], 3) q4=('w', c_Rn2[Rn2], 4) *)
(* chain col bindings not computed: ['Rn1', 'NR'] *)
let cbm_seg_body1 = [
  CBM_STEPS_TAC 8;
  CBM_LEAF_TAC "m" "c_nS";
  CBM_NODE_TAC "c_nS" [`p521_cb_fe c_nS = p521_comb_add (p521_comb_mul (p521_cb_fe i_rm) (p521_cb_fe i_rt)) (p521_cb_fe i_pe)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FF";
  CBM_NODE_TAC "c_FF" [`p521_cb_fe c_FF = p521_comb_sqr (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_sA" "c_d2";
  CBM_NODE_TAC "n_sA" [`p521_cb_fe n_sA = p521_comb_add (p521_cb_fe e_0) (p521_cb_fe e_2)`];
  CBM_NODE_TAC "c_d2" [`p521_cb_fe c_d2 = p521_comb_sub (p521_cb_fe e_0) (p521_cb_fe e_2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Am";
  CBM_NODE_TAC "c_Am" [`p521_cb_fe c_Am = p521_comb_mul (p521_cb_fe i_eA) (p521_cb_fe i_l0)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Bm";
  CBM_NODE_TAC "c_Bm" [`p521_cb_fe c_Bm = p521_comb_mul (p521_cb_fe i_eB) (p521_cb_fe i_l1)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_sB" "c_d3";
  CBM_NODE_TAC "n_sB" [`p521_cb_fe n_sB = p521_comb_add (p521_cb_fe e_4) (p521_cb_fe e_6)`];
  CBM_NODE_TAC "c_d3" [`p521_cb_fe c_d3 = p521_comb_sub (p521_cb_fe e_4) (p521_cb_fe e_6)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Aw";
  CBM_NODE_TAC "c_Aw" [`p521_cb_fe c_Aw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sA)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_rA" "n_eA";
  CBM_NODE_TAC "n_rA" [`p521_cb_fe n_rA = p521_comb_add (p521_cb_fe e_1) (p521_cb_fe e_3)`];
  CBM_NODE_TAC "n_eA" [`p521_cb_fe n_eA = p521_comb_sub (p521_cb_fe e_1) (p521_cb_fe e_3)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bw";
  CBM_NODE_TAC "c_Bw" [`p521_cb_fe c_Bw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sB)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "n_rB" "n_eB";
  CBM_NODE_TAC "n_rB" [`p521_cb_fe n_rB = p521_comb_add (p521_cb_fe e_5) (p521_cb_fe e_7)`];
  CBM_NODE_TAC "n_eB" [`p521_cb_fe n_eB = p521_comb_sub (p521_cb_fe e_5) (p521_cb_fe e_7)`];
  CBM_STEPS_TAC 2;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4672)` "c_Aw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Aw";
  CBM_LEAF_TAC "m" "c_XA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am)) = p521_comb_sqr (p521_cb_fe c_Am)`;
  CBM_NODE_TAC "c_XA" [`p521_cb_fe c_XA = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am))) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_Bw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Bw";
  CBM_LEAF_TAC "m" "c_XB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm)) = p521_comb_sqr (p521_cb_fe c_Bm)`;
  CBM_NODE_TAC "c_XB" [`p521_cb_fe c_XB = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm))) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_At";
  CBM_NODE_TAC "c_At" [`p521_cb_fe c_At = p521_comb_dsub (p521_cb_fe c_XA) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sU" "c_h0";
  CBM_NODE_TAC "c_sU" [`p521_cb_fe c_sU = p521_comb_add (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h0" [`p521_cb_fe c_h0 = p521_comb_sub (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FFF";
  CBM_NODE_TAC "c_FFF" [`p521_cb_fe c_FFF = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Bt";
  CBM_NODE_TAC "c_Bt" [`p521_cb_fe c_Bt = p521_comb_dsub (p521_cb_fe c_XB) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sV" "c_h1";
  CBM_NODE_TAC "c_sV" [`p521_cb_fe c_sV = p521_comb_add (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h1" [`p521_cb_fe c_h1 = p521_comb_sub (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_dd";
  CBM_NODE_TAC "c_dd" [`p521_cb_fe c_dd = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_d3)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_An2";
  CBM_NODE_TAC "c_An2" [`p521_cb_fe c_An2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bn2";
  CBM_NODE_TAC "c_Bn2" [`p521_cb_fe c_Bn2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_e";
  CBM_NODE_TAC "c_e" [`p521_cb_fe c_e = p521_comb_mul (p521_cb_fe c_h0) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_An2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_An2";
  CBM_LEAF_TAC "m" "c_NA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)) = p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)`;
  CBM_NODE_TAC "c_NA" [`p521_cb_fe c_NA = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At))) (p521_cb_fe c_An2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4832)` "c_Bn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Bn2";
  CBM_LEAF_TAC "m" "c_NB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)) = p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)`;
  CBM_NODE_TAC "c_NB" [`p521_cb_fe c_NB = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt))) (p521_cb_fe c_Bn2)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rU" "c_eU";
  CBM_NODE_TAC "c_rU" [`p521_cb_fe c_rU = p521_comb_add (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eU" [`p521_cb_fe c_eU = p521_comb_sub (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_ee";
  CBM_NODE_TAC "c_ee" [`p521_cb_fe c_ee = p521_comb_sqr (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rV" "c_eV";
  CBM_NODE_TAC "c_rV" [`p521_cb_fe c_rV = p521_comb_add (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eV" [`p521_cb_fe c_eV = p521_comb_sub (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Um";
  CBM_NODE_TAC "c_Um" [`p521_cb_fe c_Um = p521_comb_mul (p521_cb_fe c_eU) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_W";
  CBM_NODE_TAC "c_W" [`p521_cb_fe c_W = p521_comb_quad (p521_cb_fe c_ee)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Vm";
  CBM_NODE_TAC "c_Vm" [`p521_cb_fe c_Vm = p521_comb_mul (p521_cb_fe c_eV) (p521_cb_fe c_h0)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Uw";
  CBM_NODE_TAC "c_Uw" [`p521_cb_fe c_Uw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vw";
  CBM_NODE_TAC "c_Vw" [`p521_cb_fe c_Vw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sV)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Uw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Uw";
  CBM_LEAF_TAC "m" "c_XU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um)) = p521_comb_sqr (p521_cb_fe c_Um)`;
  CBM_NODE_TAC "c_XU" [`p521_cb_fe c_XU = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um))) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Vw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Vw";
  CBM_LEAF_TAC "m" "c_XV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm)) = p521_comb_sqr (p521_cb_fe c_Vm)`;
  CBM_NODE_TAC "c_XV" [`p521_cb_fe c_XV = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm))) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Ut";
  CBM_NODE_TAC "c_Ut" [`p521_cb_fe c_Ut = p521_comb_dsub (p521_cb_fe c_XU) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_We";
  CBM_NODE_TAC "c_We" [`p521_cb_fe c_We = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Vt";
  CBM_NODE_TAC "c_Vt" [`p521_cb_fe c_Vt = p521_comb_dsub (p521_cb_fe c_XV) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sR" "c_H";
  CBM_NODE_TAC "c_sR" [`p521_cb_fe c_sR = p521_comb_add (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_NODE_TAC "c_H" [`p521_cb_fe c_H = p521_comb_sub (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Fe";
  CBM_NODE_TAC "c_Fe" [`p521_cb_fe c_Fe = p521_comb_mul (p521_cb_fe i_fn) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Un2";
  CBM_NODE_TAC "c_Un2" [`p521_cb_fe c_Un2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vn2";
  CBM_NODE_TAC "c_Vn2" [`p521_cb_fe c_Vn2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rV)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_k";
  CBM_NODE_TAC "c_k" [`p521_cb_fe c_k = p521_comb_mul (p521_cb_fe c_H) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3808)` "c_Un2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Un2";
  CBM_LEAF_TAC "m" "c_NU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)) = p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)`;
  CBM_NODE_TAC "c_NU" [`p521_cb_fe c_NU = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut))) (p521_cb_fe c_Un2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3888)` "c_Vn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Vn2";
  CBM_LEAF_TAC "m" "c_NV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)) = p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)`;
  CBM_NODE_TAC "c_NV" [`p521_cb_fe c_NV = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt))) (p521_cb_fe c_Vn2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_kk";
  CBM_NODE_TAC "c_kk" [`p521_cb_fe c_kk = p521_comb_sqr (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rR" "c_eR";
  CBM_NODE_TAC "c_rR" [`p521_cb_fe c_rR = p521_comb_add (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_NODE_TAC "c_eR" [`p521_cb_fe c_eR = p521_comb_sub (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_FeH";
  CBM_NODE_TAC "c_FeH" [`p521_cb_fe c_FeH = p521_comb_mul (p521_cb_fe c_Fe) (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_q";
  CBM_NODE_TAC "c_q" [`p521_cb_fe c_q = p521_comb_quad (p521_cb_fe c_kk)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Rm";
  CBM_NODE_TAC "c_Rm" [`p521_cb_fe c_Rm = p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_dd)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_Z";
  CBM_NODE_TAC "c_Z" [`p521_cb_fe c_Z = p521_comb_quad (p521_cb_fe c_FeH)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rw";
  CBM_NODE_TAC "c_Rw" [`p521_cb_fe c_Rw = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_sR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_qk";
  CBM_NODE_TAC "c_qk" [`p521_cb_fe c_qk = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_k)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Rw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Rw";
  CBM_LEAF_TAC "m" "c_XR";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm)) = p521_comb_sqr (p521_cb_fe c_Rm)`;
  CBM_NODE_TAC "c_XR" [`p521_cb_fe c_XR = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Rm))) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L0n";
  CBM_NODE_TAC "c_L0n" [`p521_cb_fe c_L0n = p521_comb_mul (p521_cb_fe c_d3) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Rt";
  CBM_NODE_TAC "c_Rt" [`p521_cb_fe c_Rt = p521_comb_dsub (p521_cb_fe c_XR) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rn2";
  CBM_NODE_TAC "c_Rn2" [`p521_cb_fe c_Rn2 = p521_comb_mul (p521_cb_fe c_qk) (p521_cb_fe c_rR)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_L1n";
  CBM_NODE_TAC "c_L1n" [`p521_cb_fe c_L1n = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_Z)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Fn";
  CBM_NODE_TAC "c_Fn" [`p521_cb_fe c_Fn = p521_comb_mul (p521_cb_fe c_d2) (p521_cb_fe c_L0n)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Rn2";
  CBM_STEPS_TAC 5];;
let cbm_seg_body1_virtual = [
  `p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)) = p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt)`;
  `p521_cb_id (p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)) = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Rm) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)`];;
let cbm_seg_body1_wit = [`c_XR:num`; `c_Rm:num`; `c_Rt:num`; `c_Rn2:num`; `c_Fn:num`; `c_L0n:num`; `c_L1n:num`];;

(* The body segment theorems.                                               *)

let CBM_BODY_TAC p acts virt wit : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC P521_HYB_CARRIED_0 THEN
  CBM_LOOP_INIT_TAC p `i_rm:num` `i_rt:num` `i_pe:num` THEN
  EVERY acts THEN
  CBM_FINAL_TAC p521_comb_col cbm_col_args virt [`c_nS:num`]
    (wit @ cbm_body_nvars) cbm_body_nvars;;

let P521_CBM_BODY0 = prove
 (cbm_body_goal 0,
  CBM_BODY_TAC 0 cbm_seg_body0 cbm_seg_body0_virtual cbm_seg_body0_wit);;

let P521_CBM_BODY1 = prove
 (cbm_body_goal 1,
  CBM_BODY_TAC 1 cbm_seg_body1 cbm_seg_body1_virtual cbm_seg_body1_wit);;

(* The last column and the output copy: from region 0x1d1c (the fall-      *)
(* through of the column loop) to region 0x2228 (mov sp, x29).             *)

let cbm_last_vars = "pc sp2 outp i_xr i_rm i_rt i_pe i_fn i_l0 i_l1 i_sA i_sB i_rA i_eA i_rB i_eB ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3";;

let cbm_last_goal = parse_term ("
 !" ^ cbm_last_vars ^ ".
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (outp,240) (sp2,8576) /\\
   nonoverlapping (word pc,8832) (outp,240) /\\
   " ^ cbm_carried_s ["i_xr";"i_rm";"i_rt";"i_pe";"i_fn";"i_l0";"i_l1";
                      "i_sA";"i_sB";"i_rA";"i_eA";"i_rB";"i_eB"] ^ " /\\
   p521_cb_fe i_sA = p521_comb_add ux0 ux1 /\\ p521_cb_fe i_sB = p521_comb_add ux2 ux3 /\\
   p521_cb_fe i_rA = p521_comb_add uy0 uy1 /\\ p521_cb_fe i_eA = p521_comb_sub uy0 uy1 /\\
   p521_cb_fe i_rB = p521_comb_add uy2 uy3 /\\ p521_cb_fe i_eB = p521_comb_sub uy2 uy3
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x1d1c) /\\ read SP s = sp2 /\\
         read X2 s = word_add sp2 (word 368) /\\
         read X25 s = word_add sp2 (word 7360) /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word 6144) /\\
         read (memory :> bytes64(word_add sp2 (word 800))) s = outp /\\
         " ^ cbm_consts_pre ^ " /\\
         " ^ cbm_frame_pre ^ " /\\
         " ^ cbm_state_facts 0 ("i_xr","i_rm","i_rt","i_pe","i_fn","i_l0","i_l1") ^ " /\\
         " ^ cbm_area6 7360 "i_" ^ ")
    (\\s. read PC s = word (pc + 0x2228) /\\
         ?x n z.
           read (memory :> bytes(outp,80)) s = x /\\
           read (memory :> bytes(word_add outp (word 80),80)) s = n /\\
           read (memory :> bytes(word_add outp (word 160),80)) s = z /\\
           p521_hyb_carried x /\\ p521_hyb_carried n /\\ p521_hyb_carried z /\\
           p521_comb_last (p521_cb_fe i_xr)
             (p521_comb_add (p521_comb_mul (p521_cb_fe i_rm) (p521_cb_fe i_rt)) (p521_cb_fe i_pe))
             (p521_cb_fe i_fn) (p521_cb_fe i_l0) (p521_cb_fe i_l1)
             ux0 uy0 ux1 uy1 ux2 uy2 ux3 uy3 =
           (p521_cb_fe x, p521_cb_fe n, p521_cb_fe z))
    (" ^ cbm_regs_mc ^ " ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ ";
                memory :> bytes(outp,240)])");;

let cbm_last_args = [`p521_cb_fe i_xr`; `p521_cb_fe c_nS`; `p521_cb_fe i_fn`;
  `p521_cb_fe i_l0`; `p521_cb_fe i_l1`; `ux0:int`; `uy0:int`; `ux1:int`;
  `uy1:int`; `ux2:int`; `uy2:int`; `ux3:int`; `uy3:int`];;

(* segment last: 55 calls, 204 actions *)
(* final memory: *)
(*   sp2+720 R 0 *)
(*   sp2+2304 R c_XR *)
(*   sp2+2384 R c_NR *)
(*   sp2+2464 L i_fn *)
(*   sp2+2832 L i_l0 *)
(*   sp2+3200 L i_l1 *)
(*   sp2+3568 R c_Rn2 *)
(*   sp2+3648 R c_FeH *)
(*   sp2+3728 R c_Z *)
(*   sp2+3808 R c_rR *)
(*   sp2+3888 R c_Vn2 *)
(*   sp2+3968 R c_HH *)
(*   sp2+4048 R c_NU *)
(*   sp2+4128 L c_eR *)
(*   sp2+4496 L c_qk *)
(*   sp2+4864 L c_Vm *)
(*   sp2+5232 L c_H *)
(*   sp2+7360 R i_sA *)
(*   sp2+7808 R i_sB *)
(*   sp2+8256 R i_rA *)
(*   sp2+8336 R i_eA *)
(*   sp2+8416 R i_rB *)
(*   sp2+8496 R i_eB *)
(* final pending: None, parity 1 *)
(* final q: q0=('w', c_Rn2[Rn2], 0) q1=('w', c_Rn2[Rn2], 1) q2=('w', c_Rn2[Rn2], 2) q3=('w', c_Rn2[Rn2], 3) q4=('w', c_Rn2[Rn2], 4) *)
(* chain last bindings not computed: [] *)
(* 263c: junk GPR part (x0 ('sp2', 1936) x1 ('sp2', 1936)) *)
(* 29c8: junk GPR part (x0 ('sp2', 1936) x1 ('sp2', 1936)) *)
let cbm_seg_last = [
  CBM_STEPS_TAC 7;
  CBM_LEAF_TAC "m" "c_nS";
  CBM_NODE_TAC "c_nS" [`p521_cb_fe c_nS = p521_comb_add (p521_comb_mul (p521_cb_fe i_rm) (p521_cb_fe i_rt)) (p521_cb_fe i_pe)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FF";
  CBM_NODE_TAC "c_FF" [`p521_cb_fe c_FF = p521_comb_sqr (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Am";
  CBM_NODE_TAC "c_Am" [`p521_cb_fe c_Am = p521_comb_mul (p521_cb_fe i_eA) (p521_cb_fe i_l0)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Bm";
  CBM_NODE_TAC "c_Bm" [`p521_cb_fe c_Bm = p521_comb_mul (p521_cb_fe i_eB) (p521_cb_fe i_l1)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Aw";
  CBM_NODE_TAC "c_Aw" [`p521_cb_fe c_Aw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bw";
  CBM_NODE_TAC "c_Bw" [`p521_cb_fe c_Bw = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_sB)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4672)` "c_Aw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Aw";
  CBM_LEAF_TAC "m" "c_XA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am)) = p521_comb_sqr (p521_cb_fe c_Am)`;
  CBM_NODE_TAC "c_XA" [`p521_cb_fe c_XA = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Am))) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_Bw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Bw";
  CBM_LEAF_TAC "m" "c_XB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm)) = p521_comb_sqr (p521_cb_fe c_Bm)`;
  CBM_NODE_TAC "c_XB" [`p521_cb_fe c_XB = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Bm))) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_At";
  CBM_NODE_TAC "c_At" [`p521_cb_fe c_At = p521_comb_dsub (p521_cb_fe c_XA) (p521_cb_fe c_Aw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sU" "c_h0";
  CBM_NODE_TAC "c_sU" [`p521_cb_fe c_sU = p521_comb_add (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h0" [`p521_cb_fe c_h0 = p521_comb_sub (p521_cb_fe c_XA) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_FFF";
  CBM_NODE_TAC "c_FFF" [`p521_cb_fe c_FFF = p521_comb_mul (p521_cb_fe c_FF) (p521_cb_fe i_fn)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Bt";
  CBM_NODE_TAC "c_Bt" [`p521_cb_fe c_Bt = p521_comb_dsub (p521_cb_fe c_XB) (p521_cb_fe c_Bw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sV" "c_h1";
  CBM_NODE_TAC "c_sV" [`p521_cb_fe c_sV = p521_comb_add (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_NODE_TAC "c_h1" [`p521_cb_fe c_h1 = p521_comb_sub (p521_cb_fe c_XB) (p521_cb_fe i_xr)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0j" "junk";
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_An2";
  CBM_NODE_TAC "c_An2" [`p521_cb_fe c_An2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rA)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Bn2";
  CBM_NODE_TAC "c_Bn2" [`p521_cb_fe c_Bn2 = p521_comb_mul (p521_cb_fe c_FFF) (p521_cb_fe i_rB)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_e";
  CBM_NODE_TAC "c_e" [`p521_cb_fe c_e = p521_comb_mul (p521_cb_fe c_h0) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4752)` "c_An2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_An2";
  CBM_LEAF_TAC "m" "c_NA";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)) = p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At)`;
  CBM_NODE_TAC "c_NA" [`p521_cb_fe c_NA = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Am) (p521_cb_fe c_At))) (p521_cb_fe c_An2)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 4832)` "c_Bn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Bn2";
  CBM_LEAF_TAC "m" "c_NB";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)) = p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt)`;
  CBM_NODE_TAC "c_NB" [`p521_cb_fe c_NB = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Bm) (p521_cb_fe c_Bt))) (p521_cb_fe c_Bn2)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rU" "c_eU";
  CBM_NODE_TAC "c_rU" [`p521_cb_fe c_rU = p521_comb_add (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eU" [`p521_cb_fe c_eU = p521_comb_sub (p521_cb_fe c_NA) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_ee";
  CBM_NODE_TAC "c_ee" [`p521_cb_fe c_ee = p521_comb_sqr (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rV" "c_eV";
  CBM_NODE_TAC "c_rV" [`p521_cb_fe c_rV = p521_comb_add (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_NODE_TAC "c_eV" [`p521_cb_fe c_eV = p521_comb_sub (p521_cb_fe c_NB) (p521_cb_fe c_nS)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Um";
  CBM_NODE_TAC "c_Um" [`p521_cb_fe c_Um = p521_comb_mul (p521_cb_fe c_eU) (p521_cb_fe c_h1)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_W";
  CBM_NODE_TAC "c_W" [`p521_cb_fe c_W = p521_comb_quad (p521_cb_fe c_ee)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_Vm";
  CBM_NODE_TAC "c_Vm" [`p521_cb_fe c_Vm = p521_comb_mul (p521_cb_fe c_eV) (p521_cb_fe c_h0)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Uw";
  CBM_NODE_TAC "c_Uw" [`p521_cb_fe c_Uw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vw";
  CBM_NODE_TAC "c_Vw" [`p521_cb_fe c_Vw = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_sV)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Uw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Uw";
  CBM_LEAF_TAC "m" "c_XU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um)) = p521_comb_sqr (p521_cb_fe c_Um)`;
  CBM_NODE_TAC "c_XU" [`p521_cb_fe c_XU = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Um))) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Vw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Vw";
  CBM_LEAF_TAC "m" "c_XV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm)) = p521_comb_sqr (p521_cb_fe c_Vm)`;
  CBM_NODE_TAC "c_XV" [`p521_cb_fe c_XV = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_Vm))) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Ut";
  CBM_NODE_TAC "c_Ut" [`p521_cb_fe c_Ut = p521_comb_dsub (p521_cb_fe c_XU) (p521_cb_fe c_Uw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_We";
  CBM_NODE_TAC "c_We" [`p521_cb_fe c_We = p521_comb_mul (p521_cb_fe c_W) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Vt";
  CBM_NODE_TAC "c_Vt" [`p521_cb_fe c_Vt = p521_comb_dsub (p521_cb_fe c_XV) (p521_cb_fe c_Vw)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_sR" "c_H";
  CBM_NODE_TAC "c_sR" [`p521_cb_fe c_sR = p521_comb_add (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_NODE_TAC "c_H" [`p521_cb_fe c_H = p521_comb_sub (p521_cb_fe c_XU) (p521_cb_fe c_XV)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Fe";
  CBM_NODE_TAC "c_Fe" [`p521_cb_fe c_Fe = p521_comb_mul (p521_cb_fe i_fn) (p521_cb_fe c_e)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Un2";
  CBM_NODE_TAC "c_Un2" [`p521_cb_fe c_Un2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rU)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Vn2";
  CBM_NODE_TAC "c_Vn2" [`p521_cb_fe c_Vn2 = p521_comb_mul (p521_cb_fe c_We) (p521_cb_fe c_rV)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_HH";
  CBM_NODE_TAC "c_HH" [`p521_cb_fe c_HH = p521_comb_sqr (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3808)` "c_Un2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Un2";
  CBM_LEAF_TAC "m" "c_NU";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)) = p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut)`;
  CBM_NODE_TAC "c_NU" [`p521_cb_fe c_NU = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Um) (p521_cb_fe c_Ut))) (p521_cb_fe c_Un2)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_q";
  CBM_NODE_TAC "c_q" [`p521_cb_fe c_q = p521_comb_quad (p521_cb_fe c_HH)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3888)` "c_Vn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Vn2";
  CBM_LEAF_TAC "m" "c_NV";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)) = p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt)`;
  CBM_NODE_TAC "c_NV" [`p521_cb_fe c_NV = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_Vm) (p521_cb_fe c_Vt))) (p521_cb_fe c_Vn2)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rw";
  CBM_NODE_TAC "c_Rw" [`p521_cb_fe c_Rw = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_sR)`];
  CBM_STEPS_TAC 5;
  CBM_LIN_BF_TAC' "c_rR" "c_eR";
  CBM_NODE_TAC "c_rR" [`p521_cb_fe c_rR = p521_comb_add (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_NODE_TAC "c_eR" [`p521_cb_fe c_eR = p521_comb_sub (p521_cb_fe c_NU) (p521_cb_fe c_NV)`];
  CBM_STEPS_TAC 2;
  CBM_LFORM_TAC';
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "mL" "c_qk";
  CBM_NODE_TAC "c_qk" [`p521_cb_fe c_qk = p521_comb_mul (p521_cb_fe c_q) (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3648)` "c_Rw";
  CBM_STEPS_TAC 14;
  CBM_XDONE_TAC "sub" "c_Rw";
  CBM_LEAF_TAC "m" "c_XR";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_sqr (p521_cb_fe c_eR)) = p521_comb_sqr (p521_cb_fe c_eR)`;
  CBM_NODE_TAC "c_XR" [`p521_cb_fe c_XR = p521_comb_sub (p521_cb_id (p521_comb_sqr (p521_cb_fe c_eR))) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_Rn2";
  CBM_NODE_TAC "c_Rn2" [`p521_cb_fe c_Rn2 = p521_comb_mul (p521_cb_fe c_qk) (p521_cb_fe c_rR)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 1 true "c_Rt";
  CBM_NODE_TAC "c_Rt" [`p521_cb_fe c_Rt = p521_comb_dsub (p521_cb_fe c_XR) (p521_cb_fe c_Rw)`];
  CBM_STEPS_TAC 4;
  CBM_LEAF_TAC "m0" "c_FeH";
  CBM_NODE_TAC "c_FeH" [`p521_cb_fe c_FeH = p521_comb_mul (p521_cb_fe c_Fe) (p521_cb_fe c_H)`];
  CBM_STEPS_TAC 5;
  CBM_LIN1_TAC' 2 false "c_Z";
  CBM_NODE_TAC "c_Z" [`p521_cb_fe c_Z = p521_comb_quad (p521_cb_fe c_FeH)`];
  CBM_STEPS_TAC 1;
  CBM_XLOAD_TAC `word_add (sp2:int64) (word 3568)` "c_Rn2";
  CBM_STEPS_TAC 7;
  CBM_XDONE_TAC "add" "c_Rn2";
  CBM_LEAF_TAC "m" "c_NR";
  CBM_IDFACT_TAC `p521_cb_id (p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_Rt)) = p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_Rt)`;
  CBM_NODE_TAC "c_NR" [`p521_cb_fe c_NR = p521_comb_add (p521_cb_id (p521_comb_mul (p521_cb_fe c_eR) (p521_cb_fe c_Rt))) (p521_cb_fe c_Rn2)`]];;
let cbm_seg_last_virtual = [
  ];;

(* The last segment theorem.                                                *)

let P521_CBM_LAST = prove
 (cbm_last_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC P521_HYB_CARRIED_0 THEN
  CBM_LOOP_INIT_TAC 0 `i_rm:num` `i_rt:num` `i_pe:num` THEN
  EVERY cbm_seg_last THEN CBM_COPY_TAC THEN
  CBM_FINAL_TAC p521_comb_last cbm_last_args [] [`c_nS:num`]
    [`c_XR:num`; `c_NR:num`; `c_Z:num`] []);;

(* The result of cb_main: the last column on the state after column 1, i.e. *)
(* p521_comb_result before the halving and the final negation.             *)

let p521_cb_res = new_definition
 `p521_cb_res n =
    let (xS,nS,fS,l0,l1) = p521_comb_st n 14 in
    p521_comb_last xS nS fS l0 l1
      (&(p521_comb_ent_x n 0 0)) (&(p521_comb_ent_y n 0 0))
      (&(p521_comb_ent_x n 0 1)) (&(p521_comb_ent_y n 0 1))
      (&(p521_comb_ent_x n 0 2)) (&(p521_comb_ent_y n 0 2))
      (&(p521_comb_ent_x n 0 3)) (&(p521_comb_ent_y n 0 3))`;;

(* The entry hypothesis: the R-forms ex c m, ey c m of the looked-up entries *)
(* of column 15 - c (memory column c), table m.                            *)

let cbm_entries_hyp =
 "!c m. c < 16 /\\ m < 4
        ==> p521_hyb_carried (ex c m) /\\ p521_hyb_carried (ey c m) /\\
            p521_cb_fe (ex c m) = &(p521_comb_ent_x n (15 - c) m) /\\
            p521_cb_fe (ey c m) = &(p521_comb_ent_y n (15 - c) m)";;

let cbm_entries_pre =
 "!c m. c < 16 /\\ m < 4
        ==> read (memory :> bytes(word_add ep (word(640 * c + 160 * m)),80)) s =
            ex c m /\\
            read (memory :> bytes(word_add ep (word(640 * c + 160 * m + 80)),80)) s =
            ey c m";;

(* The core of cb_main: from region 0x137c (SP = sp2 aligned) to 0x2228    *)
(* (mov sp, x29).                                                          *)

let cbm_core_goal = parse_term ("
 !pc sp2 outp ep tb (n:num) (ex:num->num->num) (ey:num->num->num).
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (ep,10240) (sp2,8576) /\\
   nonoverlapping (outp,240) (sp2,8576) /\\
   nonoverlapping (tb,480) (sp2,8576) /\\
   nonoverlapping (word pc,8832) (outp,240) /\\
   (" ^ cbm_entries_hyp ^ ")
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read (memory :> bytes(tb,480)) s = p521_cbm_hdr /\\
         (" ^ cbm_entries_pre ^ "))
    (\\s. read PC s = word (pc + 0x2228) /\\
         ?x nn z.
           read (memory :> bytes(outp,80)) s = x /\\
           read (memory :> bytes(word_add outp (word 80),80)) s = nn /\\
           read (memory :> bytes(word_add outp (word 160),80)) s = z /\\
           p521_hyb_carried x /\\ p521_hyb_carried nn /\\ p521_hyb_carried z /\\
           p521_cb_res n = (p521_cb_fe x, p521_cb_fe nn, p521_cb_fe z))
    (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                X28; X30] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14;
                Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;
                Q28; Q29; Q30; Q31] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(sp2,8576); memory :> bytes(outp,240)])");;

(* The core of cb_main: PRO, BEGIN, 14 x (BODY, b.ne), LAST, as big steps.  *)

let cbm_addr_tm (b:term) k =
  if k = 0 then b else
  mk_comb(mk_comb(`word_add:int64->int64->int64`, b),
          mk_comb(`word:num->int64`, mk_small_numeral k));;

let cbm_exy x c m =
  list_mk_comb((if x then `ex:num->num->num` else `ey:num->num->num`),
               [mk_small_numeral c; mk_small_numeral m]);;

let cbm_fe_tm t = mk_comb(`p521_cb_fe`, t);;

let cbm_sname n = mk_var("s" ^ string_of_int n, `:armstate`);;

let cbm_val_at (a:term) k asl s =
  let t = cbm_mem_tm a k s in
  rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                        is_eq c && lhs c = t) asl)));;

let cbm_room_vals (room:term) asl s =
  let r = cbm_val_at room 720 asl s in
  match r with
    Comb(Comb(Const("p521_cb_room",_),Comb(Const("p521_cb_lform",_),rm)),rt) ->
      rm, rt
  | _ -> failwith "cbm_room_vals";;

let cbm_q0_val asl s =
  let t = mk_comb(mk_comb(`read:((armstate,int128)component)->armstate->int128`,
                          `Q0`), s) in
  let r = rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                              is_eq c && lhs c = t) asl))) in
  rand(rator(rand(rand(rator r))));;

(* instantiate the quantified entry facts (memory at s0, carried) *)
let CBM_ENTRY_FACTS_TAC : tactic = fun (asl,w as gl) ->
  let isq th = is_forall(concl th) &&
               can (find_term ((=) `ex:num->num->num`)) (concl th) in
  let qs = filter isq (map snd asl) in
  let pre = find (fun th -> can (find_term ((=) `memory`)) (concl th)) qs
  and hyp = find (fun th -> can (find_term ((=) `p521_hyb_carried`)) (concl th)) qs in
  let inst th c m =
    let th1 = SPECL [mk_small_numeral c; mk_small_numeral m] th in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV (lhand(concl th1)))) in
    CONJUNCTS(REWRITE_RULE[WORD_ADD_0]
               (CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) th2)) in
  let cm = itlist (fun c acc -> map (fun m -> c, m) (0--3) @ acc) (0--15) [] in
  let mems = flat (map (fun (c,m) -> inst pre c m) cm) in
  let cars = flat (map (fun (c,m) -> fst(chop_list 2 (inst hyp c m))) cm) in
  MAP_EVERY ASSUME_TAC (mems @ cars) gl;;

(* the fe facts of the entries, for the final chain composition *)
let cbm_entry_fe_facts asl =
  let isq th = is_forall(concl th) &&
               can (find_term ((=) `p521_hyb_carried`)) (concl th) &&
               can (find_term ((=) `ex:num->num->num`)) (concl th) in
  let hyp = find isq (map snd asl) in
  let inst c m =
    let th1 = SPECL [mk_small_numeral c; mk_small_numeral m] hyp in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV (lhand(concl th1)))) in
    snd(chop_list 2 (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) th2))) in
  flat (map (fun (c,m) -> inst c m)
    (itlist (fun c acc -> map (fun m -> c, m) (0--3) @ acc) (0--15) []));;

let cbm_norm_seg_rule =
  PURE_REWRITE_RULE[SOME_FLAGS] o
  CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
  CONV_RULE(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV));;

(* a big step with a segment theorem; the hypotheses from the assumptions *)
let CBM_BIG_TAC (th:thm) (il:term list) (n:int) : tactic =
  let th' = cbm_norm_seg_rule (SPECL il th) in
  MP_TAC th' THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
    ARM_BIGSTEP_TAC P521_CBM_EXEC ("s" ^ string_of_int n)];;

let cbm_pro_il =
  [`pc:num`; `sp2:int64`; `outp:int64`; `ep:int64`; `tb:int64`] @
  flat (map (fun c -> flat (map (fun m -> [cbm_exy true c m; cbm_exy false c m])
                              (0--3))) (0--1));;

let CBM_PRO_BIG_TAC : tactic = CBM_BIG_TAC P521_CBM_PRO cbm_pro_il 1;;

let CBM_BEGIN_BIG_TAC : tactic = fun (asl,w as gl) ->
  let s = cbm_sname 1 in
  let v k = cbm_val_at (cbm_addr_tm `sp2:int64` k) 80 asl s in
  let il = [`pc:num`; `sp2:int64`; cbm_addr_tm `ep:int64` 1280] @
           map v [6144; 6224; 6592; 6672; 7040; 7120; 7200; 7280; 7440; 7888] @
           flat (map (fun m -> [cbm_fe_tm(cbm_exy true 0 m);
                                cbm_fe_tm(cbm_exy false 0 m)]) (0--3)) @
           map (fun m -> cbm_fe_tm(cbm_exy true 1 m)) (0--3) in
  CBM_BIG_TAC P521_CBM_BEGIN il 2 gl;;

(* body iteration i = 1..14 at state s(2i), result s(2i+1), b.ne -> s(2i+2) *)
let CBM_BODY_BIG_TAC (i:int) : tactic = fun (asl,w as gl) ->
  let p = (i - 1) mod 2 in
  let cur = if p = 0 then 7360 else 6144 in
  let s = cbm_sname (2 * i) in
  let v k = cbm_val_at (cbm_addr_tm `sp2:int64` k) 80 asl s in
  let rm, rt = cbm_room_vals (cbm_addr_tm `sp2:int64` (if p = 0 then 1024 else 0)) asl s in
  let pe = cbm_q0_val asl s in
  let il = [`pc:num`; `sp2:int64`; cbm_addr_tm `ep:int64` (640 * (i + 1));
            mk_comb(`word:num->int64`, mk_small_numeral (15 - i));
            v 2304; rm; rt; pe; v 2464; v 2832; v 3200] @
           map (fun k -> v (cur + k)) [0; 448; 896; 976; 1056; 1136] @
           flat (map (fun m -> [cbm_exy true (i + 1) m; cbm_exy false (i + 1) m]) (0--3)) @
           flat (map (fun m -> [cbm_fe_tm(cbm_exy true i m);
                                cbm_fe_tm(cbm_exy false i m)]) (0--3)) in
  (CBM_BIG_TAC (if p = 0 then P521_CBM_BODY0 else P521_CBM_BODY1) il (2 * i + 1) THEN
   ARM_STEPS_TAC P521_CBM_EXEC [2 * i + 2]) gl;;

let CBM_LAST_BIG_TAC : tactic = fun (asl,w as gl) ->
  let s = cbm_sname 30 in
  let v k = cbm_val_at (cbm_addr_tm `sp2:int64` k) 80 asl s in
  let rm, rt = cbm_room_vals (cbm_addr_tm `sp2:int64` 1024) asl s in
  let pe = cbm_q0_val asl s in
  let il = [`pc:num`; `sp2:int64`; `outp:int64`;
            v 2304; rm; rt; pe; v 2464; v 2832; v 3200] @
           map (fun k -> v (7360 + k)) [0; 448; 896; 976; 1056; 1136] @
           flat (map (fun m -> [cbm_fe_tm(cbm_exy true 15 m);
                                cbm_fe_tm(cbm_exy false 15 m)]) (0--3)) in
  CBM_BIG_TAC P521_CBM_LAST il 31 gl;;

(* The chain composition: p521_comb_st n i = tuple_i from the BEGIN and     *)
(* BODY equations, then p521_cb_res n from the LAST equation.             *)

let cbm_head_const t =
  try fst(dest_const(fst(strip_comb t))) with Failure _ -> "";;

let cbm_core_chain asl =
  let ths = map snd asl in
  let gfes = map GSYM (cbm_entry_fe_facts asl) in
  let iseq c th = is_eq(concl th) && cbm_head_const(lhs(concl th)) = c in
  let beq = find (iseq "p521_comb_begin") ths in
  let col_arg th = el 5 (snd(strip_comb(lhs(concl th)))) in
  let colq i = find (fun th -> iseq "p521_comb_col" th &&
                       col_arg th = cbm_fe_tm(cbm_exy true i 0)) ths in
  let leq = find (iseq "p521_comb_last") ths in
  let nt = `n:num` in
  let th0 = TRANS (PURE_REWRITE_RULE gfes (SPEC nt P521_COMB_ST_0_EQ)) beq in
  let step th i =
    let th1 = MATCH_MP (SPECL [nt; mk_small_numeral (i - 1)] P521_COMB_ST_SUC_EQ) th in
    let th2 = PURE_REWRITE_RULE gfes (CONV_RULE NUM_REDUCE_CONV th1) in
    TRANS th2 (colq i) in
  let th14 = itlist (fun i th -> step th i) (rev (1--14)) th0 in
  let rth = CONV_RULE (RAND_CONV (TOP_DEPTH_CONV let_CONV))
              (PURE_REWRITE_RULE [th14] (SPEC nt p521_cb_res)) in
  TRANS (PURE_REWRITE_RULE gfes rth) leq;;

let CBM_CORE_FINAL_TAC : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let v k = cbm_val_at (cbm_addr_tm `outp:int64` k) 80 asl s in
  let wit = [v 0; v 80; v 160] in
  let thc = cbm_core_chain asl in
  (ENSURES_FINAL_STATE_TAC THEN CBM_REWRITE_NONODE_TAC [] [] THEN
   MAP_EVERY EXISTS_TAC wit THEN CBM_REWRITE_NONODE_TAC [] [thc]) gl;;

let P521_CBM_CORE = prove
 (cbm_core_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CBM_ENTRY_FACTS_TAC THEN
  CBM_PRO_BIG_TAC THEN CBM_BEGIN_BIG_TAC THEN
  MAP_EVERY CBM_BODY_BIG_TAC (1--14) THEN CBM_LAST_BIG_TAC THEN
  CBM_CORE_FINAL_TAC);;

(* cb_main as a subroutine: CORE2 (the core with the frame in terms of the  *)
(* entry SP) and the ABI theorem.                                           *)

let cbm_core_post =
 "read (memory :> bytes(outp,80)) s = x /\\
           read (memory :> bytes(word_add outp (word 80),80)) s = nn /\\
           read (memory :> bytes(word_add outp (word 160),80)) s = z /\\
           p521_hyb_carried x /\\ p521_hyb_carried nn /\\ p521_hyb_carried z /\\
           p521_cb_res n = (p521_cb_fe x, p521_cb_fe nn, p521_cb_fe z)";;

let cbm_core_hyps =
 "nonoverlapping (word pc,8832) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (ep,10240) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (outp,240) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (tb,480) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (word pc,8832) (outp,240) /\\
   (" ^ cbm_entries_hyp ^ ")";;

let cbm_core2_goal = parse_term ("
 !pc stackpointer sp2 outp ep tb (n:num) (ex:num->num->num) (ey:num->num->num).
   aligned 2048 sp2 /\\
   contained (sp2,8576) (word_sub stackpointer (word 10752),10592) /\\
   " ^ cbm_core_hyps ^ "
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read (memory :> bytes(tb,480)) s = p521_cbm_hdr /\\
         (" ^ cbm_entries_pre ^ "))
    (\\s. read PC s = word (pc + 0x2228) /\\
         ?x nn z. " ^ cbm_core_post ^ ")
    (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                X28; X30] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14;
                Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;
                Q28; Q29; Q30; Q31] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_sub stackpointer (word 10752),10592);
                memory :> bytes(outp,240)])");;

let cbm_correct_goal = parse_term ("
 !outp ep tb (n:num) (ex:num->num->num) (ey:num->num->num)
  pc stackpointer returnaddress.
   aligned 64 stackpointer /\\
   " ^ cbm_core_hyps ^ "
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x1340) /\\ read SP s = stackpointer /\\
         read X30 s = returnaddress /\\ C_ARGUMENTS [outp; ep; tb] s /\\
         read (memory :> bytes(tb,480)) s = p521_cbm_hdr /\\
         (" ^ cbm_entries_pre ^ "))
    (\\s. read PC s = returnaddress /\\
         ?x nn z. " ^ cbm_core_post ^ ")
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(outp,240);
                memory :> bytes(word_sub stackpointer (word 10752),10752)])");;

(* cb_main as a subroutine.                                                 *)

let P521_CBM_ALIGNED_64_16 = prove
 (`!x:int64. aligned 64 x ==> aligned 16 x`,
  REWRITE_TAC[aligned; DIMINDEX_64] THEN GEN_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (q ==> r) ==> (p /\ q ==> b /\ r)`) THEN CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV;
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] DIVIDES_TRANS) THEN CONV_TAC DIVIDES_CONV]);;

let P521_CBM_ALIGNED_MASK = prove
 (`!x:int64. (aligned 64 x <=> word_and x (word 63) = word 0) /\
             (aligned 2048 x <=> word_and x (word 2047) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_64; GSYM VAL_EQ_0] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 6 - 1`);
              SYM(NUM_REDUCE_CONV `2 EXP 11 - 1`); VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let P521_CBM_SP2_BITS = prove
 (`!sp:int64.
     word_and sp (word 63) = word 0
     ==> word_and (word_and (word_sub (word_sub (word_sub sp (word 160))
                   (word 8192)) (word 384)) (word 18446744073709549568))
                  (word 2047) = word 0 /\
         word_ule (word_sub (word_and (word_sub (word_sub (word_sub sp
                   (word 160)) (word 8192)) (word 384))
                   (word 18446744073709549568)) (word_sub sp (word 10752)))
                  (word 2016)`,
  GEN_TAC THEN CONV_TAC BITBLAST_RULE);;

let P521_CBM_SP2 = prove
 (`!sp:int64.
     aligned 64 sp
     ==> aligned 2048 (word_and (word_sub (word_sub (word_sub sp (word 160))
                       (word 8192)) (word 384)) (word 18446744073709549568)) /\
         contained (word_and (word_sub (word_sub (word_sub sp (word 160))
                    (word 8192)) (word 384)) (word 18446744073709549568),8576)
                   (word_sub sp (word 10752),10592)`,
  GEN_TAC THEN REWRITE_TAC[P521_CBM_ALIGNED_MASK] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_CBM_SP2_BITS) THEN
  SPEC_TAC(`word_and (word_sub (word_sub (word_sub sp (word 160)) (word 8192))
             (word 384)) (word 18446744073709549568):int64`, `sp2:int64`) THEN
  SPEC_TAC(`word_sub sp (word 10752):int64`, `b:int64`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sp2:int64 = word_add b (word_sub sp2 b)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[contained; VAL_WORD_ADD; CONTAINED_MODULO_LMOD] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN
  UNDISCH_TAC `word_ule (word_sub sp2 b) (word 2016:int64)` THEN
  REWRITE_TAC[WORD_ULE; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let P521_CBM_NONOV_CONTAINED = prove
 (`!(a:int64) l b m c k.
     nonoverlapping (a,l) (b,m) /\ contained (c,k) (b,m)
     ==> nonoverlapping (a,l) (c,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `l:num`; `b:int64`; `m:num`] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let P521_CBM_ENSURES_FRAME = prove
 (`!(step:A->A->bool) P Q C C'.
     ensures step P Q C ==> C subsumed C' ==> ensures step P Q C'`,
  MESON_TAC[ENSURES_FRAME_SUBSUMED]);;

let P521_CBM_CORE2 = prove
 (cbm_core2_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (sp2:int64,8576) (word_sub stackpointer (word 10752),10752)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `contained (sp2:int64,8576) (word_sub stackpointer (word 10752),10592)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `sp2:int64`; `outp:int64`; `ep:int64`; `tb:int64`;
                `n:num`; `ex:num->num->num`; `ey:num->num->num`] P521_CBM_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P521_CBM_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word 10752):int64`; `10752`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP P521_CBM_ENSURES_FRAME) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[contained]) THEN ASM_REWRITE_TAC[]);;

let P521_CBM_DQD = WORD_BLAST `(word_zx:int128->int64)(word_zx(x:int64)) = x`;;

let cbm_sp2_tm =
 `word_and (word_sub (word_sub (word_sub stackpointer (word 160)) (word 8192))
   (word 384)) (word 18446744073709549568):int64`;;

(* The save stores of the prologue, bytes64 at word_sub stackpointer      *)
(* (word 160) + k, rewritten relative to the frame base so that the      *)
(* MAYCHANGE subsumption sees them inside bytes(stackpointer - 10752,     *)
(* 10752).                                                                *)

let cbm_save_canon_conv t =
  match t with
    Comb(Const("bytes64",_),a) ->
      let b160 = `word_sub stackpointer (word 160):int64` in
      let k =
        (match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),kn))
            when b = b160 -> dest_numeral kn
        | _ -> if a = b160 then num 0 else failwith "cbm_save_canon_conv") in
      let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                               `word_sub stackpointer (word 10752):int64`),
                       mk_comb(`word:num->int64`, mk_numeral (k +/ num 10592))) in
      RAND_CONV (K (WORD_RULE (mk_eq(a,a')))) t
  | _ -> failwith "cbm_save_canon_conv";;

let CBM_SAVE_FRAME_TAC =
  FIRST_X_ASSUM(fun th ->
    if maychange_term(concl th) then
      ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV cbm_save_canon_conv) th)
    else failwith "CBM_SAVE_FRAME_TAC") THEN
  MONOTONE_MAYCHANGE_TAC;;

let P521_CBM_CORRECT = prove
 (cbm_correct_goal,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`; `D8`; `D9`; `D10`; `D11`; `D12`; `D13`; `D14`; `D15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_64_16) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_CBM_SP2) THEN
  ARM_STEPS_TAC P521_CBM_EXEC (1--15) THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
   (SPECL [`pc:num`; `stackpointer:int64`; cbm_sp2_tm; `outp:int64`;
           `ep:int64`; `tb:int64`; `n:num`; `ex:num->num->num`;
           `ey:num->num->num`] P521_CBM_CORE2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P521_CBM_EXEC "s16" THEN
  ARM_STEPS_TAC P521_CBM_EXEC (17--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[P521_CBM_DQD] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MAP_EVERY EXISTS_TAC [`x:num`; `nn:num`; `z:num`] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE THEN NO_TAC;
         CBM_SAVE_FRAME_TAC]);;

(* The code of arm/p521/p521_jscalarmulbase_alt.o. The one relocated symbol
   is the table, at the ADRP + ADD of .text 0x210 / 0x214. *)

let p521_jscalarmulbase_alt_mc,
    p521_jscalarmulbase_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1"
      | "p521_jscalarmulbase_alt_table"
      | "_p521_jscalarmulbase_alt_table"
        -> "p521_jscalarmulbase_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p521_jscalarmulbase_alt_mc"
    "arm/p521/p521_jscalarmulbase_alt.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bd53f3; (* 0x0000: stp x19, x20, [sp, #-48]! *)
  w 0xa9015bf5; (* 0x0004: stp x21, x22, [sp, #16] *)
  w 0xa9027bfd; (* 0x0008: stp x29, x30, [sp, #32] *)
  w 0x910003fd; (* 0x000c: mov x29, sp *)
  w 0xd1400be9; (* 0x0010: sub x9, sp, #0x2, lsl #12 *)
  w 0xd1280129; (* 0x0014: sub x9, x9, #0xa00 *)
  w 0x927ae53f; (* 0x0018: and sp, x9, #0xffffffffffffffc0 *)
  w 0xaa0003f3; (* 0x001c: mov x19, x0 *)
  w 0x91400bf4; (* 0x0020: add x20, sp, #0x2, lsl #12 *)
  w 0x91200294; (* 0x0024: add x20, x20, #0x800 *)
  w 0xf940202e; (* 0x0028: ldr x14, [x1, #64] *)
  w 0xd349fdcf; (* 0x002c: lsr x15, x14, #9 *)
  w 0x910005ef; (* 0x0030: add x15, x15, #0x1 *)
  w 0xd2937ee2; (* 0x0034: mov x2, #0x9bf7 // #39927 *)
  w 0xf2add8e2; (* 0x0038: movk x2, #0x6ec7, lsl #16 *)
  w 0xf2c91c22; (* 0x003c: movk x2, #0x48e1, lsl #32 *)
  w 0xf2e89202; (* 0x0040: movk x2, #0x4490, lsl #48 *)
  w 0x9b0f7c46; (* 0x0044: mul x6, x2, x15 *)
  w 0xd2970a23; (* 0x0048: mov x3, #0xb851 // #47185 *)
  w 0xf2aecc63; (* 0x004c: movk x3, #0x7663, lsl #16 *)
  w 0xf2c6c8e3; (* 0x0050: movk x3, #0x3647, lsl #32 *)
  w 0xf2f88943; (* 0x0054: movk x3, #0xc44a, lsl #48 *)
  w 0x9b0f7c67; (* 0x0058: mul x7, x3, x15 *)
  w 0xd28b45e4; (* 0x005c: mov x4, #0x5a2f // #23087 *)
  w 0xf2a11ec4; (* 0x0060: movk x4, #0x8f6, lsl #16 *)
  w 0xf2dfd6e4; (* 0x0064: movk x4, #0xfeb7, lsl #32 *)
  w 0xf2f00664; (* 0x0068: movk x4, #0x8033, lsl #48 *)
  w 0x9b0f7c88; (* 0x006c: mul x8, x4, x15 *)
  w 0xd28d3285; (* 0x0070: mov x5, #0x6994 // #27028 *)
  w 0xf2a81a05; (* 0x0074: movk x5, #0x40d0, lsl #16 *)
  w 0xf2cf0f85; (* 0x0078: movk x5, #0x787c, lsl #32 *)
  w 0xf2f5cf25; (* 0x007c: movk x5, #0xae79, lsl #48 *)
  w 0x9b0f7ca9; (* 0x0080: mul x9, x5, x15 *)
  w 0xd37ef5ea; (* 0x0084: lsl x10, x15, #2 *)
  w 0x8b0f014a; (* 0x0088: add x10, x10, x15 *)
  w 0x9bcf7c4d; (* 0x008c: umulh x13, x2, x15 *)
  w 0xab0d00e7; (* 0x0090: adds x7, x7, x13 *)
  w 0x9bcf7c6d; (* 0x0094: umulh x13, x3, x15 *)
  w 0xba0d0108; (* 0x0098: adcs x8, x8, x13 *)
  w 0x9bcf7c8d; (* 0x009c: umulh x13, x4, x15 *)
  w 0xba0d0129; (* 0x00a0: adcs x9, x9, x13 *)
  w 0x9bcf7cad; (* 0x00a4: umulh x13, x5, x15 *)
  w 0x9a0d014a; (* 0x00a8: adc x10, x10, x13 *)
  w 0xa940342c; (* 0x00ac: ldp x12, x13, [x1] *)
  w 0xab0c00c6; (* 0x00b0: adds x6, x6, x12 *)
  w 0xba0d00e7; (* 0x00b4: adcs x7, x7, x13 *)
  w 0xa941342c; (* 0x00b8: ldp x12, x13, [x1, #16] *)
  w 0xba0c0108; (* 0x00bc: adcs x8, x8, x12 *)
  w 0xba0d0129; (* 0x00c0: adcs x9, x9, x13 *)
  w 0xa9422c2d; (* 0x00c4: ldp x13, x11, [x1, #32] *)
  w 0xba0d014a; (* 0x00c8: adcs x10, x10, x13 *)
  w 0xba1f016b; (* 0x00cc: adcs x11, x11, xzr *)
  w 0xa943342c; (* 0x00d0: ldp x12, x13, [x1, #48] *)
  w 0xba1f018c; (* 0x00d4: adcs x12, x12, xzr *)
  w 0xba1f01ad; (* 0x00d8: adcs x13, x13, xzr *)
  w 0xb277d9ce; (* 0x00dc: orr x14, x14, #0xfffffffffffffe00 *)
  w 0xba1f01ce; (* 0x00e0: adcs x14, x14, xzr *)
  w 0xda9f23ef; (* 0x00e4: csetm x15, cc // cc = lo, ul, last *)
  w 0x8a0f0042; (* 0x00e8: and x2, x2, x15 *)
  w 0xeb0200c6; (* 0x00ec: subs x6, x6, x2 *)
  w 0x8a0f0063; (* 0x00f0: and x3, x3, x15 *)
  w 0xfa0300e7; (* 0x00f4: sbcs x7, x7, x3 *)
  w 0x8a0f0084; (* 0x00f8: and x4, x4, x15 *)
  w 0xfa040108; (* 0x00fc: sbcs x8, x8, x4 *)
  w 0x8a0f00a5; (* 0x0100: and x5, x5, x15 *)
  w 0xfa050129; (* 0x0104: sbcs x9, x9, x5 *)
  w 0xd28000a2; (* 0x0108: mov x2, #0x5 // #5 *)
  w 0x8a0f0042; (* 0x010c: and x2, x2, x15 *)
  w 0xfa02014a; (* 0x0110: sbcs x10, x10, x2 *)
  w 0xfa1f016b; (* 0x0114: sbcs x11, x11, xzr *)
  w 0xfa1f018c; (* 0x0118: sbcs x12, x12, xzr *)
  w 0xfa1f01ad; (* 0x011c: sbcs x13, x13, xzr *)
  w 0xda1f01ce; (* 0x0120: sbc x14, x14, xzr *)
  w 0x924021ce; (* 0x0124: and x14, x14, #0x1ff *)
  w 0xd28c8120; (* 0x0128: mov x0, #0x6409 // #25609 *)
  w 0xf2b22700; (* 0x012c: movk x0, #0x9138, lsl #16 *)
  w 0xf2d6e3c0; (* 0x0130: movk x0, #0xb71e, lsl #32 *)
  w 0xf2f76de0; (* 0x0134: movk x0, #0xbb6f, lsl #48 *)
  w 0xeb060001; (* 0x0138: subs x1, x0, x6 *)
  w 0xd288f5c0; (* 0x013c: mov x0, #0x47ae // #18350 *)
  w 0xf2b13380; (* 0x0140: movk x0, #0x899c, lsl #16 *)
  w 0xf2d93700; (* 0x0144: movk x0, #0xc9b8, lsl #32 *)
  w 0xf2e776a0; (* 0x0148: movk x0, #0x3bb5, lsl #48 *)
  w 0xfa070002; (* 0x014c: sbcs x2, x0, x7 *)
  w 0xd294ba00; (* 0x0150: mov x0, #0xa5d0 // #42448 *)
  w 0xf2bee120; (* 0x0154: movk x0, #0xf709, lsl #16 *)
  w 0xf2c02900; (* 0x0158: movk x0, #0x148, lsl #32 *)
  w 0xf2eff980; (* 0x015c: movk x0, #0x7fcc, lsl #48 *)
  w 0xfa080003; (* 0x0160: sbcs x3, x0, x8 *)
  w 0xd292cd60; (* 0x0164: mov x0, #0x966b // #38507 *)
  w 0xf2b7e5e0; (* 0x0168: movk x0, #0xbf2f, lsl #16 *)
  w 0xf2d0f060; (* 0x016c: movk x0, #0x8783, lsl #32 *)
  w 0xf2ea30c0; (* 0x0170: movk x0, #0x5186, lsl #48 *)
  w 0xfa090004; (* 0x0174: sbcs x4, x0, x9 *)
  w 0x928000a0; (* 0x0178: mov x0, #0xfffffffffffffffa // #-6 *)
  w 0xfa0a0005; (* 0x017c: sbcs x5, x0, x10 *)
  w 0x92800000; (* 0x0180: mov x0, #0xffffffffffffffff // #-1 *)
  w 0xfa0b000f; (* 0x0184: sbcs x15, x0, x11 *)
  w 0xfa0c0010; (* 0x0188: sbcs x16, x0, x12 *)
  w 0xfa0d0011; (* 0x018c: sbcs x17, x0, x13 *)
  w 0xd2803fe0; (* 0x0190: mov x0, #0x1ff // #511 *)
  w 0xda0e0000; (* 0x0194: sbc x0, x0, x14 *)
  w 0xf24000df; (* 0x0198: tst x6, #0x1 *)
  w 0xda9f13f5; (* 0x019c: csetm x21, eq // eq = none *)
  w 0x9a860026; (* 0x01a0: csel x6, x1, x6, eq // eq = none *)
  w 0x9a870047; (* 0x01a4: csel x7, x2, x7, eq // eq = none *)
  w 0x9a880068; (* 0x01a8: csel x8, x3, x8, eq // eq = none *)
  w 0x9a890089; (* 0x01ac: csel x9, x4, x9, eq // eq = none *)
  w 0x9a8a00aa; (* 0x01b0: csel x10, x5, x10, eq // eq = none *)
  w 0x9a8b01eb; (* 0x01b4: csel x11, x15, x11, eq // eq = none *)
  w 0x9a8c020c; (* 0x01b8: csel x12, x16, x12, eq // eq = none *)
  w 0x9a8d022d; (* 0x01bc: csel x13, x17, x13, eq // eq = none *)
  w 0x9a8e000e; (* 0x01c0: csel x14, x0, x14, eq // eq = none *)
  w 0x93c604e1; (* 0x01c4: extr x1, x7, x6, #1 *)
  w 0x93c70502; (* 0x01c8: extr x2, x8, x7, #1 *)
  w 0x93c80523; (* 0x01cc: extr x3, x9, x8, #1 *)
  w 0x93c90544; (* 0x01d0: extr x4, x10, x9, #1 *)
  w 0x93ca0565; (* 0x01d4: extr x5, x11, x10, #1 *)
  w 0x93cb058f; (* 0x01d8: extr x15, x12, x11, #1 *)
  w 0x93cc05b0; (* 0x01dc: extr x16, x13, x12, #1 *)
  w 0x93cd05d1; (* 0x01e0: extr x17, x14, x13, #1 *)
  w 0xd341fdc0; (* 0x01e4: lsr x0, x14, #1 *)
  w 0xb2710000; (* 0x01e8: orr x0, x0, #0x8000 *)
  w 0xa9170a81; (* 0x01ec: stp x1, x2, [x20, #368] *)
  w 0xa9181283; (* 0x01f0: stp x3, x4, [x20, #384] *)
  w 0xa9193e85; (* 0x01f4: stp x5, x15, [x20, #400] *)
  w 0xa91a4690; (* 0x01f8: stp x16, x17, [x20, #416] *)
  w 0xa91b7e80; (* 0x01fc: stp x0, xzr, [x20, #432] *)
  w 0x9105c289; (* 0x0200: add x9, x20, #0x170 *)
  w 0xad400520; (* 0x0204: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x0208: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x020c: ldr q4, [x9, #64] *)
  ADRP (mk_var("p521_jscalarmulbase_alt_table_data",`:num`),0,528,22); (* 0x0210: adrp x22, 0 <p521_jscalarmulbase_alt> *)
  ADD_rri64 (mk_var("p521_jscalarmulbase_alt_table_data",`:num`),0,22,22); (* 0x0214: add x22, x22, #0x0 *)
  w 0x910782ca; (* 0x0218: add x10, x22, #0x1e0 *)
  w 0xad401945; (* 0x021c: ldp q5, q6, [x10] *)
  w 0x3dc00950; (* 0x0220: ldr q16, [x10, #32] *)
  w 0x4f00e447; (* 0x0224: movi v7.16b, #0x2 *)
  w 0x4f03e7f1; (* 0x0228: movi v17.16b, #0x7f *)
  w 0x4f01e452; (* 0x022c: movi v18.16b, #0x22 *)
  w 0x4e268652; (* 0x0230: add v18.16b, v18.16b, v6.16b *)
  w 0x4e126033; (* 0x0234: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0238: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e74; (* 0x023c: cmtst v20.16b, v19.16b, v5.16b *)
  w 0x4e126033; (* 0x0240: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0244: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0248: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0956b4; (* 0x024c: sli v20.16b, v21.16b, #1 *)
  w 0x4e126033; (* 0x0250: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0254: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0258: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0a56b4; (* 0x025c: sli v20.16b, v21.16b, #2 *)
  w 0x4e126033; (* 0x0260: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0264: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0268: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0b56b4; (* 0x026c: sli v20.16b, v21.16b, #3 *)
  w 0x4e126033; (* 0x0270: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0274: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0278: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0c56b4; (* 0x027c: sli v20.16b, v21.16b, #4 *)
  w 0x4e126033; (* 0x0280: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0284: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0288: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0d56b4; (* 0x028c: sli v20.16b, v21.16b, #5 *)
  w 0x4e126033; (* 0x0290: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e278652; (* 0x0294: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0298: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0e56b4; (* 0x029c: sli v20.16b, v21.16b, #6 *)
  w 0x4e126033; (* 0x02a0: tbl v19.16b, {v1.16b-v4.16b}, v18.16b *)
  w 0x4e258e75; (* 0x02a4: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6e351e94; (* 0x02a8: eor v20.16b, v20.16b, v21.16b *)
  w 0x4e741e34; (* 0x02ac: bic v20.16b, v17.16b, v20.16b *)
  w 0x6e301eb5; (* 0x02b0: eor v21.16b, v21.16b, v16.16b *)
  w 0x3d803e94; (* 0x02b4: str q20, [x20, #240] *)
  w 0x3d804e95; (* 0x02b8: str q21, [x20, #304] *)
  w 0x4f01e456; (* 0x02bc: movi v22.16b, #0x22 *)
  w 0x4e2686d6; (* 0x02c0: add v22.16b, v22.16b, v6.16b *)
  w 0x4e166017; (* 0x02c4: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x02c8: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef8; (* 0x02cc: cmtst v24.16b, v23.16b, v5.16b *)
  w 0x4e166017; (* 0x02d0: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x02d4: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x02d8: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f095738; (* 0x02dc: sli v24.16b, v25.16b, #1 *)
  w 0x4e166017; (* 0x02e0: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x02e4: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x02e8: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f0a5738; (* 0x02ec: sli v24.16b, v25.16b, #2 *)
  w 0x4e166017; (* 0x02f0: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x02f4: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x02f8: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f0b5738; (* 0x02fc: sli v24.16b, v25.16b, #3 *)
  w 0x4e166017; (* 0x0300: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x0304: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x0308: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f0c5738; (* 0x030c: sli v24.16b, v25.16b, #4 *)
  w 0x4e166017; (* 0x0310: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x0314: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x0318: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f0d5738; (* 0x031c: sli v24.16b, v25.16b, #5 *)
  w 0x4e166017; (* 0x0320: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e2786d6; (* 0x0324: add v22.16b, v22.16b, v7.16b *)
  w 0x4e258ef9; (* 0x0328: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6f0e5738; (* 0x032c: sli v24.16b, v25.16b, #6 *)
  w 0x4e166017; (* 0x0330: tbl v23.16b, {v0.16b-v3.16b}, v22.16b *)
  w 0x4e258ef9; (* 0x0334: cmtst v25.16b, v23.16b, v5.16b *)
  w 0x6e391f18; (* 0x0338: eor v24.16b, v24.16b, v25.16b *)
  w 0x4e781e38; (* 0x033c: bic v24.16b, v17.16b, v24.16b *)
  w 0x6e301f39; (* 0x0340: eor v25.16b, v25.16b, v16.16b *)
  w 0x3d804298; (* 0x0344: str q24, [x20, #256] *)
  w 0x3d805299; (* 0x0348: str q25, [x20, #320] *)
  w 0x4f00e65a; (* 0x034c: movi v26.16b, #0x12 *)
  w 0x4e26875a; (* 0x0350: add v26.16b, v26.16b, v6.16b *)
  w 0x4e1a601b; (* 0x0354: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x0358: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7c; (* 0x035c: cmtst v28.16b, v27.16b, v5.16b *)
  w 0x4e1a601b; (* 0x0360: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x0364: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x0368: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0957bc; (* 0x036c: sli v28.16b, v29.16b, #1 *)
  w 0x4e1a601b; (* 0x0370: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x0374: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x0378: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0a57bc; (* 0x037c: sli v28.16b, v29.16b, #2 *)
  w 0x4e1a601b; (* 0x0380: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x0384: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x0388: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0b57bc; (* 0x038c: sli v28.16b, v29.16b, #3 *)
  w 0x4e1a601b; (* 0x0390: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x0394: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x0398: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0c57bc; (* 0x039c: sli v28.16b, v29.16b, #4 *)
  w 0x4e1a601b; (* 0x03a0: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x03a4: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x03a8: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0d57bc; (* 0x03ac: sli v28.16b, v29.16b, #5 *)
  w 0x4e1a601b; (* 0x03b0: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e27875a; (* 0x03b4: add v26.16b, v26.16b, v7.16b *)
  w 0x4e258f7d; (* 0x03b8: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6f0e57bc; (* 0x03bc: sli v28.16b, v29.16b, #6 *)
  w 0x4e1a601b; (* 0x03c0: tbl v27.16b, {v0.16b-v3.16b}, v26.16b *)
  w 0x4e258f7d; (* 0x03c4: cmtst v29.16b, v27.16b, v5.16b *)
  w 0x6e3d1f9c; (* 0x03c8: eor v28.16b, v28.16b, v29.16b *)
  w 0x4e7c1e3c; (* 0x03cc: bic v28.16b, v17.16b, v28.16b *)
  w 0x6e301fbd; (* 0x03d0: eor v29.16b, v29.16b, v16.16b *)
  w 0x3d80469c; (* 0x03d4: str q28, [x20, #272] *)
  w 0x3d80569d; (* 0x03d8: str q29, [x20, #336] *)
  w 0x4f00e412; (* 0x03dc: movi v18.16b, #0x0 *)
  w 0x4e268652; (* 0x03e0: add v18.16b, v18.16b, v6.16b *)
  w 0x4e126013; (* 0x03e4: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x03e8: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e74; (* 0x03ec: cmtst v20.16b, v19.16b, v5.16b *)
  w 0x4e126013; (* 0x03f0: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x03f4: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x03f8: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0956b4; (* 0x03fc: sli v20.16b, v21.16b, #1 *)
  w 0x4e126013; (* 0x0400: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0404: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0408: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0a56b4; (* 0x040c: sli v20.16b, v21.16b, #2 *)
  w 0x4e126013; (* 0x0410: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0414: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0418: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0b56b4; (* 0x041c: sli v20.16b, v21.16b, #3 *)
  w 0x4e126013; (* 0x0420: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0424: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0428: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0c56b4; (* 0x042c: sli v20.16b, v21.16b, #4 *)
  w 0x4e126013; (* 0x0430: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0434: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0438: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0d56b4; (* 0x043c: sli v20.16b, v21.16b, #5 *)
  w 0x4e126013; (* 0x0440: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0444: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0448: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0e56b4; (* 0x044c: sli v20.16b, v21.16b, #6 *)
  w 0x4e126013; (* 0x0450: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e278652; (* 0x0454: add v18.16b, v18.16b, v7.16b *)
  w 0x4e258e75; (* 0x0458: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6f0f56b4; (* 0x045c: sli v20.16b, v21.16b, #7 *)
  w 0x4e126013; (* 0x0460: tbl v19.16b, {v0.16b-v3.16b}, v18.16b *)
  w 0x4e258e75; (* 0x0464: cmtst v21.16b, v19.16b, v5.16b *)
  w 0x6e351e94; (* 0x0468: eor v20.16b, v20.16b, v21.16b *)
  w 0x6e205a94; (* 0x046c: mvn v20.16b, v20.16b *)
  w 0x6e301eb5; (* 0x0470: eor v21.16b, v21.16b, v16.16b *)
  w 0x3d804a94; (* 0x0474: str q20, [x20, #288] *)
  w 0x3d805a95; (* 0x0478: str q21, [x20, #352] *)
  w 0x910003e0; (* 0x047c: mov x0, sp *)
  w 0x9103c281; (* 0x0480: add x1, x20, #0xf0 *)
  w 0x910902c2; (* 0x0484: add x2, x22, #0x240 *)
  w 0x9400097e; (* 0x0488: bl 2a80 <Lp521_jscalarmulbase_alt_cb_lookup> *)
  w 0xaa1403e0; (* 0x048c: mov x0, x20 *)
  w 0x910003e1; (* 0x0490: mov x1, sp *)
  w 0xaa1603e2; (* 0x0494: mov x2, x22 *)
  w 0x940005aa; (* 0x0498: bl 1b40 <Lp521_jscalarmulbase_alt_cb_main> *)
  w 0xa9400e82; (* 0x049c: ldp x2, x3, [x20] *)
  w 0xa9411684; (* 0x04a0: ldp x4, x5, [x20, #16] *)
  w 0xa9421e86; (* 0x04a4: ldp x6, x7, [x20, #32] *)
  w 0xa9432688; (* 0x04a8: ldp x8, x9, [x20, #48] *)
  w 0xf940228a; (* 0x04ac: ldr x10, [x20, #64] *)
  w 0xd343fc4b; (* 0x04b0: lsr x11, x2, #3 *)
  w 0xd34f38cc; (* 0x04b4: lsl x12, x6, #49 *)
  w 0xd34ffccd; (* 0x04b8: lsr x13, x6, #15 *)
  w 0xd35b694e; (* 0x04bc: lsl x14, x10, #37 *)
  w 0xd35bfd4f; (* 0x04c0: lsr x15, x10, #27 *)
  w 0xd36798b0; (* 0x04c4: lsl x16, x5, #25 *)
  w 0xd367fcb1; (* 0x04c8: lsr x17, x5, #39 *)
  w 0xd373c921; (* 0x04cc: lsl x1, x9, #13 *)
  w 0xd373fd20; (* 0x04d0: lsr x0, x9, #51 *)
  w 0xab04dd6b; (* 0x04d4: adds x11, x11, x4, lsl #55 *)
  w 0xd349fc96; (* 0x04d8: lsr x22, x4, #9 *)
  w 0xba16018c; (* 0x04dc: adcs x12, x12, x22 *)
  w 0xd3555116; (* 0x04e0: lsl x22, x8, #43 *)
  w 0xba1601ad; (* 0x04e4: adcs x13, x13, x22 *)
  w 0xd355fd16; (* 0x04e8: lsr x22, x8, #21 *)
  w 0xba1601ce; (* 0x04ec: adcs x14, x14, x22 *)
  w 0xd3618076; (* 0x04f0: lsl x22, x3, #31 *)
  w 0xba1601ef; (* 0x04f4: adcs x15, x15, x22 *)
  w 0xd361fc76; (* 0x04f8: lsr x22, x3, #33 *)
  w 0xba160210; (* 0x04fc: adcs x16, x16, x22 *)
  w 0xd36db0f6; (* 0x0500: lsl x22, x7, #19 *)
  w 0xba160231; (* 0x0504: adcs x17, x17, x22 *)
  w 0xd36dfcf6; (* 0x0508: lsr x22, x7, #45 *)
  w 0xba160021; (* 0x050c: adcs x1, x1, x22 *)
  w 0x9a1f0000; (* 0x0510: adc x0, x0, xzr *)
  w 0xd349fc02; (* 0x0514: lsr x2, x0, #9 *)
  w 0xb277d800; (* 0x0518: orr x0, x0, #0xfffffffffffffe00 *)
  w 0xeb1f03ff; (* 0x051c: cmp xzr, xzr *)
  w 0xba02016b; (* 0x0520: adcs x11, x11, x2 *)
  w 0xba1f018c; (* 0x0524: adcs x12, x12, xzr *)
  w 0xba1f01ad; (* 0x0528: adcs x13, x13, xzr *)
  w 0xba1f01ce; (* 0x052c: adcs x14, x14, xzr *)
  w 0xba1f01ef; (* 0x0530: adcs x15, x15, xzr *)
  w 0xba1f0210; (* 0x0534: adcs x16, x16, xzr *)
  w 0xba1f0231; (* 0x0538: adcs x17, x17, xzr *)
  w 0xba1f0021; (* 0x053c: adcs x1, x1, xzr *)
  w 0xba1f0000; (* 0x0540: adcs x0, x0, xzr *)
  w 0xfa1f016b; (* 0x0544: sbcs x11, x11, xzr *)
  w 0xfa1f018c; (* 0x0548: sbcs x12, x12, xzr *)
  w 0xfa1f01ad; (* 0x054c: sbcs x13, x13, xzr *)
  w 0xfa1f01ce; (* 0x0550: sbcs x14, x14, xzr *)
  w 0xfa1f01ef; (* 0x0554: sbcs x15, x15, xzr *)
  w 0xfa1f0210; (* 0x0558: sbcs x16, x16, xzr *)
  w 0xfa1f0231; (* 0x055c: sbcs x17, x17, xzr *)
  w 0xfa1f0021; (* 0x0560: sbcs x1, x1, xzr *)
  w 0xda1f0000; (* 0x0564: sbc x0, x0, xzr *)
  w 0x92402000; (* 0x0568: and x0, x0, #0x1ff *)
  w 0xa900326b; (* 0x056c: stp x11, x12, [x19] *)
  w 0xa9013a6d; (* 0x0570: stp x13, x14, [x19, #16] *)
  w 0xa902426f; (* 0x0574: stp x15, x16, [x19, #32] *)
  w 0xa9030671; (* 0x0578: stp x17, x1, [x19, #48] *)
  w 0xf9002260; (* 0x057c: str x0, [x19, #64] *)
  w 0xa9450e82; (* 0x0580: ldp x2, x3, [x20, #80] *)
  w 0xa9461684; (* 0x0584: ldp x4, x5, [x20, #96] *)
  w 0xa9471e86; (* 0x0588: ldp x6, x7, [x20, #112] *)
  w 0xa9482688; (* 0x058c: ldp x8, x9, [x20, #128] *)
  w 0xf9404a8a; (* 0x0590: ldr x10, [x20, #144] *)
  w 0xd343fc4b; (* 0x0594: lsr x11, x2, #3 *)
  w 0xd34f38cc; (* 0x0598: lsl x12, x6, #49 *)
  w 0xd34ffccd; (* 0x059c: lsr x13, x6, #15 *)
  w 0xd35b694e; (* 0x05a0: lsl x14, x10, #37 *)
  w 0xd35bfd4f; (* 0x05a4: lsr x15, x10, #27 *)
  w 0xd36798b0; (* 0x05a8: lsl x16, x5, #25 *)
  w 0xd367fcb1; (* 0x05ac: lsr x17, x5, #39 *)
  w 0xd373c921; (* 0x05b0: lsl x1, x9, #13 *)
  w 0xd373fd20; (* 0x05b4: lsr x0, x9, #51 *)
  w 0xab04dd6b; (* 0x05b8: adds x11, x11, x4, lsl #55 *)
  w 0xd349fc96; (* 0x05bc: lsr x22, x4, #9 *)
  w 0xba16018c; (* 0x05c0: adcs x12, x12, x22 *)
  w 0xd3555116; (* 0x05c4: lsl x22, x8, #43 *)
  w 0xba1601ad; (* 0x05c8: adcs x13, x13, x22 *)
  w 0xd355fd16; (* 0x05cc: lsr x22, x8, #21 *)
  w 0xba1601ce; (* 0x05d0: adcs x14, x14, x22 *)
  w 0xd3618076; (* 0x05d4: lsl x22, x3, #31 *)
  w 0xba1601ef; (* 0x05d8: adcs x15, x15, x22 *)
  w 0xd361fc76; (* 0x05dc: lsr x22, x3, #33 *)
  w 0xba160210; (* 0x05e0: adcs x16, x16, x22 *)
  w 0xd36db0f6; (* 0x05e4: lsl x22, x7, #19 *)
  w 0xba160231; (* 0x05e8: adcs x17, x17, x22 *)
  w 0xd36dfcf6; (* 0x05ec: lsr x22, x7, #45 *)
  w 0xba160021; (* 0x05f0: adcs x1, x1, x22 *)
  w 0x9a1f0000; (* 0x05f4: adc x0, x0, xzr *)
  w 0xd349fc02; (* 0x05f8: lsr x2, x0, #9 *)
  w 0xb277d800; (* 0x05fc: orr x0, x0, #0xfffffffffffffe00 *)
  w 0xeb1f03ff; (* 0x0600: cmp xzr, xzr *)
  w 0xba02016b; (* 0x0604: adcs x11, x11, x2 *)
  w 0xba1f018c; (* 0x0608: adcs x12, x12, xzr *)
  w 0xba1f01ad; (* 0x060c: adcs x13, x13, xzr *)
  w 0xba1f01ce; (* 0x0610: adcs x14, x14, xzr *)
  w 0xba1f01ef; (* 0x0614: adcs x15, x15, xzr *)
  w 0xba1f0210; (* 0x0618: adcs x16, x16, xzr *)
  w 0xba1f0231; (* 0x061c: adcs x17, x17, xzr *)
  w 0xba1f0021; (* 0x0620: adcs x1, x1, xzr *)
  w 0xba1f0000; (* 0x0624: adcs x0, x0, xzr *)
  w 0xfa1f016b; (* 0x0628: sbcs x11, x11, xzr *)
  w 0xfa1f018c; (* 0x062c: sbcs x12, x12, xzr *)
  w 0xfa1f01ad; (* 0x0630: sbcs x13, x13, xzr *)
  w 0xfa1f01ce; (* 0x0634: sbcs x14, x14, xzr *)
  w 0xfa1f01ef; (* 0x0638: sbcs x15, x15, xzr *)
  w 0xfa1f0210; (* 0x063c: sbcs x16, x16, xzr *)
  w 0xfa1f0231; (* 0x0640: sbcs x17, x17, xzr *)
  w 0xfa1f0021; (* 0x0644: sbcs x1, x1, xzr *)
  w 0xda1f0000; (* 0x0648: sbc x0, x0, xzr *)
  w 0x92402000; (* 0x064c: and x0, x0, #0x1ff *)
  w 0x93cb0582; (* 0x0650: extr x2, x12, x11, #1 *)
  w 0x93cc05a3; (* 0x0654: extr x3, x13, x12, #1 *)
  w 0x93cd05c4; (* 0x0658: extr x4, x14, x13, #1 *)
  w 0x93ce05e5; (* 0x065c: extr x5, x15, x14, #1 *)
  w 0x93cf0606; (* 0x0660: extr x6, x16, x15, #1 *)
  w 0x93d00627; (* 0x0664: extr x7, x17, x16, #1 *)
  w 0x93d10428; (* 0x0668: extr x8, x1, x17, #1 *)
  w 0x93c10409; (* 0x066c: extr x9, x0, x1, #1 *)
  w 0xd341fc0a; (* 0x0670: lsr x10, x0, #1 *)
  w 0xb378016a; (* 0x0674: bfi x10, x11, #8, #1 *)
  w 0xaa03004b; (* 0x0678: orr x11, x2, x3 *)
  w 0xaa05008c; (* 0x067c: orr x12, x4, x5 *)
  w 0xaa0700cd; (* 0x0680: orr x13, x6, x7 *)
  w 0xaa09010e; (* 0x0684: orr x14, x8, x9 *)
  w 0xaa0c016b; (* 0x0688: orr x11, x11, x12 *)
  w 0xaa0e01ad; (* 0x068c: orr x13, x13, x14 *)
  w 0xaa0a016b; (* 0x0690: orr x11, x11, x10 *)
  w 0xaa0d016b; (* 0x0694: orr x11, x11, x13 *)
  w 0xeb1f017f; (* 0x0698: cmp x11, xzr *)
  w 0xda9f03eb; (* 0x069c: csetm x11, ne // ne = any *)
  w 0x8a35016b; (* 0x06a0: bic x11, x11, x21 *)
  w 0x9240216c; (* 0x06a4: and x12, x11, #0x1ff *)
  w 0xca0b0042; (* 0x06a8: eor x2, x2, x11 *)
  w 0xca0b0063; (* 0x06ac: eor x3, x3, x11 *)
  w 0xca0b0084; (* 0x06b0: eor x4, x4, x11 *)
  w 0xca0b00a5; (* 0x06b4: eor x5, x5, x11 *)
  w 0xca0b00c6; (* 0x06b8: eor x6, x6, x11 *)
  w 0xca0b00e7; (* 0x06bc: eor x7, x7, x11 *)
  w 0xca0b0108; (* 0x06c0: eor x8, x8, x11 *)
  w 0xca0b0129; (* 0x06c4: eor x9, x9, x11 *)
  w 0xca0c014a; (* 0x06c8: eor x10, x10, x12 *)
  w 0xa9048e62; (* 0x06cc: stp x2, x3, [x19, #72] *)
  w 0xa9059664; (* 0x06d0: stp x4, x5, [x19, #88] *)
  w 0xa9069e66; (* 0x06d4: stp x6, x7, [x19, #104] *)
  w 0xa907a668; (* 0x06d8: stp x8, x9, [x19, #120] *)
  w 0xf900466a; (* 0x06dc: str x10, [x19, #136] *)
  w 0xa94a0e82; (* 0x06e0: ldp x2, x3, [x20, #160] *)
  w 0xa94b1684; (* 0x06e4: ldp x4, x5, [x20, #176] *)
  w 0xa94c1e86; (* 0x06e8: ldp x6, x7, [x20, #192] *)
  w 0xa94d2688; (* 0x06ec: ldp x8, x9, [x20, #208] *)
  w 0xf940728a; (* 0x06f0: ldr x10, [x20, #224] *)
  w 0xd343fc4b; (* 0x06f4: lsr x11, x2, #3 *)
  w 0xd34f38cc; (* 0x06f8: lsl x12, x6, #49 *)
  w 0xd34ffccd; (* 0x06fc: lsr x13, x6, #15 *)
  w 0xd35b694e; (* 0x0700: lsl x14, x10, #37 *)
  w 0xd35bfd4f; (* 0x0704: lsr x15, x10, #27 *)
  w 0xd36798b0; (* 0x0708: lsl x16, x5, #25 *)
  w 0xd367fcb1; (* 0x070c: lsr x17, x5, #39 *)
  w 0xd373c921; (* 0x0710: lsl x1, x9, #13 *)
  w 0xd373fd20; (* 0x0714: lsr x0, x9, #51 *)
  w 0xab04dd6b; (* 0x0718: adds x11, x11, x4, lsl #55 *)
  w 0xd349fc96; (* 0x071c: lsr x22, x4, #9 *)
  w 0xba16018c; (* 0x0720: adcs x12, x12, x22 *)
  w 0xd3555116; (* 0x0724: lsl x22, x8, #43 *)
  w 0xba1601ad; (* 0x0728: adcs x13, x13, x22 *)
  w 0xd355fd16; (* 0x072c: lsr x22, x8, #21 *)
  w 0xba1601ce; (* 0x0730: adcs x14, x14, x22 *)
  w 0xd3618076; (* 0x0734: lsl x22, x3, #31 *)
  w 0xba1601ef; (* 0x0738: adcs x15, x15, x22 *)
  w 0xd361fc76; (* 0x073c: lsr x22, x3, #33 *)
  w 0xba160210; (* 0x0740: adcs x16, x16, x22 *)
  w 0xd36db0f6; (* 0x0744: lsl x22, x7, #19 *)
  w 0xba160231; (* 0x0748: adcs x17, x17, x22 *)
  w 0xd36dfcf6; (* 0x074c: lsr x22, x7, #45 *)
  w 0xba160021; (* 0x0750: adcs x1, x1, x22 *)
  w 0x9a1f0000; (* 0x0754: adc x0, x0, xzr *)
  w 0xd349fc02; (* 0x0758: lsr x2, x0, #9 *)
  w 0xb277d800; (* 0x075c: orr x0, x0, #0xfffffffffffffe00 *)
  w 0xeb1f03ff; (* 0x0760: cmp xzr, xzr *)
  w 0xba02016b; (* 0x0764: adcs x11, x11, x2 *)
  w 0xba1f018c; (* 0x0768: adcs x12, x12, xzr *)
  w 0xba1f01ad; (* 0x076c: adcs x13, x13, xzr *)
  w 0xba1f01ce; (* 0x0770: adcs x14, x14, xzr *)
  w 0xba1f01ef; (* 0x0774: adcs x15, x15, xzr *)
  w 0xba1f0210; (* 0x0778: adcs x16, x16, xzr *)
  w 0xba1f0231; (* 0x077c: adcs x17, x17, xzr *)
  w 0xba1f0021; (* 0x0780: adcs x1, x1, xzr *)
  w 0xba1f0000; (* 0x0784: adcs x0, x0, xzr *)
  w 0xfa1f016b; (* 0x0788: sbcs x11, x11, xzr *)
  w 0xfa1f018c; (* 0x078c: sbcs x12, x12, xzr *)
  w 0xfa1f01ad; (* 0x0790: sbcs x13, x13, xzr *)
  w 0xfa1f01ce; (* 0x0794: sbcs x14, x14, xzr *)
  w 0xfa1f01ef; (* 0x0798: sbcs x15, x15, xzr *)
  w 0xfa1f0210; (* 0x079c: sbcs x16, x16, xzr *)
  w 0xfa1f0231; (* 0x07a0: sbcs x17, x17, xzr *)
  w 0xfa1f0021; (* 0x07a4: sbcs x1, x1, xzr *)
  w 0xda1f0000; (* 0x07a8: sbc x0, x0, xzr *)
  w 0x92402000; (* 0x07ac: and x0, x0, #0x1ff *)
  w 0xa909326b; (* 0x07b0: stp x11, x12, [x19, #144] *)
  w 0xa90a3a6d; (* 0x07b4: stp x13, x14, [x19, #160] *)
  w 0xa90b426f; (* 0x07b8: stp x15, x16, [x19, #176] *)
  w 0xa90c0671; (* 0x07bc: stp x17, x1, [x19, #192] *)
  w 0xf9006a60; (* 0x07c0: str x0, [x19, #208] *)
  w 0x910003bf; (* 0x07c4: mov sp, x29 *)
  w 0xa9427bfd; (* 0x07c8: ldp x29, x30, [sp, #32] *)
  w 0xa9415bf5; (* 0x07cc: ldp x21, x22, [sp, #16] *)
  w 0xa8c353f3; (* 0x07d0: ldp x19, x20, [sp], #48 *)
  w 0xd65f03c0; (* 0x07d4: ret *)
  w 0xd503201f; (* 0x07d8: nop *)
  w 0xd503201f; (* 0x07dc: nop *)
  w 0xd503201f; (* 0x07e0: nop *)
  w 0xd503201f; (* 0x07e4: nop *)
  w 0xd503201f; (* 0x07e8: nop *)
  w 0xd503201f; (* 0x07ec: nop *)
  w 0xd503201f; (* 0x07f0: nop *)
  w 0xd503201f; (* 0x07f4: nop *)
  w 0xd503201f; (* 0x07f8: nop *)
  w 0xd503201f; (* 0x07fc: nop *)
  w 0xd2760043; (* 0x0800: eor x3, x2, #0x400 *)
  w 0xa9401825; (* 0x0804: ldp x5, x6, [x1] *)
  w 0xad749865; (* 0x0808: ldp q5, q6, [x3, #-368] *)
  w 0xa9412027; (* 0x080c: ldp x7, x8, [x1, #16] *)
  w 0xad75a067; (* 0x0810: ldp q7, q8, [x3, #-336] *)
  w 0xa9422829; (* 0x0814: ldp x9, x10, [x1, #32] *)
  w 0xa943302b; (* 0x0818: ldp x11, x12, [x1, #48] *)
  w 0xad76a869; (* 0x081c: ldp q9, q10, [x3, #-304] *)
  w 0xf940202d; (* 0x0820: ldr x13, [x1, #64] *)
  w 0xa9403c0e; (* 0x0824: ldp x14, x15, [x0] *)
  w 0xad77b06b; (* 0x0828: ldp q11, q12, [x3, #-272] *)
  w 0x9b057dd0; (* 0x082c: mul x16, x14, x5 *)
  w 0x3cd1006d; (* 0x0830: ldur q13, [x3, #-240] *)
  w 0x9bc57dce; (* 0x0834: umulh x14, x14, x5 *)
  w 0x9b067df1; (* 0x0838: mul x17, x15, x6 *)
  w 0x6f7a04a5; (* 0x083c: ushr v5.2d, v5.2d, #6 *)
  w 0x9bc67def; (* 0x0840: umulh x15, x15, x6 *)
  w 0x4ee684a5; (* 0x0844: add v5.2d, v5.2d, v6.2d *)
  w 0xa9294450; (* 0x0848: stp x16, x17, [x2, #-368] *)
  w 0xa92a3c4e; (* 0x084c: stp x14, x15, [x2, #-352] *)
  w 0x6f7a04e7; (* 0x0850: ushr v7.2d, v7.2d, #6 *)
  w 0xa9413c0e; (* 0x0854: ldp x14, x15, [x0, #16] *)
  w 0x9b077dd0; (* 0x0858: mul x16, x14, x7 *)
  w 0x4ee884e7; (* 0x085c: add v7.2d, v7.2d, v8.2d *)
  w 0x9bc77dce; (* 0x0860: umulh x14, x14, x7 *)
  w 0x6f7a0529; (* 0x0864: ushr v9.2d, v9.2d, #6 *)
  w 0x9b087df1; (* 0x0868: mul x17, x15, x8 *)
  w 0x9bc87def; (* 0x086c: umulh x15, x15, x8 *)
  w 0x4eea8529; (* 0x0870: add v9.2d, v9.2d, v10.2d *)
  w 0xa92b4450; (* 0x0874: stp x16, x17, [x2, #-336] *)
  w 0x6f7a056b; (* 0x0878: ushr v11.2d, v11.2d, #6 *)
  w 0xa92c3c4e; (* 0x087c: stp x14, x15, [x2, #-320] *)
  w 0xa9423c0e; (* 0x0880: ldp x14, x15, [x0, #32] *)
  w 0x4eec856b; (* 0x0884: add v11.2d, v11.2d, v12.2d *)
  w 0x9b097dd0; (* 0x0888: mul x16, x14, x9 *)
  w 0x6ef745ae; (* 0x088c: ushl v14.2d, v13.2d, v23.2d *)
  w 0x9bc97dce; (* 0x0890: umulh x14, x14, x9 *)
  w 0x9b0a7df1; (* 0x0894: mul x17, x15, x10 *)
  w 0x4ef9bdce; (* 0x0898: addp v14.2d, v14.2d, v25.2d *)
  w 0x9bca7def; (* 0x089c: umulh x15, x15, x10 *)
  w 0xa92d4450; (* 0x08a0: stp x16, x17, [x2, #-304] *)
  w 0x4ed979ad; (* 0x08a4: zip2 v13.2d, v13.2d, v25.2d *)
  w 0xa92e3c4e; (* 0x08a8: stp x14, x15, [x2, #-288] *)
  w 0x4eee856b; (* 0x08ac: add v11.2d, v11.2d, v14.2d *)
  w 0xa9433c0e; (* 0x08b0: ldp x14, x15, [x0, #48] *)
  w 0x9b0b7dd0; (* 0x08b4: mul x16, x14, x11 *)
  w 0x4eeb852f; (* 0x08b8: add v15.2d, v9.2d, v11.2d *)
  w 0x9bcb7dce; (* 0x08bc: umulh x14, x14, x11 *)
  w 0x4ee984e7; (* 0x08c0: add v7.2d, v7.2d, v9.2d *)
  w 0x9b0c7df1; (* 0x08c4: mul x17, x15, x12 *)
  w 0x9bcc7def; (* 0x08c8: umulh x15, x15, x12 *)
  w 0x4eeb84e7; (* 0x08cc: add v7.2d, v7.2d, v11.2d *)
  w 0xa92f4450; (* 0x08d0: stp x16, x17, [x2, #-272] *)
  w 0xa9303c4e; (* 0x08d4: stp x14, x15, [x2, #-256] *)
  w 0x4ee784a5; (* 0x08d8: add v5.2d, v5.2d, v7.2d *)
  w 0xf940200e; (* 0x08dc: ldr x14, [x0, #64] *)
  w 0x4ee5bca9; (* 0x08e0: addp v9.2d, v5.2d, v5.2d *)
  w 0x9b0d7dcf; (* 0x08e4: mul x15, x14, x13 *)
  w 0x9bcd7dce; (* 0x08e8: umulh x14, x14, x13 *)
  w 0x6e1940a5; (* 0x08ec: ext v5.16b, v5.16b, v25.16b, #8 *)
  w 0xa931384f; (* 0x08f0: stp x15, x14, [x2, #-240] *)
  w 0x4ee58525; (* 0x08f4: add v5.2d, v9.2d, v5.2d *)
  w 0xa9453c0e; (* 0x08f8: ldp x14, x15, [x0, #80] *)
  w 0xcb0500f0; (* 0x08fc: sub x16, x7, x5 *)
  w 0x4efb84a5; (* 0x0900: add v5.2d, v5.2d, v27.2d *)
  w 0x9b107dd1; (* 0x0904: mul x17, x14, x16 *)
  w 0x9b507dce; (* 0x0908: smulh x14, x14, x16 *)
  w 0x4ee784a7; (* 0x090c: add v7.2d, v5.2d, v7.2d *)
  w 0xcb060110; (* 0x0910: sub x16, x8, x6 *)
  w 0x4ee684e6; (* 0x0914: add v6.2d, v7.2d, v6.2d *)
  w 0x9b107df3; (* 0x0918: mul x19, x15, x16 *)
  w 0x9b507def; (* 0x091c: smulh x15, x15, x16 *)
  w 0x4eef84a7; (* 0x0920: add v7.2d, v5.2d, v15.2d *)
  w 0xa94a5010; (* 0x0924: ldp x16, x20, [x0, #160] *)
  w 0x4ee884e7; (* 0x0928: add v7.2d, v7.2d, v8.2d *)
  w 0xcb090175; (* 0x092c: sub x21, x11, x9 *)
  w 0x9b157e16; (* 0x0930: mul x22, x16, x21 *)
  w 0x4eeb84a8; (* 0x0934: add v8.2d, v5.2d, v11.2d *)
  w 0x9b557e10; (* 0x0938: smulh x16, x16, x21 *)
  w 0xcb0a0195; (* 0x093c: sub x21, x12, x10 *)
  w 0x4eea8508; (* 0x0940: add v8.2d, v8.2d, v10.2d *)
  w 0x9b157e97; (* 0x0944: mul x23, x20, x21 *)
  w 0x4eee84a9; (* 0x0948: add v9.2d, v5.2d, v14.2d *)
  w 0x9b557e94; (* 0x094c: smulh x20, x20, x21 *)
  w 0xa9325c51; (* 0x0950: stp x17, x23, [x2, #-224] *)
  w 0x4eec8529; (* 0x0954: add v9.2d, v9.2d, v12.2d *)
  w 0xa933504e; (* 0x0958: stp x14, x20, [x2, #-208] *)
  w 0x4efa8529; (* 0x095c: add v9.2d, v9.2d, v26.2d *)
  w 0xa94b440e; (* 0x0960: ldp x14, x17, [x0, #176] *)
  w 0xcb0501b4; (* 0x0964: sub x20, x13, x5 *)
  w 0x4ed938a5; (* 0x0968: zip1 v5.2d, v5.2d, v25.2d *)
  w 0x9b147dd5; (* 0x096c: mul x21, x14, x20 *)
  w 0x9b547dce; (* 0x0970: smulh x14, x14, x20 *)
  w 0x4eed84a5; (* 0x0974: add v5.2d, v5.2d, v13.2d *)
  w 0xcb0601b4; (* 0x0978: sub x20, x13, x6 *)
  w 0x6f7d1406; (* 0x097c: usra v6.2d, v0.2d, #3 *)
  w 0x9b147e37; (* 0x0980: mul x23, x17, x20 *)
  w 0x9b547e31; (* 0x0984: smulh x17, x17, x20 *)
  w 0x6f7d1427; (* 0x0988: usra v7.2d, v1.2d, #3 *)
  w 0xa9345857; (* 0x098c: stp x23, x22, [x2, #-192] *)
  w 0x6f7d1448; (* 0x0990: usra v8.2d, v2.2d, #3 *)
  w 0xa9354051; (* 0x0994: stp x17, x16, [x2, #-176] *)
  w 0xa9474410; (* 0x0998: ldp x16, x17, [x0, #112] *)
  w 0x6f7d1469; (* 0x099c: usra v9.2d, v3.2d, #3 *)
  w 0xcb050174; (* 0x09a0: sub x20, x11, x5 *)
  w 0x6f7d1485; (* 0x09a4: usra v5.2d, v4.2d, #3 *)
  w 0x9b147e16; (* 0x09a8: mul x22, x16, x20 *)
  w 0x9b547e10; (* 0x09ac: smulh x16, x16, x20 *)
  w 0xad7b2c6a; (* 0x09b0: ldp q10, q11, [x3, #-160] *)
  w 0xcb060194; (* 0x09b4: sub x20, x12, x6 *)
  w 0x9b147e37; (* 0x09b8: mul x23, x17, x20 *)
  w 0xad44346c; (* 0x09bc: ldp q12, q13, [x3, #128] *)
  w 0x9b547e31; (* 0x09c0: smulh x17, x17, x20 *)
  w 0x6f7a054a; (* 0x09c4: ushr v10.2d, v10.2d, #6 *)
  w 0xa9365c55; (* 0x09c8: stp x21, x23, [x2, #-160] *)
  w 0xa937444e; (* 0x09cc: stp x14, x17, [x2, #-144] *)
  w 0x6f7a158a; (* 0x09d0: usra v10.2d, v12.2d, #6 *)
  w 0xa94e440e; (* 0x09d4: ldp x14, x17, [x0, #224] *)
  w 0x4eed856b; (* 0x09d8: add v11.2d, v11.2d, v13.2d *)
  w 0xcb0b01b4; (* 0x09dc: sub x20, x13, x11 *)
  w 0x9b147dd5; (* 0x09e0: mul x21, x14, x20 *)
  w 0x4eebbd4a; (* 0x09e4: addp v10.2d, v10.2d, v11.2d *)
  w 0x9b547dce; (* 0x09e8: smulh x14, x14, x20 *)
  w 0xa9385453; (* 0x09ec: stp x19, x21, [x2, #-128] *)
  w 0xad7a306b; (* 0x09f0: ldp q11, q12, [x3, #-192] *)
  w 0xa939384f; (* 0x09f4: stp x15, x14, [x2, #-112] *)
  w 0x6f7a056b; (* 0x09f8: ushr v11.2d, v11.2d, #6 *)
  w 0xcb0c01ae; (* 0x09fc: sub x14, x13, x12 *)
  w 0x9b0e7e2f; (* 0x0a00: mul x15, x17, x14 *)
  w 0xad45386d; (* 0x0a04: ldp q13, q14, [x3, #160] *)
  w 0x9b4e7e2e; (* 0x0a08: smulh x14, x17, x14 *)
  w 0x6f7a15ab; (* 0x0a0c: usra v11.2d, v13.2d, #6 *)
  w 0xa9514c11; (* 0x0a10: ldp x17, x19, [x0, #272] *)
  w 0xcb050194; (* 0x0a14: sub x20, x12, x5 *)
  w 0x4eeb84c6; (* 0x0a18: add v6.2d, v6.2d, v11.2d *)
  w 0x9b147e35; (* 0x0a1c: mul x21, x17, x20 *)
  w 0x9b547e31; (* 0x0a20: smulh x17, x17, x20 *)
  w 0xad46346b; (* 0x0a24: ldp q11, q13, [x3, #192] *)
  w 0xa93a5456; (* 0x0a28: stp x22, x21, [x2, #-96] *)
  w 0x6f7a056b; (* 0x0a2c: ushr v11.2d, v11.2d, #6 *)
  w 0xa93b4450; (* 0x0a30: stp x16, x17, [x2, #-80] *)
  w 0xcb060170; (* 0x0a34: sub x16, x11, x6 *)
  w 0xad49406f; (* 0x0a38: ldp q15, q16, [x3, #288] *)
  w 0x9b107e71; (* 0x0a3c: mul x17, x19, x16 *)
  w 0x6f7a15eb; (* 0x0a40: usra v11.2d, v15.2d, #6 *)
  w 0x9b507e70; (* 0x0a44: smulh x16, x19, x16 *)
  w 0xa93c444f; (* 0x0a48: stp x15, x17, [x2, #-64] *)
  w 0x4eeb84c6; (* 0x0a4c: add v6.2d, v6.2d, v11.2d *)
  w 0xa93d404e; (* 0x0a50: stp x14, x16, [x2, #-48] *)
  w 0xa9463c0e; (* 0x0a54: ldp x14, x15, [x0, #96] *)
  w 0xad793c6b; (* 0x0a58: ldp q11, q15, [x3, #-224] *)
  w 0xcb050130; (* 0x0a5c: sub x16, x9, x5 *)
  w 0x6f7a156c; (* 0x0a60: usra v12.2d, v11.2d, #6 *)
  w 0x9b107dd1; (* 0x0a64: mul x17, x14, x16 *)
  w 0x9b507dce; (* 0x0a68: smulh x14, x14, x16 *)
  w 0xad41446b; (* 0x0a6c: ldp q11, q17, [x3, #32] *)
  w 0xcb060150; (* 0x0a70: sub x16, x10, x6 *)
  w 0x6f7a156e; (* 0x0a74: usra v14.2d, v11.2d, #6 *)
  w 0x9b107df3; (* 0x0a78: mul x19, x15, x16 *)
  w 0x9b507def; (* 0x0a7c: smulh x15, x15, x16 *)
  w 0x4eee858b; (* 0x0a80: add v11.2d, v12.2d, v14.2d *)
  w 0xa9505010; (* 0x0a84: ldp x16, x20, [x0, #256] *)
  w 0xcb050155; (* 0x0a88: sub x21, x10, x5 *)
  w 0x4eeb84e7; (* 0x0a8c: add v7.2d, v7.2d, v11.2d *)
  w 0x9b157e16; (* 0x0a90: mul x22, x16, x21 *)
  w 0xad47306b; (* 0x0a94: ldp q11, q12, [x3, #224] *)
  w 0x9b557e10; (* 0x0a98: smulh x16, x16, x21 *)
  w 0xa93e5851; (* 0x0a9c: stp x17, x22, [x2, #-32] *)
  w 0x6f7a156d; (* 0x0aa0: usra v13.2d, v11.2d, #6 *)
  w 0xa93f404e; (* 0x0aa4: stp x14, x16, [x2, #-16] *)
  w 0xad48386b; (* 0x0aa8: ldp q11, q14, [x3, #256] *)
  w 0xcb06012e; (* 0x0aac: sub x14, x9, x6 *)
  w 0x9b0e7e90; (* 0x0ab0: mul x16, x20, x14 *)
  w 0x6f7a1570; (* 0x0ab4: usra v16.2d, v11.2d, #6 *)
  w 0x9b4e7e8e; (* 0x0ab8: smulh x14, x20, x14 *)
  w 0x4ef085ab; (* 0x0abc: add v11.2d, v13.2d, v16.2d *)
  w 0xa94d5011; (* 0x0ac0: ldp x17, x20, [x0, #208] *)
  w 0xcb0901b5; (* 0x0ac4: sub x21, x13, x9 *)
  w 0x4eeb84e7; (* 0x0ac8: add v7.2d, v7.2d, v11.2d *)
  w 0x9b157e36; (* 0x0acc: mul x22, x17, x21 *)
  w 0x9b557e31; (* 0x0ad0: smulh x17, x17, x21 *)
  w 0xad7c346b; (* 0x0ad4: ldp q11, q13, [x3, #-128] *)
  w 0xcb0a01b5; (* 0x0ad8: sub x21, x13, x10 *)
  w 0x6f7a156f; (* 0x0adc: usra v15.2d, v11.2d, #6 *)
  w 0x9b157e97; (* 0x0ae0: mul x23, x20, x21 *)
  w 0x9b557e94; (* 0x0ae4: smulh x20, x20, x21 *)
  w 0xad7f406b; (* 0x0ae8: ldp q11, q16, [x3, #-32] *)
  w 0xa9004057; (* 0x0aec: stp x23, x16, [x2] *)
  w 0x6f7a1571; (* 0x0af0: usra v17.2d, v11.2d, #6 *)
  w 0xa9013854; (* 0x0af4: stp x20, x14, [x2, #16] *)
  w 0xa94c400e; (* 0x0af8: ldp x14, x16, [x0, #192] *)
  w 0x4ef185eb; (* 0x0afc: add v11.2d, v15.2d, v17.2d *)
  w 0xcb0701b4; (* 0x0b00: sub x20, x13, x7 *)
  w 0x9b147dd5; (* 0x0b04: mul x21, x14, x20 *)
  w 0x4eeb8508; (* 0x0b08: add v8.2d, v8.2d, v11.2d *)
  w 0x9b547dce; (* 0x0b0c: smulh x14, x14, x20 *)
  w 0xad403c6b; (* 0x0b10: ldp q11, q15, [x3] *)
  w 0xcb0801ad; (* 0x0b14: sub x13, x13, x8 *)
  w 0x9b0d7e14; (* 0x0b18: mul x20, x16, x13 *)
  w 0x6f7a156c; (* 0x0b1c: usra v12.2d, v11.2d, #6 *)
  w 0x9b4d7e0d; (* 0x0b20: smulh x13, x16, x13 *)
  w 0xad4a446b; (* 0x0b24: ldp q11, q17, [x3, #320] *)
  w 0xa9025854; (* 0x0b28: stp x20, x22, [x2, #32] *)
  w 0xa903444d; (* 0x0b2c: stp x13, x17, [x2, #48] *)
  w 0x6f7a156e; (* 0x0b30: usra v14.2d, v11.2d, #6 *)
  w 0xa952400d; (* 0x0b34: ldp x13, x16, [x0, #288] *)
  w 0xcb070151; (* 0x0b38: sub x17, x10, x7 *)
  w 0x4eee858b; (* 0x0b3c: add v11.2d, v12.2d, v14.2d *)
  w 0x9b117db4; (* 0x0b40: mul x20, x13, x17 *)
  w 0x4eeb8508; (* 0x0b44: add v8.2d, v8.2d, v11.2d *)
  w 0x9b517dad; (* 0x0b48: smulh x13, x13, x17 *)
  w 0xa9045053; (* 0x0b4c: stp x19, x20, [x2, #64] *)
  w 0xad7d306b; (* 0x0b50: ldp q11, q12, [x3, #-96] *)
  w 0xa905344f; (* 0x0b54: stp x15, x13, [x2, #80] *)
  w 0x6f7a156d; (* 0x0b58: usra v13.2d, v11.2d, #6 *)
  w 0xcb08012d; (* 0x0b5c: sub x13, x9, x8 *)
  w 0x9b0d7e0f; (* 0x0b60: mul x15, x16, x13 *)
  w 0xad7e386b; (* 0x0b64: ldp q11, q14, [x3, #-64] *)
  w 0x9b4d7e0d; (* 0x0b68: smulh x13, x16, x13 *)
  w 0xa9484410; (* 0x0b6c: ldp x16, x17, [x0, #128] *)
  w 0x6f7a1570; (* 0x0b70: usra v16.2d, v11.2d, #6 *)
  w 0xcb070133; (* 0x0b74: sub x19, x9, x7 *)
  w 0x4eee858b; (* 0x0b78: add v11.2d, v12.2d, v14.2d *)
  w 0x9b137e14; (* 0x0b7c: mul x20, x16, x19 *)
  w 0x9b537e10; (* 0x0b80: smulh x16, x16, x19 *)
  w 0x4ef085ac; (* 0x0b84: add v12.2d, v13.2d, v16.2d *)
  w 0xa9063c54; (* 0x0b88: stp x20, x15, [x2, #96] *)
  w 0x4eec8529; (* 0x0b8c: add v9.2d, v9.2d, v12.2d *)
  w 0xa9073450; (* 0x0b90: stp x16, x13, [x2, #112] *)
  w 0xcb08014d; (* 0x0b94: sub x13, x10, x8 *)
  w 0xad42346c; (* 0x0b98: ldp q12, q13, [x3, #64] *)
  w 0x9b0d7e2f; (* 0x0b9c: mul x15, x17, x13 *)
  w 0x6f7a158f; (* 0x0ba0: usra v15.2d, v12.2d, #6 *)
  w 0x9b4d7e2d; (* 0x0ba4: smulh x13, x17, x13 *)
  w 0xa9494410; (* 0x0ba8: ldp x16, x17, [x0, #144] *)
  w 0x4eed856b; (* 0x0bac: add v11.2d, v11.2d, v13.2d *)
  w 0xcb070173; (* 0x0bb0: sub x19, x11, x7 *)
  w 0x9b137e14; (* 0x0bb4: mul x20, x16, x19 *)
  w 0xad43346c; (* 0x0bb8: ldp q12, q13, [x3, #96] *)
  w 0x9b537e10; (* 0x0bbc: smulh x16, x16, x19 *)
  w 0x6f7a1591; (* 0x0bc0: usra v17.2d, v12.2d, #6 *)
  w 0xa908504f; (* 0x0bc4: stp x15, x20, [x2, #128] *)
  w 0xa909404d; (* 0x0bc8: stp x13, x16, [x2, #144] *)
  w 0x4eed856b; (* 0x0bcc: add v11.2d, v11.2d, v13.2d *)
  w 0xcb08018d; (* 0x0bd0: sub x13, x12, x8 *)
  w 0x4ef185ec; (* 0x0bd4: add v12.2d, v15.2d, v17.2d *)
  w 0x9b0d7e2f; (* 0x0bd8: mul x15, x17, x13 *)
  w 0x9b4d7e2d; (* 0x0bdc: smulh x13, x17, x13 *)
  w 0x4eec8529; (* 0x0be0: add v9.2d, v9.2d, v12.2d *)
  w 0xa9534410; (* 0x0be4: ldp x16, x17, [x0, #304] *)
  w 0xcb070193; (* 0x0be8: sub x19, x12, x7 *)
  w 0x4eca796c; (* 0x0bec: zip2 v12.2d, v11.2d, v10.2d *)
  w 0x9b137e14; (* 0x0bf0: mul x20, x16, x19 *)
  w 0x6ef8458c; (* 0x0bf4: ushl v12.2d, v12.2d, v24.2d *)
  w 0x9b537e10; (* 0x0bf8: smulh x16, x16, x19 *)
  w 0xa90a5454; (* 0x0bfc: stp x20, x21, [x2, #160] *)
  w 0x4eec84c6; (* 0x0c00: add v6.2d, v6.2d, v12.2d *)
  w 0xa90b3850; (* 0x0c04: stp x16, x14, [x2, #176] *)
  w 0x4eea856a; (* 0x0c08: add v10.2d, v11.2d, v10.2d *)
  w 0xcb08016e; (* 0x0c0c: sub x14, x11, x8 *)
  w 0x9b0e7e30; (* 0x0c10: mul x16, x17, x14 *)
  w 0x4ee58545; (* 0x0c14: add v5.2d, v10.2d, v5.2d *)
  w 0x9b4e7e2e; (* 0x0c18: smulh x14, x17, x14 *)
  w 0xa90c3c50; (* 0x0c1c: stp x16, x15, [x2, #192] *)
  w 0x4e3f1cca; (* 0x0c20: and v10.16b, v6.16b, v31.16b *)
  w 0xa90d344e; (* 0x0c24: stp x14, x13, [x2, #208] *)
  w 0x4e3f1ceb; (* 0x0c28: and v11.16b, v7.16b, v31.16b *)
  w 0xa94f380d; (* 0x0c2c: ldp x13, x14, [x0, #240] *)
  w 0xcb05010f; (* 0x0c30: sub x15, x8, x5 *)
  w 0x4e3f1d0c; (* 0x0c34: and v12.16b, v8.16b, v31.16b *)
  w 0x9b0f7db0; (* 0x0c38: mul x16, x13, x15 *)
  w 0x4e3e1d2d; (* 0x0c3c: and v13.16b, v9.16b, v30.16b *)
  w 0x9b4f7dad; (* 0x0c40: smulh x13, x13, x15 *)
  w 0xcb0600ef; (* 0x0c44: sub x15, x7, x6 *)
  w 0x4e3d1cae; (* 0x0c48: and v14.16b, v5.16b, v29.16b *)
  w 0x9b0f7dd1; (* 0x0c4c: mul x17, x14, x15 *)
  w 0x9b4f7dce; (* 0x0c50: smulh x14, x14, x15 *)
  w 0x6f4604c6; (* 0x0c54: ushr v6.2d, v6.2d, #58 *)
  w 0xa9544c0f; (* 0x0c58: ldp x15, x19, [x0, #320] *)
  w 0x6f4604e7; (* 0x0c5c: ushr v7.2d, v7.2d, #58 *)
  w 0xcb090194; (* 0x0c60: sub x20, x12, x9 *)
  w 0x9b147df5; (* 0x0c64: mul x21, x15, x20 *)
  w 0x6f460508; (* 0x0c68: ushr v8.2d, v8.2d, #58 *)
  w 0x9b547def; (* 0x0c6c: smulh x15, x15, x20 *)
  w 0x6efc4529; (* 0x0c70: ushl v9.2d, v9.2d, v28.2d *)
  w 0xa90e4055; (* 0x0c74: stp x21, x16, [x2, #224] *)
  w 0xa90f344f; (* 0x0c78: stp x15, x13, [x2, #240] *)
  w 0x6f4604a5; (* 0x0c7c: ushr v5.2d, v5.2d, #58 *)
  w 0xcb0a016d; (* 0x0c80: sub x13, x11, x10 *)
  w 0x9b0d7e6f; (* 0x0c84: mul x15, x19, x13 *)
  w 0x6e054125; (* 0x0c88: ext v5.16b, v9.16b, v5.16b, #8 *)
  w 0x9b4d7e6d; (* 0x0c8c: smulh x13, x19, x13 *)
  w 0x4ee58545; (* 0x0c90: add v5.2d, v10.2d, v5.2d *)
  w 0xa910444f; (* 0x0c94: stp x15, x17, [x2, #256] *)
  w 0xa911384d; (* 0x0c98: stp x13, x14, [x2, #272] *)
  w 0x4ee68566; (* 0x0c9c: add v6.2d, v11.2d, v6.2d *)
  w 0xa955380d; (* 0x0ca0: ldp x13, x14, [x0, #336] *)
  w 0x4ee78587; (* 0x0ca4: add v7.2d, v12.2d, v7.2d *)
  w 0xcb0500c5; (* 0x0ca8: sub x5, x6, x5 *)
  w 0x9b057da6; (* 0x0cac: mul x6, x13, x5 *)
  w 0x4ee885a8; (* 0x0cb0: add v8.2d, v13.2d, v8.2d *)
  w 0x9b457da5; (* 0x0cb4: smulh x5, x13, x5 *)
  w 0x4ee985c9; (* 0x0cb8: add v9.2d, v14.2d, v9.2d *)
  w 0xcb070107; (* 0x0cbc: sub x7, x8, x7 *)
  w 0x9b077dc8; (* 0x0cc0: mul x8, x14, x7 *)
  w 0x4f4354a5; (* 0x0cc4: shl v5.2d, v5.2d, #3 *)
  w 0x9b477dc7; (* 0x0cc8: smulh x7, x14, x7 *)
  w 0xa956380d; (* 0x0ccc: ldp x13, x14, [x0, #352] *)
  w 0x4f4354c6; (* 0x0cd0: shl v6.2d, v6.2d, #3 *)
  w 0xcb090149; (* 0x0cd4: sub x9, x10, x9 *)
  w 0x4f4354e7; (* 0x0cd8: shl v7.2d, v7.2d, #3 *)
  w 0x9b097daa; (* 0x0cdc: mul x10, x13, x9 *)
  w 0x9b497da9; (* 0x0ce0: smulh x9, x13, x9 *)
  w 0x4f435508; (* 0x0ce4: shl v8.2d, v8.2d, #3 *)
  w 0xa912184a; (* 0x0ce8: stp x10, x6, [x2, #288] *)
  w 0x4f435529; (* 0x0cec: shl v9.2d, v9.2d, #3 *)
  w 0xa9131449; (* 0x0cf0: stp x9, x5, [x2, #304] *)
  w 0xcb0b0185; (* 0x0cf4: sub x5, x12, x11 *)
  w 0xad001885; (* 0x0cf8: stp q5, q6, [x4] *)
  w 0x9b057dc6; (* 0x0cfc: mul x6, x14, x5 *)
  w 0x9b457dc5; (* 0x0d00: smulh x5, x14, x5 *)
  w 0xad012087; (* 0x0d04: stp q7, q8, [x4, #32] *)
  w 0xa9142046; (* 0x0d08: stp x6, x8, [x2, #320] *)
  w 0x3d801089; (* 0x0d0c: str q9, [x4, #64] *)
  w 0xa9151c45; (* 0x0d10: stp x5, x7, [x2, #336] *)
  w 0xd2760042; (* 0x0d14: eor x2, x2, #0x400 *)
  w 0xd65f03c0; (* 0x0d18: ret *)
  w 0xd503201f; (* 0x0d1c: nop *)
  w 0xd503201f; (* 0x0d20: nop *)
  w 0xd503201f; (* 0x0d24: nop *)
  w 0xd503201f; (* 0x0d28: nop *)
  w 0xd503201f; (* 0x0d2c: nop *)
  w 0xd503201f; (* 0x0d30: nop *)
  w 0xd503201f; (* 0x0d34: nop *)
  w 0xd503201f; (* 0x0d38: nop *)
  w 0xd503201f; (* 0x0d3c: nop *)
  w 0xd2760043; (* 0x0d40: eor x3, x2, #0x400 *)
  w 0xa9401825; (* 0x0d44: ldp x5, x6, [x1] *)
  w 0xad749865; (* 0x0d48: ldp q5, q6, [x3, #-368] *)
  w 0xa9412027; (* 0x0d4c: ldp x7, x8, [x1, #16] *)
  w 0xad75a067; (* 0x0d50: ldp q7, q8, [x3, #-336] *)
  w 0xa9422829; (* 0x0d54: ldp x9, x10, [x1, #32] *)
  w 0xa943302b; (* 0x0d58: ldp x11, x12, [x1, #48] *)
  w 0xad76a869; (* 0x0d5c: ldp q9, q10, [x3, #-304] *)
  w 0xf940202d; (* 0x0d60: ldr x13, [x1, #64] *)
  w 0xa9403c0e; (* 0x0d64: ldp x14, x15, [x0] *)
  w 0xad77b06b; (* 0x0d68: ldp q11, q12, [x3, #-272] *)
  w 0x9b057dd0; (* 0x0d6c: mul x16, x14, x5 *)
  w 0x3cd1006d; (* 0x0d70: ldur q13, [x3, #-240] *)
  w 0x9bc57dce; (* 0x0d74: umulh x14, x14, x5 *)
  w 0x9b067df1; (* 0x0d78: mul x17, x15, x6 *)
  w 0x6f7a04a5; (* 0x0d7c: ushr v5.2d, v5.2d, #6 *)
  w 0x9bc67def; (* 0x0d80: umulh x15, x15, x6 *)
  w 0xa9294450; (* 0x0d84: stp x16, x17, [x2, #-368] *)
  w 0x4ee684a5; (* 0x0d88: add v5.2d, v5.2d, v6.2d *)
  w 0xa92a3c4e; (* 0x0d8c: stp x14, x15, [x2, #-352] *)
  w 0x6f7a04e7; (* 0x0d90: ushr v7.2d, v7.2d, #6 *)
  w 0xa9413c0e; (* 0x0d94: ldp x14, x15, [x0, #16] *)
  w 0x9b077dd0; (* 0x0d98: mul x16, x14, x7 *)
  w 0x4ee884e7; (* 0x0d9c: add v7.2d, v7.2d, v8.2d *)
  w 0x9bc77dce; (* 0x0da0: umulh x14, x14, x7 *)
  w 0x9b087df1; (* 0x0da4: mul x17, x15, x8 *)
  w 0x6f7a0529; (* 0x0da8: ushr v9.2d, v9.2d, #6 *)
  w 0x9bc87def; (* 0x0dac: umulh x15, x15, x8 *)
  w 0x4eea8529; (* 0x0db0: add v9.2d, v9.2d, v10.2d *)
  w 0xa92b4450; (* 0x0db4: stp x16, x17, [x2, #-336] *)
  w 0xa92c3c4e; (* 0x0db8: stp x14, x15, [x2, #-320] *)
  w 0x6f7a056b; (* 0x0dbc: ushr v11.2d, v11.2d, #6 *)
  w 0xa9423c0e; (* 0x0dc0: ldp x14, x15, [x0, #32] *)
  w 0x9b097dd0; (* 0x0dc4: mul x16, x14, x9 *)
  w 0x4eec856b; (* 0x0dc8: add v11.2d, v11.2d, v12.2d *)
  w 0x9bc97dce; (* 0x0dcc: umulh x14, x14, x9 *)
  w 0x6ef745ae; (* 0x0dd0: ushl v14.2d, v13.2d, v23.2d *)
  w 0x9b0a7df1; (* 0x0dd4: mul x17, x15, x10 *)
  w 0x9bca7def; (* 0x0dd8: umulh x15, x15, x10 *)
  w 0x4ef9bdce; (* 0x0ddc: addp v14.2d, v14.2d, v25.2d *)
  w 0xa92d4450; (* 0x0de0: stp x16, x17, [x2, #-304] *)
  w 0xa92e3c4e; (* 0x0de4: stp x14, x15, [x2, #-288] *)
  w 0x4ed979ad; (* 0x0de8: zip2 v13.2d, v13.2d, v25.2d *)
  w 0xa9433c0e; (* 0x0dec: ldp x14, x15, [x0, #48] *)
  w 0x4eee856b; (* 0x0df0: add v11.2d, v11.2d, v14.2d *)
  w 0x9b0b7dd0; (* 0x0df4: mul x16, x14, x11 *)
  w 0x9bcb7dce; (* 0x0df8: umulh x14, x14, x11 *)
  w 0x4eeb852f; (* 0x0dfc: add v15.2d, v9.2d, v11.2d *)
  w 0x9b0c7df1; (* 0x0e00: mul x17, x15, x12 *)
  w 0x9bcc7def; (* 0x0e04: umulh x15, x15, x12 *)
  w 0x4ee984e7; (* 0x0e08: add v7.2d, v7.2d, v9.2d *)
  w 0xa92f4450; (* 0x0e0c: stp x16, x17, [x2, #-272] *)
  w 0x4eeb84e7; (* 0x0e10: add v7.2d, v7.2d, v11.2d *)
  w 0xa9303c4e; (* 0x0e14: stp x14, x15, [x2, #-256] *)
  w 0xf940200e; (* 0x0e18: ldr x14, [x0, #64] *)
  w 0x4ee784a5; (* 0x0e1c: add v5.2d, v5.2d, v7.2d *)
  w 0x9b0d7dcf; (* 0x0e20: mul x15, x14, x13 *)
  w 0x9bcd7dce; (* 0x0e24: umulh x14, x14, x13 *)
  w 0x4ee5bca9; (* 0x0e28: addp v9.2d, v5.2d, v5.2d *)
  w 0xa931384f; (* 0x0e2c: stp x15, x14, [x2, #-240] *)
  w 0x6e1940a5; (* 0x0e30: ext v5.16b, v5.16b, v25.16b, #8 *)
  w 0xa9453c0e; (* 0x0e34: ldp x14, x15, [x0, #80] *)
  w 0xcb0500f0; (* 0x0e38: sub x16, x7, x5 *)
  w 0x4ee58525; (* 0x0e3c: add v5.2d, v9.2d, v5.2d *)
  w 0x9b107dd1; (* 0x0e40: mul x17, x14, x16 *)
  w 0x9b507dce; (* 0x0e44: smulh x14, x14, x16 *)
  w 0x4efb84a5; (* 0x0e48: add v5.2d, v5.2d, v27.2d *)
  w 0xcb060110; (* 0x0e4c: sub x16, x8, x6 *)
  w 0x4ee784a7; (* 0x0e50: add v7.2d, v5.2d, v7.2d *)
  w 0x9b107df3; (* 0x0e54: mul x19, x15, x16 *)
  w 0x9b507def; (* 0x0e58: smulh x15, x15, x16 *)
  w 0x4ee684e6; (* 0x0e5c: add v6.2d, v7.2d, v6.2d *)
  w 0xa94a5010; (* 0x0e60: ldp x16, x20, [x0, #160] *)
  w 0xcb090175; (* 0x0e64: sub x21, x11, x9 *)
  w 0x4eef84a7; (* 0x0e68: add v7.2d, v5.2d, v15.2d *)
  w 0x9b157e16; (* 0x0e6c: mul x22, x16, x21 *)
  w 0x4ee884e7; (* 0x0e70: add v7.2d, v7.2d, v8.2d *)
  w 0x9b557e10; (* 0x0e74: smulh x16, x16, x21 *)
  w 0xcb0a0195; (* 0x0e78: sub x21, x12, x10 *)
  w 0x4eeb84a8; (* 0x0e7c: add v8.2d, v5.2d, v11.2d *)
  w 0x9b157e97; (* 0x0e80: mul x23, x20, x21 *)
  w 0x9b557e94; (* 0x0e84: smulh x20, x20, x21 *)
  w 0x4eea8508; (* 0x0e88: add v8.2d, v8.2d, v10.2d *)
  w 0xa9325c51; (* 0x0e8c: stp x17, x23, [x2, #-224] *)
  w 0x4eee84a9; (* 0x0e90: add v9.2d, v5.2d, v14.2d *)
  w 0xa933504e; (* 0x0e94: stp x14, x20, [x2, #-208] *)
  w 0xa94b440e; (* 0x0e98: ldp x14, x17, [x0, #176] *)
  w 0x4eec8529; (* 0x0e9c: add v9.2d, v9.2d, v12.2d *)
  w 0xcb0501b4; (* 0x0ea0: sub x20, x13, x5 *)
  w 0x9b147dd5; (* 0x0ea4: mul x21, x14, x20 *)
  w 0x4efa8529; (* 0x0ea8: add v9.2d, v9.2d, v26.2d *)
  w 0x9b547dce; (* 0x0eac: smulh x14, x14, x20 *)
  w 0x4ed938a5; (* 0x0eb0: zip1 v5.2d, v5.2d, v25.2d *)
  w 0xcb0601b4; (* 0x0eb4: sub x20, x13, x6 *)
  w 0x9b147e37; (* 0x0eb8: mul x23, x17, x20 *)
  w 0x4eed84a5; (* 0x0ebc: add v5.2d, v5.2d, v13.2d *)
  w 0x9b547e31; (* 0x0ec0: smulh x17, x17, x20 *)
  w 0xa9345857; (* 0x0ec4: stp x23, x22, [x2, #-192] *)
  w 0xad7b2c6a; (* 0x0ec8: ldp q10, q11, [x3, #-160] *)
  w 0xa9354051; (* 0x0ecc: stp x17, x16, [x2, #-176] *)
  w 0xad44346c; (* 0x0ed0: ldp q12, q13, [x3, #128] *)
  w 0xa9474410; (* 0x0ed4: ldp x16, x17, [x0, #112] *)
  w 0xcb050174; (* 0x0ed8: sub x20, x11, x5 *)
  w 0x6f7a054a; (* 0x0edc: ushr v10.2d, v10.2d, #6 *)
  w 0x9b147e16; (* 0x0ee0: mul x22, x16, x20 *)
  w 0x9b547e10; (* 0x0ee4: smulh x16, x16, x20 *)
  w 0x6f7a158a; (* 0x0ee8: usra v10.2d, v12.2d, #6 *)
  w 0xcb060194; (* 0x0eec: sub x20, x12, x6 *)
  w 0x4eed856b; (* 0x0ef0: add v11.2d, v11.2d, v13.2d *)
  w 0x9b147e37; (* 0x0ef4: mul x23, x17, x20 *)
  w 0x9b547e31; (* 0x0ef8: smulh x17, x17, x20 *)
  w 0x4eebbd4a; (* 0x0efc: addp v10.2d, v10.2d, v11.2d *)
  w 0xa9365c55; (* 0x0f00: stp x21, x23, [x2, #-160] *)
  w 0xad7a306b; (* 0x0f04: ldp q11, q12, [x3, #-192] *)
  w 0xa937444e; (* 0x0f08: stp x14, x17, [x2, #-144] *)
  w 0xa94e440e; (* 0x0f0c: ldp x14, x17, [x0, #224] *)
  w 0x6f7a056b; (* 0x0f10: ushr v11.2d, v11.2d, #6 *)
  w 0xcb0b01b4; (* 0x0f14: sub x20, x13, x11 *)
  w 0x9b147dd5; (* 0x0f18: mul x21, x14, x20 *)
  w 0xad45386d; (* 0x0f1c: ldp q13, q14, [x3, #160] *)
  w 0x9b547dce; (* 0x0f20: smulh x14, x14, x20 *)
  w 0x6f7a15ab; (* 0x0f24: usra v11.2d, v13.2d, #6 *)
  w 0xa9385453; (* 0x0f28: stp x19, x21, [x2, #-128] *)
  w 0xa939384f; (* 0x0f2c: stp x15, x14, [x2, #-112] *)
  w 0x4eeb84c6; (* 0x0f30: add v6.2d, v6.2d, v11.2d *)
  w 0xcb0c01ae; (* 0x0f34: sub x14, x13, x12 *)
  w 0x9b0e7e2f; (* 0x0f38: mul x15, x17, x14 *)
  w 0xad46346b; (* 0x0f3c: ldp q11, q13, [x3, #192] *)
  w 0x9b4e7e2e; (* 0x0f40: smulh x14, x17, x14 *)
  w 0x6f7a056b; (* 0x0f44: ushr v11.2d, v11.2d, #6 *)
  w 0xa9514c11; (* 0x0f48: ldp x17, x19, [x0, #272] *)
  w 0xcb050194; (* 0x0f4c: sub x20, x12, x5 *)
  w 0xad49406f; (* 0x0f50: ldp q15, q16, [x3, #288] *)
  w 0x9b147e35; (* 0x0f54: mul x21, x17, x20 *)
  w 0x9b547e31; (* 0x0f58: smulh x17, x17, x20 *)
  w 0x6f7a15eb; (* 0x0f5c: usra v11.2d, v15.2d, #6 *)
  w 0xa93a5456; (* 0x0f60: stp x22, x21, [x2, #-96] *)
  w 0x4eeb84c6; (* 0x0f64: add v6.2d, v6.2d, v11.2d *)
  w 0xa93b4450; (* 0x0f68: stp x16, x17, [x2, #-80] *)
  w 0xcb060170; (* 0x0f6c: sub x16, x11, x6 *)
  w 0xad793c6b; (* 0x0f70: ldp q11, q15, [x3, #-224] *)
  w 0x9b107e71; (* 0x0f74: mul x17, x19, x16 *)
  w 0x9b507e70; (* 0x0f78: smulh x16, x19, x16 *)
  w 0x6f7a156c; (* 0x0f7c: usra v12.2d, v11.2d, #6 *)
  w 0xa93c444f; (* 0x0f80: stp x15, x17, [x2, #-64] *)
  w 0xad41446b; (* 0x0f84: ldp q11, q17, [x3, #32] *)
  w 0xa93d404e; (* 0x0f88: stp x14, x16, [x2, #-48] *)
  w 0xa9463c0e; (* 0x0f8c: ldp x14, x15, [x0, #96] *)
  w 0x6f7a156e; (* 0x0f90: usra v14.2d, v11.2d, #6 *)
  w 0xcb050130; (* 0x0f94: sub x16, x9, x5 *)
  w 0x9b107dd1; (* 0x0f98: mul x17, x14, x16 *)
  w 0x4eee858b; (* 0x0f9c: add v11.2d, v12.2d, v14.2d *)
  w 0x9b507dce; (* 0x0fa0: smulh x14, x14, x16 *)
  w 0x4eeb84e7; (* 0x0fa4: add v7.2d, v7.2d, v11.2d *)
  w 0xcb060150; (* 0x0fa8: sub x16, x10, x6 *)
  w 0x9b107df3; (* 0x0fac: mul x19, x15, x16 *)
  w 0xad47306b; (* 0x0fb0: ldp q11, q12, [x3, #224] *)
  w 0x9b507def; (* 0x0fb4: smulh x15, x15, x16 *)
  w 0xa9505010; (* 0x0fb8: ldp x16, x20, [x0, #256] *)
  w 0x6f7a156d; (* 0x0fbc: usra v13.2d, v11.2d, #6 *)
  w 0xcb050155; (* 0x0fc0: sub x21, x10, x5 *)
  w 0xad48386b; (* 0x0fc4: ldp q11, q14, [x3, #256] *)
  w 0x9b157e16; (* 0x0fc8: mul x22, x16, x21 *)
  w 0x9b557e10; (* 0x0fcc: smulh x16, x16, x21 *)
  w 0x6f7a1570; (* 0x0fd0: usra v16.2d, v11.2d, #6 *)
  w 0xa93e5851; (* 0x0fd4: stp x17, x22, [x2, #-32] *)
  w 0xa93f404e; (* 0x0fd8: stp x14, x16, [x2, #-16] *)
  w 0x4ef085ab; (* 0x0fdc: add v11.2d, v13.2d, v16.2d *)
  w 0xcb06012e; (* 0x0fe0: sub x14, x9, x6 *)
  w 0x4eeb84e7; (* 0x0fe4: add v7.2d, v7.2d, v11.2d *)
  w 0x9b0e7e90; (* 0x0fe8: mul x16, x20, x14 *)
  w 0x9b4e7e8e; (* 0x0fec: smulh x14, x20, x14 *)
  w 0xad7c346b; (* 0x0ff0: ldp q11, q13, [x3, #-128] *)
  w 0xa94d5011; (* 0x0ff4: ldp x17, x20, [x0, #208] *)
  w 0xcb0901b5; (* 0x0ff8: sub x21, x13, x9 *)
  w 0x6f7a156f; (* 0x0ffc: usra v15.2d, v11.2d, #6 *)
  w 0x9b157e36; (* 0x1000: mul x22, x17, x21 *)
  w 0xad7f406b; (* 0x1004: ldp q11, q16, [x3, #-32] *)
  w 0x9b557e31; (* 0x1008: smulh x17, x17, x21 *)
  w 0xcb0a01b5; (* 0x100c: sub x21, x13, x10 *)
  w 0x6f7a1571; (* 0x1010: usra v17.2d, v11.2d, #6 *)
  w 0x9b157e97; (* 0x1014: mul x23, x20, x21 *)
  w 0x9b557e94; (* 0x1018: smulh x20, x20, x21 *)
  w 0x4ef185eb; (* 0x101c: add v11.2d, v15.2d, v17.2d *)
  w 0xa9004057; (* 0x1020: stp x23, x16, [x2] *)
  w 0x4eeb8508; (* 0x1024: add v8.2d, v8.2d, v11.2d *)
  w 0xa9013854; (* 0x1028: stp x20, x14, [x2, #16] *)
  w 0xa94c400e; (* 0x102c: ldp x14, x16, [x0, #192] *)
  w 0xad403c6b; (* 0x1030: ldp q11, q15, [x3] *)
  w 0xcb0701b4; (* 0x1034: sub x20, x13, x7 *)
  w 0x9b147dd5; (* 0x1038: mul x21, x14, x20 *)
  w 0x6f7a156c; (* 0x103c: usra v12.2d, v11.2d, #6 *)
  w 0x9b547dce; (* 0x1040: smulh x14, x14, x20 *)
  w 0xad4a446b; (* 0x1044: ldp q11, q17, [x3, #320] *)
  w 0xcb0801ad; (* 0x1048: sub x13, x13, x8 *)
  w 0x9b0d7e14; (* 0x104c: mul x20, x16, x13 *)
  w 0x6f7a156e; (* 0x1050: usra v14.2d, v11.2d, #6 *)
  w 0x9b4d7e0d; (* 0x1054: smulh x13, x16, x13 *)
  w 0xa9025854; (* 0x1058: stp x20, x22, [x2, #32] *)
  w 0x4eee858b; (* 0x105c: add v11.2d, v12.2d, v14.2d *)
  w 0xa903444d; (* 0x1060: stp x13, x17, [x2, #48] *)
  w 0x4eeb8508; (* 0x1064: add v8.2d, v8.2d, v11.2d *)
  w 0xa952400d; (* 0x1068: ldp x13, x16, [x0, #288] *)
  w 0xcb070151; (* 0x106c: sub x17, x10, x7 *)
  w 0xad7d306b; (* 0x1070: ldp q11, q12, [x3, #-96] *)
  w 0x9b117db4; (* 0x1074: mul x20, x13, x17 *)
  w 0x9b517dad; (* 0x1078: smulh x13, x13, x17 *)
  w 0x6f7a156d; (* 0x107c: usra v13.2d, v11.2d, #6 *)
  w 0xa9045053; (* 0x1080: stp x19, x20, [x2, #64] *)
  w 0xad7e386b; (* 0x1084: ldp q11, q14, [x3, #-64] *)
  w 0xa905344f; (* 0x1088: stp x15, x13, [x2, #80] *)
  w 0xcb08012d; (* 0x108c: sub x13, x9, x8 *)
  w 0x6f7a1570; (* 0x1090: usra v16.2d, v11.2d, #6 *)
  w 0x9b0d7e0f; (* 0x1094: mul x15, x16, x13 *)
  w 0x4eee858b; (* 0x1098: add v11.2d, v12.2d, v14.2d *)
  w 0x9b4d7e0d; (* 0x109c: smulh x13, x16, x13 *)
  w 0xa9484410; (* 0x10a0: ldp x16, x17, [x0, #128] *)
  w 0x4ef085ac; (* 0x10a4: add v12.2d, v13.2d, v16.2d *)
  w 0xcb070133; (* 0x10a8: sub x19, x9, x7 *)
  w 0x9b137e14; (* 0x10ac: mul x20, x16, x19 *)
  w 0x4eec8529; (* 0x10b0: add v9.2d, v9.2d, v12.2d *)
  w 0x9b537e10; (* 0x10b4: smulh x16, x16, x19 *)
  w 0xad42346c; (* 0x10b8: ldp q12, q13, [x3, #64] *)
  w 0xa9063c54; (* 0x10bc: stp x20, x15, [x2, #96] *)
  w 0xa9073450; (* 0x10c0: stp x16, x13, [x2, #112] *)
  w 0x6f7a158f; (* 0x10c4: usra v15.2d, v12.2d, #6 *)
  w 0xcb08014d; (* 0x10c8: sub x13, x10, x8 *)
  w 0x9b0d7e2f; (* 0x10cc: mul x15, x17, x13 *)
  w 0x4eed856b; (* 0x10d0: add v11.2d, v11.2d, v13.2d *)
  w 0x9b4d7e2d; (* 0x10d4: smulh x13, x17, x13 *)
  w 0xad43346c; (* 0x10d8: ldp q12, q13, [x3, #96] *)
  w 0xa9494410; (* 0x10dc: ldp x16, x17, [x0, #144] *)
  w 0xcb070173; (* 0x10e0: sub x19, x11, x7 *)
  w 0x6f7a1591; (* 0x10e4: usra v17.2d, v12.2d, #6 *)
  w 0x9b137e14; (* 0x10e8: mul x20, x16, x19 *)
  w 0x9b537e10; (* 0x10ec: smulh x16, x16, x19 *)
  w 0x4eed856b; (* 0x10f0: add v11.2d, v11.2d, v13.2d *)
  w 0xa908504f; (* 0x10f4: stp x15, x20, [x2, #128] *)
  w 0x4ef185ec; (* 0x10f8: add v12.2d, v15.2d, v17.2d *)
  w 0xa909404d; (* 0x10fc: stp x13, x16, [x2, #144] *)
  w 0xcb08018d; (* 0x1100: sub x13, x12, x8 *)
  w 0x4eec8529; (* 0x1104: add v9.2d, v9.2d, v12.2d *)
  w 0x9b0d7e2f; (* 0x1108: mul x15, x17, x13 *)
  w 0x9b4d7e2d; (* 0x110c: smulh x13, x17, x13 *)
  w 0x4eca796c; (* 0x1110: zip2 v12.2d, v11.2d, v10.2d *)
  w 0xa9534410; (* 0x1114: ldp x16, x17, [x0, #304] *)
  w 0x6ef8458c; (* 0x1118: ushl v12.2d, v12.2d, v24.2d *)
  w 0xcb070193; (* 0x111c: sub x19, x12, x7 *)
  w 0x9b137e14; (* 0x1120: mul x20, x16, x19 *)
  w 0x4eec84c6; (* 0x1124: add v6.2d, v6.2d, v12.2d *)
  w 0x9b537e10; (* 0x1128: smulh x16, x16, x19 *)
  w 0xa90a5454; (* 0x112c: stp x20, x21, [x2, #160] *)
  w 0x4eea856a; (* 0x1130: add v10.2d, v11.2d, v10.2d *)
  w 0xa90b3850; (* 0x1134: stp x16, x14, [x2, #176] *)
  w 0x4ee58545; (* 0x1138: add v5.2d, v10.2d, v5.2d *)
  w 0xcb08016e; (* 0x113c: sub x14, x11, x8 *)
  w 0x9b0e7e30; (* 0x1140: mul x16, x17, x14 *)
  w 0x4e3f1cca; (* 0x1144: and v10.16b, v6.16b, v31.16b *)
  w 0x9b4e7e2e; (* 0x1148: smulh x14, x17, x14 *)
  w 0xa90c3c50; (* 0x114c: stp x16, x15, [x2, #192] *)
  w 0x4e3f1ceb; (* 0x1150: and v11.16b, v7.16b, v31.16b *)
  w 0xa90d344e; (* 0x1154: stp x14, x13, [x2, #208] *)
  w 0x4e3f1d0c; (* 0x1158: and v12.16b, v8.16b, v31.16b *)
  w 0xa94f380d; (* 0x115c: ldp x13, x14, [x0, #240] *)
  w 0xcb05010f; (* 0x1160: sub x15, x8, x5 *)
  w 0x4e3e1d2d; (* 0x1164: and v13.16b, v9.16b, v30.16b *)
  w 0x9b0f7db0; (* 0x1168: mul x16, x13, x15 *)
  w 0x9b4f7dad; (* 0x116c: smulh x13, x13, x15 *)
  w 0x4e3d1cae; (* 0x1170: and v14.16b, v5.16b, v29.16b *)
  w 0xcb0600ef; (* 0x1174: sub x15, x7, x6 *)
  w 0x6f4604c6; (* 0x1178: ushr v6.2d, v6.2d, #58 *)
  w 0x9b0f7dd1; (* 0x117c: mul x17, x14, x15 *)
  w 0x9b4f7dce; (* 0x1180: smulh x14, x14, x15 *)
  w 0x6f4604e7; (* 0x1184: ushr v7.2d, v7.2d, #58 *)
  w 0xa9544c0f; (* 0x1188: ldp x15, x19, [x0, #320] *)
  w 0xcb090194; (* 0x118c: sub x20, x12, x9 *)
  w 0x6f460508; (* 0x1190: ushr v8.2d, v8.2d, #58 *)
  w 0x9b147df5; (* 0x1194: mul x21, x15, x20 *)
  w 0x6efc4529; (* 0x1198: ushl v9.2d, v9.2d, v28.2d *)
  w 0x9b547def; (* 0x119c: smulh x15, x15, x20 *)
  w 0xa90e4055; (* 0x11a0: stp x21, x16, [x2, #224] *)
  w 0x6f4604a5; (* 0x11a4: ushr v5.2d, v5.2d, #58 *)
  w 0xa90f344f; (* 0x11a8: stp x15, x13, [x2, #240] *)
  w 0xcb0a016d; (* 0x11ac: sub x13, x11, x10 *)
  w 0x6e054125; (* 0x11b0: ext v5.16b, v9.16b, v5.16b, #8 *)
  w 0x9b0d7e6f; (* 0x11b4: mul x15, x19, x13 *)
  w 0x4ee58545; (* 0x11b8: add v5.2d, v10.2d, v5.2d *)
  w 0x9b4d7e6d; (* 0x11bc: smulh x13, x19, x13 *)
  w 0xa910444f; (* 0x11c0: stp x15, x17, [x2, #256] *)
  w 0x4ee68566; (* 0x11c4: add v6.2d, v11.2d, v6.2d *)
  w 0xa911384d; (* 0x11c8: stp x13, x14, [x2, #272] *)
  w 0xa955380d; (* 0x11cc: ldp x13, x14, [x0, #336] *)
  w 0x4ee78587; (* 0x11d0: add v7.2d, v12.2d, v7.2d *)
  w 0xcb0500c5; (* 0x11d4: sub x5, x6, x5 *)
  w 0x4ee885a8; (* 0x11d8: add v8.2d, v13.2d, v8.2d *)
  w 0x9b057da6; (* 0x11dc: mul x6, x13, x5 *)
  w 0x9b457da5; (* 0x11e0: smulh x5, x13, x5 *)
  w 0x4ee985c9; (* 0x11e4: add v9.2d, v14.2d, v9.2d *)
  w 0xcb070107; (* 0x11e8: sub x7, x8, x7 *)
  w 0x9b077dc8; (* 0x11ec: mul x8, x14, x7 *)
  w 0x4f4354a5; (* 0x11f0: shl v5.2d, v5.2d, #3 *)
  w 0x9b477dc7; (* 0x11f4: smulh x7, x14, x7 *)
  w 0x4f4354c6; (* 0x11f8: shl v6.2d, v6.2d, #3 *)
  w 0xa956380d; (* 0x11fc: ldp x13, x14, [x0, #352] *)
  w 0xcb090149; (* 0x1200: sub x9, x10, x9 *)
  w 0x4f4354e7; (* 0x1204: shl v7.2d, v7.2d, #3 *)
  w 0x9b097daa; (* 0x1208: mul x10, x13, x9 *)
  w 0x9b497da9; (* 0x120c: smulh x9, x13, x9 *)
  w 0x4f435508; (* 0x1210: shl v8.2d, v8.2d, #3 *)
  w 0xa912184a; (* 0x1214: stp x10, x6, [x2, #288] *)
  w 0x4f435529; (* 0x1218: shl v9.2d, v9.2d, #3 *)
  w 0xa9131449; (* 0x121c: stp x9, x5, [x2, #304] *)
  w 0xcb0b0185; (* 0x1220: sub x5, x12, x11 *)
  w 0xad001885; (* 0x1224: stp q5, q6, [x4] *)
  w 0x9b057dc6; (* 0x1228: mul x6, x14, x5 *)
  w 0x9b457dc5; (* 0x122c: smulh x5, x14, x5 *)
  w 0xad012087; (* 0x1230: stp q7, q8, [x4, #32] *)
  w 0xa9142046; (* 0x1234: stp x6, x8, [x2, #320] *)
  w 0x3d801089; (* 0x1238: str q9, [x4, #64] *)
  w 0xa9151c45; (* 0x123c: stp x5, x7, [x2, #336] *)
  w 0xd2760042; (* 0x1240: eor x2, x2, #0x400 *)
  w 0xd65f03c0; (* 0x1244: ret *)
  w 0xd503201f; (* 0x1248: nop *)
  w 0xd503201f; (* 0x124c: nop *)
  w 0xd503201f; (* 0x1250: nop *)
  w 0xd503201f; (* 0x1254: nop *)
  w 0xd503201f; (* 0x1258: nop *)
  w 0xd503201f; (* 0x125c: nop *)
  w 0xd503201f; (* 0x1260: nop *)
  w 0xd503201f; (* 0x1264: nop *)
  w 0xd503201f; (* 0x1268: nop *)
  w 0xd503201f; (* 0x126c: nop *)
  w 0xd503201f; (* 0x1270: nop *)
  w 0xd503201f; (* 0x1274: nop *)
  w 0xd503201f; (* 0x1278: nop *)
  w 0xd503201f; (* 0x127c: nop *)
  w 0xd2760043; (* 0x1280: eor x3, x2, #0x400 *)
  w 0xa9401825; (* 0x1284: ldp x5, x6, [x1] *)
  w 0xa9412027; (* 0x1288: ldp x7, x8, [x1, #16] *)
  w 0xa9422829; (* 0x128c: ldp x9, x10, [x1, #32] *)
  w 0xa943302b; (* 0x1290: ldp x11, x12, [x1, #48] *)
  w 0xf940202d; (* 0x1294: ldr x13, [x1, #64] *)
  w 0xa9403c0e; (* 0x1298: ldp x14, x15, [x0] *)
  w 0x9b057dd0; (* 0x129c: mul x16, x14, x5 *)
  w 0x9bc57dce; (* 0x12a0: umulh x14, x14, x5 *)
  w 0x9b067df1; (* 0x12a4: mul x17, x15, x6 *)
  w 0x9bc67def; (* 0x12a8: umulh x15, x15, x6 *)
  w 0xa9294450; (* 0x12ac: stp x16, x17, [x2, #-368] *)
  w 0xa92a3c4e; (* 0x12b0: stp x14, x15, [x2, #-352] *)
  w 0xa9413c0e; (* 0x12b4: ldp x14, x15, [x0, #16] *)
  w 0x9b077dd0; (* 0x12b8: mul x16, x14, x7 *)
  w 0x9bc77dce; (* 0x12bc: umulh x14, x14, x7 *)
  w 0x9b087df1; (* 0x12c0: mul x17, x15, x8 *)
  w 0x9bc87def; (* 0x12c4: umulh x15, x15, x8 *)
  w 0xa92b4450; (* 0x12c8: stp x16, x17, [x2, #-336] *)
  w 0xa92c3c4e; (* 0x12cc: stp x14, x15, [x2, #-320] *)
  w 0xa9423c0e; (* 0x12d0: ldp x14, x15, [x0, #32] *)
  w 0xad749865; (* 0x12d4: ldp q5, q6, [x3, #-368] *)
  w 0x9b097dd0; (* 0x12d8: mul x16, x14, x9 *)
  w 0xad75a067; (* 0x12dc: ldp q7, q8, [x3, #-336] *)
  w 0x9bc97dce; (* 0x12e0: umulh x14, x14, x9 *)
  w 0xad76a869; (* 0x12e4: ldp q9, q10, [x3, #-304] *)
  w 0x9b0a7df1; (* 0x12e8: mul x17, x15, x10 *)
  w 0xad77b06b; (* 0x12ec: ldp q11, q12, [x3, #-272] *)
  w 0x9bca7def; (* 0x12f0: umulh x15, x15, x10 *)
  w 0x3cd1006d; (* 0x12f4: ldur q13, [x3, #-240] *)
  w 0xa92d4450; (* 0x12f8: stp x16, x17, [x2, #-304] *)
  w 0x6f7a04a5; (* 0x12fc: ushr v5.2d, v5.2d, #6 *)
  w 0xa92e3c4e; (* 0x1300: stp x14, x15, [x2, #-288] *)
  w 0x4ee684a5; (* 0x1304: add v5.2d, v5.2d, v6.2d *)
  w 0xa9433c0e; (* 0x1308: ldp x14, x15, [x0, #48] *)
  w 0x6f7a04e7; (* 0x130c: ushr v7.2d, v7.2d, #6 *)
  w 0x9b0b7dd0; (* 0x1310: mul x16, x14, x11 *)
  w 0x4ee884e7; (* 0x1314: add v7.2d, v7.2d, v8.2d *)
  w 0x9bcb7dce; (* 0x1318: umulh x14, x14, x11 *)
  w 0x6f7a0529; (* 0x131c: ushr v9.2d, v9.2d, #6 *)
  w 0x9b0c7df1; (* 0x1320: mul x17, x15, x12 *)
  w 0x4eea8529; (* 0x1324: add v9.2d, v9.2d, v10.2d *)
  w 0x9bcc7def; (* 0x1328: umulh x15, x15, x12 *)
  w 0x6f7a056b; (* 0x132c: ushr v11.2d, v11.2d, #6 *)
  w 0xa92f4450; (* 0x1330: stp x16, x17, [x2, #-272] *)
  w 0x4eec856b; (* 0x1334: add v11.2d, v11.2d, v12.2d *)
  w 0xa9303c4e; (* 0x1338: stp x14, x15, [x2, #-256] *)
  w 0x6ef745ae; (* 0x133c: ushl v14.2d, v13.2d, v23.2d *)
  w 0xf940200e; (* 0x1340: ldr x14, [x0, #64] *)
  w 0x4ef9bdce; (* 0x1344: addp v14.2d, v14.2d, v25.2d *)
  w 0x9b0d7dcf; (* 0x1348: mul x15, x14, x13 *)
  w 0x4ed979ad; (* 0x134c: zip2 v13.2d, v13.2d, v25.2d *)
  w 0x9bcd7dce; (* 0x1350: umulh x14, x14, x13 *)
  w 0x4eee856b; (* 0x1354: add v11.2d, v11.2d, v14.2d *)
  w 0xa931384f; (* 0x1358: stp x15, x14, [x2, #-240] *)
  w 0x4eeb852f; (* 0x135c: add v15.2d, v9.2d, v11.2d *)
  w 0xa9453c0e; (* 0x1360: ldp x14, x15, [x0, #80] *)
  w 0x4ee984e7; (* 0x1364: add v7.2d, v7.2d, v9.2d *)
  w 0xcb0500f0; (* 0x1368: sub x16, x7, x5 *)
  w 0x4eeb84e7; (* 0x136c: add v7.2d, v7.2d, v11.2d *)
  w 0x9b107dd1; (* 0x1370: mul x17, x14, x16 *)
  w 0x4ee784a5; (* 0x1374: add v5.2d, v5.2d, v7.2d *)
  w 0x9b507dce; (* 0x1378: smulh x14, x14, x16 *)
  w 0x4ee5bca9; (* 0x137c: addp v9.2d, v5.2d, v5.2d *)
  w 0xcb060110; (* 0x1380: sub x16, x8, x6 *)
  w 0x6e1940a5; (* 0x1384: ext v5.16b, v5.16b, v25.16b, #8 *)
  w 0x9b107df3; (* 0x1388: mul x19, x15, x16 *)
  w 0x4ee58525; (* 0x138c: add v5.2d, v9.2d, v5.2d *)
  w 0x9b507def; (* 0x1390: smulh x15, x15, x16 *)
  w 0x4efb84a5; (* 0x1394: add v5.2d, v5.2d, v27.2d *)
  w 0xa94a5010; (* 0x1398: ldp x16, x20, [x0, #160] *)
  w 0x4ee784a7; (* 0x139c: add v7.2d, v5.2d, v7.2d *)
  w 0xcb090175; (* 0x13a0: sub x21, x11, x9 *)
  w 0x4ee684e6; (* 0x13a4: add v6.2d, v7.2d, v6.2d *)
  w 0x9b157e16; (* 0x13a8: mul x22, x16, x21 *)
  w 0x4eef84a7; (* 0x13ac: add v7.2d, v5.2d, v15.2d *)
  w 0x9b557e10; (* 0x13b0: smulh x16, x16, x21 *)
  w 0x4ee884e7; (* 0x13b4: add v7.2d, v7.2d, v8.2d *)
  w 0xcb0a0195; (* 0x13b8: sub x21, x12, x10 *)
  w 0x4eeb84a8; (* 0x13bc: add v8.2d, v5.2d, v11.2d *)
  w 0x9b157e97; (* 0x13c0: mul x23, x20, x21 *)
  w 0x4eea8508; (* 0x13c4: add v8.2d, v8.2d, v10.2d *)
  w 0x9b557e94; (* 0x13c8: smulh x20, x20, x21 *)
  w 0x4eee84a9; (* 0x13cc: add v9.2d, v5.2d, v14.2d *)
  w 0xa9325c51; (* 0x13d0: stp x17, x23, [x2, #-224] *)
  w 0x4eec8529; (* 0x13d4: add v9.2d, v9.2d, v12.2d *)
  w 0xa933504e; (* 0x13d8: stp x14, x20, [x2, #-208] *)
  w 0x4efa8529; (* 0x13dc: add v9.2d, v9.2d, v26.2d *)
  w 0xa94b440e; (* 0x13e0: ldp x14, x17, [x0, #176] *)
  w 0x4ed938a5; (* 0x13e4: zip1 v5.2d, v5.2d, v25.2d *)
  w 0xcb0501b4; (* 0x13e8: sub x20, x13, x5 *)
  w 0x4eed84a5; (* 0x13ec: add v5.2d, v5.2d, v13.2d *)
  w 0x9b147dd5; (* 0x13f0: mul x21, x14, x20 *)
  w 0xad7b2c6a; (* 0x13f4: ldp q10, q11, [x3, #-160] *)
  w 0x9b547dce; (* 0x13f8: smulh x14, x14, x20 *)
  w 0xad44346c; (* 0x13fc: ldp q12, q13, [x3, #128] *)
  w 0xcb0601b4; (* 0x1400: sub x20, x13, x6 *)
  w 0x6f7a054a; (* 0x1404: ushr v10.2d, v10.2d, #6 *)
  w 0x6f7a158a; (* 0x1408: usra v10.2d, v12.2d, #6 *)
  w 0x9b147e37; (* 0x140c: mul x23, x17, x20 *)
  w 0x4eed856b; (* 0x1410: add v11.2d, v11.2d, v13.2d *)
  w 0x9b547e31; (* 0x1414: smulh x17, x17, x20 *)
  w 0x4eebbd4a; (* 0x1418: addp v10.2d, v10.2d, v11.2d *)
  w 0xa9345857; (* 0x141c: stp x23, x22, [x2, #-192] *)
  w 0xad7a306b; (* 0x1420: ldp q11, q12, [x3, #-192] *)
  w 0xa9354051; (* 0x1424: stp x17, x16, [x2, #-176] *)
  w 0x6f7a056b; (* 0x1428: ushr v11.2d, v11.2d, #6 *)
  w 0xa9474410; (* 0x142c: ldp x16, x17, [x0, #112] *)
  w 0xad45386d; (* 0x1430: ldp q13, q14, [x3, #160] *)
  w 0xcb050174; (* 0x1434: sub x20, x11, x5 *)
  w 0x6f7a15ab; (* 0x1438: usra v11.2d, v13.2d, #6 *)
  w 0x9b147e16; (* 0x143c: mul x22, x16, x20 *)
  w 0x4eeb84c6; (* 0x1440: add v6.2d, v6.2d, v11.2d *)
  w 0x9b547e10; (* 0x1444: smulh x16, x16, x20 *)
  w 0xad46346b; (* 0x1448: ldp q11, q13, [x3, #192] *)
  w 0xcb060194; (* 0x144c: sub x20, x12, x6 *)
  w 0x6f7a056b; (* 0x1450: ushr v11.2d, v11.2d, #6 *)
  w 0x9b147e37; (* 0x1454: mul x23, x17, x20 *)
  w 0xad49406f; (* 0x1458: ldp q15, q16, [x3, #288] *)
  w 0x9b547e31; (* 0x145c: smulh x17, x17, x20 *)
  w 0x6f7a15eb; (* 0x1460: usra v11.2d, v15.2d, #6 *)
  w 0xa9365c55; (* 0x1464: stp x21, x23, [x2, #-160] *)
  w 0x4eeb84c6; (* 0x1468: add v6.2d, v6.2d, v11.2d *)
  w 0xa937444e; (* 0x146c: stp x14, x17, [x2, #-144] *)
  w 0xad793c6b; (* 0x1470: ldp q11, q15, [x3, #-224] *)
  w 0xa94e440e; (* 0x1474: ldp x14, x17, [x0, #224] *)
  w 0x6f7a156c; (* 0x1478: usra v12.2d, v11.2d, #6 *)
  w 0xcb0b01b4; (* 0x147c: sub x20, x13, x11 *)
  w 0xad41446b; (* 0x1480: ldp q11, q17, [x3, #32] *)
  w 0x9b147dd5; (* 0x1484: mul x21, x14, x20 *)
  w 0x6f7a156e; (* 0x1488: usra v14.2d, v11.2d, #6 *)
  w 0x9b547dce; (* 0x148c: smulh x14, x14, x20 *)
  w 0x4eee858b; (* 0x1490: add v11.2d, v12.2d, v14.2d *)
  w 0xa9385453; (* 0x1494: stp x19, x21, [x2, #-128] *)
  w 0x4eeb84e7; (* 0x1498: add v7.2d, v7.2d, v11.2d *)
  w 0xa939384f; (* 0x149c: stp x15, x14, [x2, #-112] *)
  w 0xad47306b; (* 0x14a0: ldp q11, q12, [x3, #224] *)
  w 0xcb0c01ae; (* 0x14a4: sub x14, x13, x12 *)
  w 0x6f7a156d; (* 0x14a8: usra v13.2d, v11.2d, #6 *)
  w 0x9b0e7e2f; (* 0x14ac: mul x15, x17, x14 *)
  w 0xad48386b; (* 0x14b0: ldp q11, q14, [x3, #256] *)
  w 0x9b4e7e2e; (* 0x14b4: smulh x14, x17, x14 *)
  w 0x6f7a1570; (* 0x14b8: usra v16.2d, v11.2d, #6 *)
  w 0xa9514c11; (* 0x14bc: ldp x17, x19, [x0, #272] *)
  w 0x4ef085ab; (* 0x14c0: add v11.2d, v13.2d, v16.2d *)
  w 0xcb050194; (* 0x14c4: sub x20, x12, x5 *)
  w 0x4eeb84e7; (* 0x14c8: add v7.2d, v7.2d, v11.2d *)
  w 0x9b147e35; (* 0x14cc: mul x21, x17, x20 *)
  w 0xad7c346b; (* 0x14d0: ldp q11, q13, [x3, #-128] *)
  w 0x9b547e31; (* 0x14d4: smulh x17, x17, x20 *)
  w 0x6f7a156f; (* 0x14d8: usra v15.2d, v11.2d, #6 *)
  w 0xa93a5456; (* 0x14dc: stp x22, x21, [x2, #-96] *)
  w 0xad7f406b; (* 0x14e0: ldp q11, q16, [x3, #-32] *)
  w 0xa93b4450; (* 0x14e4: stp x16, x17, [x2, #-80] *)
  w 0x6f7a1571; (* 0x14e8: usra v17.2d, v11.2d, #6 *)
  w 0xcb060170; (* 0x14ec: sub x16, x11, x6 *)
  w 0x4ef185eb; (* 0x14f0: add v11.2d, v15.2d, v17.2d *)
  w 0x9b107e71; (* 0x14f4: mul x17, x19, x16 *)
  w 0x4eeb8508; (* 0x14f8: add v8.2d, v8.2d, v11.2d *)
  w 0x9b507e70; (* 0x14fc: smulh x16, x19, x16 *)
  w 0xad403c6b; (* 0x1500: ldp q11, q15, [x3] *)
  w 0xa93c444f; (* 0x1504: stp x15, x17, [x2, #-64] *)
  w 0x6f7a156c; (* 0x1508: usra v12.2d, v11.2d, #6 *)
  w 0xa93d404e; (* 0x150c: stp x14, x16, [x2, #-48] *)
  w 0xad4a446b; (* 0x1510: ldp q11, q17, [x3, #320] *)
  w 0xa9463c0e; (* 0x1514: ldp x14, x15, [x0, #96] *)
  w 0x6f7a156e; (* 0x1518: usra v14.2d, v11.2d, #6 *)
  w 0xcb050130; (* 0x151c: sub x16, x9, x5 *)
  w 0x4eee858b; (* 0x1520: add v11.2d, v12.2d, v14.2d *)
  w 0x9b107dd1; (* 0x1524: mul x17, x14, x16 *)
  w 0x4eeb8508; (* 0x1528: add v8.2d, v8.2d, v11.2d *)
  w 0x9b507dce; (* 0x152c: smulh x14, x14, x16 *)
  w 0xad7d306b; (* 0x1530: ldp q11, q12, [x3, #-96] *)
  w 0xcb060150; (* 0x1534: sub x16, x10, x6 *)
  w 0x6f7a156d; (* 0x1538: usra v13.2d, v11.2d, #6 *)
  w 0x9b107df3; (* 0x153c: mul x19, x15, x16 *)
  w 0xad7e386b; (* 0x1540: ldp q11, q14, [x3, #-64] *)
  w 0x9b507def; (* 0x1544: smulh x15, x15, x16 *)
  w 0x6f7a1570; (* 0x1548: usra v16.2d, v11.2d, #6 *)
  w 0xa9505010; (* 0x154c: ldp x16, x20, [x0, #256] *)
  w 0x4eee858b; (* 0x1550: add v11.2d, v12.2d, v14.2d *)
  w 0xcb050155; (* 0x1554: sub x21, x10, x5 *)
  w 0x4ef085ac; (* 0x1558: add v12.2d, v13.2d, v16.2d *)
  w 0x4eec8529; (* 0x155c: add v9.2d, v9.2d, v12.2d *)
  w 0x9b157e16; (* 0x1560: mul x22, x16, x21 *)
  w 0xad42346c; (* 0x1564: ldp q12, q13, [x3, #64] *)
  w 0x9b557e10; (* 0x1568: smulh x16, x16, x21 *)
  w 0x6f7a158f; (* 0x156c: usra v15.2d, v12.2d, #6 *)
  w 0xa93e5851; (* 0x1570: stp x17, x22, [x2, #-32] *)
  w 0x4eed856b; (* 0x1574: add v11.2d, v11.2d, v13.2d *)
  w 0xa93f404e; (* 0x1578: stp x14, x16, [x2, #-16] *)
  w 0xad43346c; (* 0x157c: ldp q12, q13, [x3, #96] *)
  w 0xcb06012e; (* 0x1580: sub x14, x9, x6 *)
  w 0x6f7a1591; (* 0x1584: usra v17.2d, v12.2d, #6 *)
  w 0x9b0e7e90; (* 0x1588: mul x16, x20, x14 *)
  w 0x4eed856b; (* 0x158c: add v11.2d, v11.2d, v13.2d *)
  w 0x9b4e7e8e; (* 0x1590: smulh x14, x20, x14 *)
  w 0x4ef185ec; (* 0x1594: add v12.2d, v15.2d, v17.2d *)
  w 0xa94d5011; (* 0x1598: ldp x17, x20, [x0, #208] *)
  w 0x4eec8529; (* 0x159c: add v9.2d, v9.2d, v12.2d *)
  w 0xcb0901b5; (* 0x15a0: sub x21, x13, x9 *)
  w 0x4eca796c; (* 0x15a4: zip2 v12.2d, v11.2d, v10.2d *)
  w 0x9b157e36; (* 0x15a8: mul x22, x17, x21 *)
  w 0x6ef8458c; (* 0x15ac: ushl v12.2d, v12.2d, v24.2d *)
  w 0x9b557e31; (* 0x15b0: smulh x17, x17, x21 *)
  w 0x4eec84c6; (* 0x15b4: add v6.2d, v6.2d, v12.2d *)
  w 0xcb0a01b5; (* 0x15b8: sub x21, x13, x10 *)
  w 0x4eea856a; (* 0x15bc: add v10.2d, v11.2d, v10.2d *)
  w 0x9b157e97; (* 0x15c0: mul x23, x20, x21 *)
  w 0x4ee58545; (* 0x15c4: add v5.2d, v10.2d, v5.2d *)
  w 0x9b557e94; (* 0x15c8: smulh x20, x20, x21 *)
  w 0x4e3f1cca; (* 0x15cc: and v10.16b, v6.16b, v31.16b *)
  w 0xa9004057; (* 0x15d0: stp x23, x16, [x2] *)
  w 0x4e3f1ceb; (* 0x15d4: and v11.16b, v7.16b, v31.16b *)
  w 0xa9013854; (* 0x15d8: stp x20, x14, [x2, #16] *)
  w 0x4e3f1d0c; (* 0x15dc: and v12.16b, v8.16b, v31.16b *)
  w 0xa94c400e; (* 0x15e0: ldp x14, x16, [x0, #192] *)
  w 0x4e3e1d2d; (* 0x15e4: and v13.16b, v9.16b, v30.16b *)
  w 0xcb0701b4; (* 0x15e8: sub x20, x13, x7 *)
  w 0x4e3d1cae; (* 0x15ec: and v14.16b, v5.16b, v29.16b *)
  w 0x9b147dd5; (* 0x15f0: mul x21, x14, x20 *)
  w 0x6f4604c6; (* 0x15f4: ushr v6.2d, v6.2d, #58 *)
  w 0x9b547dce; (* 0x15f8: smulh x14, x14, x20 *)
  w 0x6f4604e7; (* 0x15fc: ushr v7.2d, v7.2d, #58 *)
  w 0xcb0801ad; (* 0x1600: sub x13, x13, x8 *)
  w 0x6f460508; (* 0x1604: ushr v8.2d, v8.2d, #58 *)
  w 0x9b0d7e14; (* 0x1608: mul x20, x16, x13 *)
  w 0x6efc4529; (* 0x160c: ushl v9.2d, v9.2d, v28.2d *)
  w 0x9b4d7e0d; (* 0x1610: smulh x13, x16, x13 *)
  w 0x6f4604a5; (* 0x1614: ushr v5.2d, v5.2d, #58 *)
  w 0xa9025854; (* 0x1618: stp x20, x22, [x2, #32] *)
  w 0x6e054125; (* 0x161c: ext v5.16b, v9.16b, v5.16b, #8 *)
  w 0xa903444d; (* 0x1620: stp x13, x17, [x2, #48] *)
  w 0x4ee58545; (* 0x1624: add v5.2d, v10.2d, v5.2d *)
  w 0xa952400d; (* 0x1628: ldp x13, x16, [x0, #288] *)
  w 0x4ee68566; (* 0x162c: add v6.2d, v11.2d, v6.2d *)
  w 0xcb070151; (* 0x1630: sub x17, x10, x7 *)
  w 0x4ee78587; (* 0x1634: add v7.2d, v12.2d, v7.2d *)
  w 0x9b117db4; (* 0x1638: mul x20, x13, x17 *)
  w 0x4ee885a8; (* 0x163c: add v8.2d, v13.2d, v8.2d *)
  w 0x9b517dad; (* 0x1640: smulh x13, x13, x17 *)
  w 0x4ee985c9; (* 0x1644: add v9.2d, v14.2d, v9.2d *)
  w 0xa9045053; (* 0x1648: stp x19, x20, [x2, #64] *)
  w 0x4f4354a5; (* 0x164c: shl v5.2d, v5.2d, #3 *)
  w 0xa905344f; (* 0x1650: stp x15, x13, [x2, #80] *)
  w 0x4f4354c6; (* 0x1654: shl v6.2d, v6.2d, #3 *)
  w 0xcb08012d; (* 0x1658: sub x13, x9, x8 *)
  w 0x4f4354e7; (* 0x165c: shl v7.2d, v7.2d, #3 *)
  w 0x9b0d7e0f; (* 0x1660: mul x15, x16, x13 *)
  w 0x4f435508; (* 0x1664: shl v8.2d, v8.2d, #3 *)
  w 0x9b4d7e0d; (* 0x1668: smulh x13, x16, x13 *)
  w 0x4f435529; (* 0x166c: shl v9.2d, v9.2d, #3 *)
  w 0xa9484410; (* 0x1670: ldp x16, x17, [x0, #128] *)
  w 0xad001885; (* 0x1674: stp q5, q6, [x4] *)
  w 0xcb070133; (* 0x1678: sub x19, x9, x7 *)
  w 0xad012087; (* 0x167c: stp q7, q8, [x4, #32] *)
  w 0x9b137e14; (* 0x1680: mul x20, x16, x19 *)
  w 0x3d801089; (* 0x1684: str q9, [x4, #64] *)
  w 0x9b537e10; (* 0x1688: smulh x16, x16, x19 *)
  w 0x6ef644aa; (* 0x168c: ushl v10.2d, v5.2d, v22.2d *)
  w 0xa9063c54; (* 0x1690: stp x20, x15, [x2, #96] *)
  w 0x6ef644cb; (* 0x1694: ushl v11.2d, v6.2d, v22.2d *)
  w 0xa9073450; (* 0x1698: stp x16, x13, [x2, #112] *)
  w 0x6ef644ec; (* 0x169c: ushl v12.2d, v7.2d, v22.2d *)
  w 0xcb08014d; (* 0x16a0: sub x13, x10, x8 *)
  w 0x6ef6450d; (* 0x16a4: ushl v13.2d, v8.2d, v22.2d *)
  w 0x4e080529; (* 0x16a8: dup v9.2d, v9.d[0] *)
  w 0x9b0d7e2f; (* 0x16ac: mul x15, x17, x13 *)
  w 0x6ef64529; (* 0x16b0: ushl v9.2d, v9.2d, v22.2d *)
  w 0x9b4d7e2d; (* 0x16b4: smulh x13, x17, x13 *)
  w 0x6eeb854e; (* 0x16b8: sub v14.2d, v10.2d, v11.2d *)
  w 0xa9494410; (* 0x16bc: ldp x16, x17, [x0, #144] *)
  w 0x6eec854f; (* 0x16c0: sub v15.2d, v10.2d, v12.2d *)
  w 0xcb070173; (* 0x16c4: sub x19, x11, x7 *)
  w 0xad02bc8e; (* 0x16c8: stp q14, q15, [x4, #80] *)
  w 0x9b137e14; (* 0x16cc: mul x20, x16, x19 *)
  w 0x6eed854e; (* 0x16d0: sub v14.2d, v10.2d, v13.2d *)
  w 0x9b537e10; (* 0x16d4: smulh x16, x16, x19 *)
  w 0x6eec856f; (* 0x16d8: sub v15.2d, v11.2d, v12.2d *)
  w 0xa908504f; (* 0x16dc: stp x15, x20, [x2, #128] *)
  w 0xad03bc8e; (* 0x16e0: stp q14, q15, [x4, #112] *)
  w 0xa909404d; (* 0x16e4: stp x13, x16, [x2, #144] *)
  w 0x6eed856e; (* 0x16e8: sub v14.2d, v11.2d, v13.2d *)
  w 0xcb08018d; (* 0x16ec: sub x13, x12, x8 *)
  w 0x6eed858f; (* 0x16f0: sub v15.2d, v12.2d, v13.2d *)
  w 0x9b0d7e2f; (* 0x16f4: mul x15, x17, x13 *)
  w 0xad04bc8e; (* 0x16f8: stp q14, q15, [x4, #144] *)
  w 0x9b4d7e2d; (* 0x16fc: smulh x13, x17, x13 *)
  w 0x6ee9854a; (* 0x1700: sub v10.2d, v10.2d, v9.2d *)
  w 0xa9534410; (* 0x1704: ldp x16, x17, [x0, #304] *)
  w 0x6ee9856b; (* 0x1708: sub v11.2d, v11.2d, v9.2d *)
  w 0xcb070193; (* 0x170c: sub x19, x12, x7 *)
  w 0xad05ac8a; (* 0x1710: stp q10, q11, [x4, #176] *)
  w 0x9b137e14; (* 0x1714: mul x20, x16, x19 *)
  w 0x6ee9858a; (* 0x1718: sub v10.2d, v12.2d, v9.2d *)
  w 0x9b537e10; (* 0x171c: smulh x16, x16, x19 *)
  w 0x6ee985a9; (* 0x1720: sub v9.2d, v13.2d, v9.2d *)
  w 0xa90a5454; (* 0x1724: stp x20, x21, [x2, #160] *)
  w 0xad06a48a; (* 0x1728: stp q10, q9, [x4, #208] *)
  w 0xa90b3850; (* 0x172c: stp x16, x14, [x2, #176] *)
  w 0x6e0640c9; (* 0x1730: ext v9.16b, v6.16b, v6.16b, #8 *)
  w 0xcb08016e; (* 0x1734: sub x14, x11, x8 *)
  w 0x6ee984a9; (* 0x1738: sub v9.2d, v5.2d, v9.2d *)
  w 0x9b0e7e30; (* 0x173c: mul x16, x17, x14 *)
  w 0x6e0740ea; (* 0x1740: ext v10.16b, v7.16b, v7.16b, #8 *)
  w 0x9b4e7e2e; (* 0x1744: smulh x14, x17, x14 *)
  w 0x6eea84ab; (* 0x1748: sub v11.2d, v5.2d, v10.2d *)
  w 0xa90c3c50; (* 0x174c: stp x16, x15, [x2, #192] *)
  w 0xad07ac89; (* 0x1750: stp q9, q11, [x4, #240] *)
  w 0xa90d344e; (* 0x1754: stp x14, x13, [x2, #208] *)
  w 0x6e084109; (* 0x1758: ext v9.16b, v8.16b, v8.16b, #8 *)
  w 0xa94f380d; (* 0x175c: ldp x13, x14, [x0, #240] *)
  w 0x6ee984ab; (* 0x1760: sub v11.2d, v5.2d, v9.2d *)
  w 0xcb05010f; (* 0x1764: sub x15, x8, x5 *)
  w 0x6eea84ca; (* 0x1768: sub v10.2d, v6.2d, v10.2d *)
  w 0x9b0f7db0; (* 0x176c: mul x16, x13, x15 *)
  w 0xad08a88b; (* 0x1770: stp q11, q10, [x4, #272] *)
  w 0x9b4f7dad; (* 0x1774: smulh x13, x13, x15 *)
  w 0x6ee984ca; (* 0x1778: sub v10.2d, v6.2d, v9.2d *)
  w 0xcb0600ef; (* 0x177c: sub x15, x7, x6 *)
  w 0x4f41554a; (* 0x1780: shl v10.2d, v10.2d, #1 *)
  w 0x9b0f7dd1; (* 0x1784: mul x17, x14, x15 *)
  w 0x6ee984e9; (* 0x1788: sub v9.2d, v7.2d, v9.2d *)
  w 0x9b4f7dce; (* 0x178c: smulh x14, x14, x15 *)
  w 0x4f415529; (* 0x1790: shl v9.2d, v9.2d, #1 *)
  w 0xa9544c0f; (* 0x1794: ldp x15, x19, [x0, #320] *)
  w 0xad09a48a; (* 0x1798: stp q10, q9, [x4, #304] *)
  w 0xcb090194; (* 0x179c: sub x20, x12, x9 *)
  w 0x4ec628a9; (* 0x17a0: trn1 v9.2d, v5.2d, v6.2d *)
  w 0x9b147df5; (* 0x17a4: mul x21, x15, x20 *)
  w 0x4ec668a5; (* 0x17a8: trn2 v5.2d, v5.2d, v6.2d *)
  w 0x9b547def; (* 0x17ac: smulh x15, x15, x20 *)
  w 0x6ee58525; (* 0x17b0: sub v5.2d, v9.2d, v5.2d *)
  w 0xa90e4055; (* 0x17b4: stp x21, x16, [x2, #224] *)
  w 0x4ec828e6; (* 0x17b8: trn1 v6.2d, v7.2d, v8.2d *)
  w 0xa90f344f; (* 0x17bc: stp x15, x13, [x2, #240] *)
  w 0x4ec868e7; (* 0x17c0: trn2 v7.2d, v7.2d, v8.2d *)
  w 0xcb0a016d; (* 0x17c4: sub x13, x11, x10 *)
  w 0x6ee784c6; (* 0x17c8: sub v6.2d, v6.2d, v7.2d *)
  w 0x9b0d7e6f; (* 0x17cc: mul x15, x19, x13 *)
  w 0x4f4154c6; (* 0x17d0: shl v6.2d, v6.2d, #1 *)
  w 0x9b4d7e6d; (* 0x17d4: smulh x13, x19, x13 *)
  w 0xad0a9885; (* 0x17d8: stp q5, q6, [x4, #336] *)
  w 0xa910444f; (* 0x17dc: stp x15, x17, [x2, #256] *)
  w 0xa911384d; (* 0x17e0: stp x13, x14, [x2, #272] *)
  w 0xa955380d; (* 0x17e4: ldp x13, x14, [x0, #336] *)
  w 0xcb0500c5; (* 0x17e8: sub x5, x6, x5 *)
  w 0x9b057da6; (* 0x17ec: mul x6, x13, x5 *)
  w 0x9b457da5; (* 0x17f0: smulh x5, x13, x5 *)
  w 0xcb070107; (* 0x17f4: sub x7, x8, x7 *)
  w 0x9b077dc8; (* 0x17f8: mul x8, x14, x7 *)
  w 0x9b477dc7; (* 0x17fc: smulh x7, x14, x7 *)
  w 0xa956380d; (* 0x1800: ldp x13, x14, [x0, #352] *)
  w 0xcb090149; (* 0x1804: sub x9, x10, x9 *)
  w 0x9b097daa; (* 0x1808: mul x10, x13, x9 *)
  w 0x9b497da9; (* 0x180c: smulh x9, x13, x9 *)
  w 0xa912184a; (* 0x1810: stp x10, x6, [x2, #288] *)
  w 0xa9131449; (* 0x1814: stp x9, x5, [x2, #304] *)
  w 0xcb0b0185; (* 0x1818: sub x5, x12, x11 *)
  w 0x9b057dc6; (* 0x181c: mul x6, x14, x5 *)
  w 0x9b457dc5; (* 0x1820: smulh x5, x14, x5 *)
  w 0xa9142046; (* 0x1824: stp x6, x8, [x2, #320] *)
  w 0xa9151c45; (* 0x1828: stp x5, x7, [x2, #336] *)
  w 0xd2760042; (* 0x182c: eor x2, x2, #0x400 *)
  w 0xd65f03c0; (* 0x1830: ret *)
  w 0xd503201f; (* 0x1834: nop *)
  w 0xd503201f; (* 0x1838: nop *)
  w 0xd503201f; (* 0x183c: nop *)
  w 0xad400400; (* 0x1840: ldp q0, q1, [x0] *)
  w 0xad410c02; (* 0x1844: ldp q2, q3, [x0, #32] *)
  w 0x3dc01004; (* 0x1848: ldr q4, [x0, #64] *)
  w 0xad401825; (* 0x184c: ldp q5, q6, [x1] *)
  w 0xad412027; (* 0x1850: ldp q7, q8, [x1, #32] *)
  w 0x3dc01029; (* 0x1854: ldr q9, [x1, #64] *)
  w 0x4f4457ea; (* 0x1858: shl v10.2d, v31.2d, #4 *)
  w 0x4f4457cb; (* 0x185c: shl v11.2d, v30.2d, #4 *)
  w 0x4ee5840c; (* 0x1860: add v12.2d, v0.2d, v5.2d *)
  w 0x6ee58400; (* 0x1864: sub v0.2d, v0.2d, v5.2d *)
  w 0x4eea8400; (* 0x1868: add v0.2d, v0.2d, v10.2d *)
  w 0x4ee68425; (* 0x186c: add v5.2d, v1.2d, v6.2d *)
  w 0x6ee68421; (* 0x1870: sub v1.2d, v1.2d, v6.2d *)
  w 0x4eea8421; (* 0x1874: add v1.2d, v1.2d, v10.2d *)
  w 0x4ee78446; (* 0x1878: add v6.2d, v2.2d, v7.2d *)
  w 0x6ee78442; (* 0x187c: sub v2.2d, v2.2d, v7.2d *)
  w 0x4eea8442; (* 0x1880: add v2.2d, v2.2d, v10.2d *)
  w 0x4ee88467; (* 0x1884: add v7.2d, v3.2d, v8.2d *)
  w 0x6ee88463; (* 0x1888: sub v3.2d, v3.2d, v8.2d *)
  w 0x4eeb8463; (* 0x188c: add v3.2d, v3.2d, v11.2d *)
  w 0x4ee98488; (* 0x1890: add v8.2d, v4.2d, v9.2d *)
  w 0x6ee98484; (* 0x1894: sub v4.2d, v4.2d, v9.2d *)
  w 0x4eea8484; (* 0x1898: add v4.2d, v4.2d, v10.2d *)
  w 0x4f4357e9; (* 0x189c: shl v9.2d, v31.2d, #3 *)
  w 0x4f4357ca; (* 0x18a0: shl v10.2d, v30.2d, #3 *)
  w 0x4e291d8b; (* 0x18a4: and v11.16b, v12.16b, v9.16b *)
  w 0x4e291cad; (* 0x18a8: and v13.16b, v5.16b, v9.16b *)
  w 0x4e291cce; (* 0x18ac: and v14.16b, v6.16b, v9.16b *)
  w 0x4e2a1cef; (* 0x18b0: and v15.16b, v7.16b, v10.16b *)
  w 0x4e291d10; (* 0x18b4: and v16.16b, v8.16b, v9.16b *)
  w 0x6eeb858c; (* 0x18b8: sub v12.2d, v12.2d, v11.2d *)
  w 0x6eed84a5; (* 0x18bc: sub v5.2d, v5.2d, v13.2d *)
  w 0x6eee84c6; (* 0x18c0: sub v6.2d, v6.2d, v14.2d *)
  w 0x6eef84e7; (* 0x18c4: sub v7.2d, v7.2d, v15.2d *)
  w 0x6ef08508; (* 0x18c8: sub v8.2d, v8.2d, v16.2d *)
  w 0x6f46158d; (* 0x18cc: usra v13.2d, v12.2d, #58 *)
  w 0x6f4614ae; (* 0x18d0: usra v14.2d, v5.2d, #58 *)
  w 0x6f4614cf; (* 0x18d4: usra v15.2d, v6.2d, #58 *)
  w 0x6efc44e5; (* 0x18d8: ushl v5.2d, v7.2d, v28.2d *)
  w 0x6f460506; (* 0x18dc: ushr v6.2d, v8.2d, #58 *)
  w 0x4ee58607; (* 0x18e0: add v7.2d, v16.2d, v5.2d *)
  w 0x6e0640a5; (* 0x18e4: ext v5.16b, v5.16b, v6.16b, #8 *)
  w 0x4ee58565; (* 0x18e8: add v5.2d, v11.2d, v5.2d *)
  w 0xad003485; (* 0x18ec: stp q5, q13, [x4] *)
  w 0xad013c8e; (* 0x18f0: stp q14, q15, [x4, #32] *)
  w 0x3d801087; (* 0x18f4: str q7, [x4, #64] *)
  w 0x4e291c05; (* 0x18f8: and v5.16b, v0.16b, v9.16b *)
  w 0x4e291c26; (* 0x18fc: and v6.16b, v1.16b, v9.16b *)
  w 0x4e291c47; (* 0x1900: and v7.16b, v2.16b, v9.16b *)
  w 0x4e2a1c68; (* 0x1904: and v8.16b, v3.16b, v10.16b *)
  w 0x4e291c89; (* 0x1908: and v9.16b, v4.16b, v9.16b *)
  w 0x6ee58400; (* 0x190c: sub v0.2d, v0.2d, v5.2d *)
  w 0x6ee68421; (* 0x1910: sub v1.2d, v1.2d, v6.2d *)
  w 0x6ee78442; (* 0x1914: sub v2.2d, v2.2d, v7.2d *)
  w 0x6ee88463; (* 0x1918: sub v3.2d, v3.2d, v8.2d *)
  w 0x6ee98484; (* 0x191c: sub v4.2d, v4.2d, v9.2d *)
  w 0x6f461406; (* 0x1920: usra v6.2d, v0.2d, #58 *)
  w 0x6f461427; (* 0x1924: usra v7.2d, v1.2d, #58 *)
  w 0x6f461448; (* 0x1928: usra v8.2d, v2.2d, #58 *)
  w 0x6efc4460; (* 0x192c: ushl v0.2d, v3.2d, v28.2d *)
  w 0x6f460481; (* 0x1930: ushr v1.2d, v4.2d, #58 *)
  w 0x4ee08522; (* 0x1934: add v2.2d, v9.2d, v0.2d *)
  w 0x6e014000; (* 0x1938: ext v0.16b, v0.16b, v1.16b, #8 *)
  w 0x4ee084a0; (* 0x193c: add v0.2d, v5.2d, v0.2d *)
  w 0xad0018a0; (* 0x1940: stp q0, q6, [x5] *)
  w 0xad0120a7; (* 0x1944: stp q7, q8, [x5, #32] *)
  w 0x3d8010a2; (* 0x1948: str q2, [x5, #64] *)
  w 0xd65f03c0; (* 0x194c: ret *)
  w 0xd503201f; (* 0x1950: nop *)
  w 0xd503201f; (* 0x1954: nop *)
  w 0xd503201f; (* 0x1958: nop *)
  w 0xd503201f; (* 0x195c: nop *)
  w 0xd503201f; (* 0x1960: nop *)
  w 0xd503201f; (* 0x1964: nop *)
  w 0xd503201f; (* 0x1968: nop *)
  w 0xd503201f; (* 0x196c: nop *)
  w 0xd503201f; (* 0x1970: nop *)
  w 0xd503201f; (* 0x1974: nop *)
  w 0xd503201f; (* 0x1978: nop *)
  w 0xd503201f; (* 0x197c: nop *)
  w 0xad400460; (* 0x1980: ldp q0, q1, [x3] *)
  w 0xad410c62; (* 0x1984: ldp q2, q3, [x3, #32] *)
  w 0xad401404; (* 0x1988: ldp q4, q5, [x0] *)
  w 0xad411c06; (* 0x198c: ldp q6, q7, [x0, #32] *)
  w 0x3dc01008; (* 0x1990: ldr q8, [x0, #64] *)
  w 0xad402829; (* 0x1994: ldp q9, q10, [x1] *)
  w 0xad41302b; (* 0x1998: ldp q11, q12, [x1, #32] *)
  w 0x3dc0102d; (* 0x199c: ldr q13, [x1, #64] *)
  w 0x6ee04484; (* 0x19a0: ushl v4.2d, v4.2d, v0.2d *)
  w 0x6e211d29; (* 0x19a4: eor v9.16b, v9.16b, v1.16b *)
  w 0x4ee98484; (* 0x19a8: add v4.2d, v4.2d, v9.2d *)
  w 0x4ee28484; (* 0x19ac: add v4.2d, v4.2d, v2.2d *)
  w 0x6ee044a5; (* 0x19b0: ushl v5.2d, v5.2d, v0.2d *)
  w 0x6e211d49; (* 0x19b4: eor v9.16b, v10.16b, v1.16b *)
  w 0x4ee984a5; (* 0x19b8: add v5.2d, v5.2d, v9.2d *)
  w 0x4ee284a5; (* 0x19bc: add v5.2d, v5.2d, v2.2d *)
  w 0x6ee044c6; (* 0x19c0: ushl v6.2d, v6.2d, v0.2d *)
  w 0x6e211d69; (* 0x19c4: eor v9.16b, v11.16b, v1.16b *)
  w 0x4ee984c6; (* 0x19c8: add v6.2d, v6.2d, v9.2d *)
  w 0x4ee284c6; (* 0x19cc: add v6.2d, v6.2d, v2.2d *)
  w 0x6ee044e7; (* 0x19d0: ushl v7.2d, v7.2d, v0.2d *)
  w 0x6e211d89; (* 0x19d4: eor v9.16b, v12.16b, v1.16b *)
  w 0x4ee984e7; (* 0x19d8: add v7.2d, v7.2d, v9.2d *)
  w 0x4ee384e3; (* 0x19dc: add v3.2d, v7.2d, v3.2d *)
  w 0x6ee04500; (* 0x19e0: ushl v0.2d, v8.2d, v0.2d *)
  w 0x6e211da1; (* 0x19e4: eor v1.16b, v13.16b, v1.16b *)
  w 0x4ee18400; (* 0x19e8: add v0.2d, v0.2d, v1.2d *)
  w 0x4ee28400; (* 0x19ec: add v0.2d, v0.2d, v2.2d *)
  w 0x4f4357e1; (* 0x19f0: shl v1.2d, v31.2d, #3 *)
  w 0x4f4357c2; (* 0x19f4: shl v2.2d, v30.2d, #3 *)
  w 0x4e211c87; (* 0x19f8: and v7.16b, v4.16b, v1.16b *)
  w 0x4e211ca8; (* 0x19fc: and v8.16b, v5.16b, v1.16b *)
  w 0x4e211cc9; (* 0x1a00: and v9.16b, v6.16b, v1.16b *)
  w 0x4e221c62; (* 0x1a04: and v2.16b, v3.16b, v2.16b *)
  w 0x4e211c01; (* 0x1a08: and v1.16b, v0.16b, v1.16b *)
  w 0x6ee78484; (* 0x1a0c: sub v4.2d, v4.2d, v7.2d *)
  w 0x6ee884a5; (* 0x1a10: sub v5.2d, v5.2d, v8.2d *)
  w 0x6ee984c6; (* 0x1a14: sub v6.2d, v6.2d, v9.2d *)
  w 0x6ee28463; (* 0x1a18: sub v3.2d, v3.2d, v2.2d *)
  w 0x6ee18400; (* 0x1a1c: sub v0.2d, v0.2d, v1.2d *)
  w 0x6f461488; (* 0x1a20: usra v8.2d, v4.2d, #58 *)
  w 0x6f4614a9; (* 0x1a24: usra v9.2d, v5.2d, #58 *)
  w 0x6f4614c2; (* 0x1a28: usra v2.2d, v6.2d, #58 *)
  w 0x6efc4463; (* 0x1a2c: ushl v3.2d, v3.2d, v28.2d *)
  w 0x6f460400; (* 0x1a30: ushr v0.2d, v0.2d, #58 *)
  w 0x4ee38421; (* 0x1a34: add v1.2d, v1.2d, v3.2d *)
  w 0x6e004060; (* 0x1a38: ext v0.16b, v3.16b, v0.16b, #8 *)
  w 0x4ee084e0; (* 0x1a3c: add v0.2d, v7.2d, v0.2d *)
  w 0xad002080; (* 0x1a40: stp q0, q8, [x4] *)
  w 0xad010889; (* 0x1a44: stp q9, q2, [x4, #32] *)
  w 0x3d801081; (* 0x1a48: str q1, [x4, #64] *)
  w 0xd65f03c0; (* 0x1a4c: ret *)
  w 0xd503201f; (* 0x1a50: nop *)
  w 0xd503201f; (* 0x1a54: nop *)
  w 0xd503201f; (* 0x1a58: nop *)
  w 0xd503201f; (* 0x1a5c: nop *)
  w 0xd503201f; (* 0x1a60: nop *)
  w 0xd503201f; (* 0x1a64: nop *)
  w 0xd503201f; (* 0x1a68: nop *)
  w 0xd503201f; (* 0x1a6c: nop *)
  w 0xd503201f; (* 0x1a70: nop *)
  w 0xd503201f; (* 0x1a74: nop *)
  w 0xd503201f; (* 0x1a78: nop *)
  w 0xd503201f; (* 0x1a7c: nop *)
  w 0xad4018a5; (* 0x1a80: ldp q5, q6, [x5] *)
  w 0xad4120a7; (* 0x1a84: ldp q7, q8, [x5, #32] *)
  w 0x3dc010a9; (* 0x1a88: ldr q9, [x5, #64] *)
  w 0x6ef644aa; (* 0x1a8c: ushl v10.2d, v5.2d, v22.2d *)
  w 0x6ef644cb; (* 0x1a90: ushl v11.2d, v6.2d, v22.2d *)
  w 0x6ef644ec; (* 0x1a94: ushl v12.2d, v7.2d, v22.2d *)
  w 0x6ef6450d; (* 0x1a98: ushl v13.2d, v8.2d, v22.2d *)
  w 0x4e080529; (* 0x1a9c: dup v9.2d, v9.d[0] *)
  w 0x6ef64529; (* 0x1aa0: ushl v9.2d, v9.2d, v22.2d *)
  w 0x6eeb854e; (* 0x1aa4: sub v14.2d, v10.2d, v11.2d *)
  w 0x6eec854f; (* 0x1aa8: sub v15.2d, v10.2d, v12.2d *)
  w 0xad02bcae; (* 0x1aac: stp q14, q15, [x5, #80] *)
  w 0x6eed854e; (* 0x1ab0: sub v14.2d, v10.2d, v13.2d *)
  w 0x6eec856f; (* 0x1ab4: sub v15.2d, v11.2d, v12.2d *)
  w 0xad03bcae; (* 0x1ab8: stp q14, q15, [x5, #112] *)
  w 0x6eed856e; (* 0x1abc: sub v14.2d, v11.2d, v13.2d *)
  w 0x6eed858f; (* 0x1ac0: sub v15.2d, v12.2d, v13.2d *)
  w 0xad04bcae; (* 0x1ac4: stp q14, q15, [x5, #144] *)
  w 0x6ee9854a; (* 0x1ac8: sub v10.2d, v10.2d, v9.2d *)
  w 0x6ee9856b; (* 0x1acc: sub v11.2d, v11.2d, v9.2d *)
  w 0xad05acaa; (* 0x1ad0: stp q10, q11, [x5, #176] *)
  w 0x6ee9858a; (* 0x1ad4: sub v10.2d, v12.2d, v9.2d *)
  w 0x6ee985a9; (* 0x1ad8: sub v9.2d, v13.2d, v9.2d *)
  w 0xad06a4aa; (* 0x1adc: stp q10, q9, [x5, #208] *)
  w 0x6e0640c9; (* 0x1ae0: ext v9.16b, v6.16b, v6.16b, #8 *)
  w 0x6ee984a9; (* 0x1ae4: sub v9.2d, v5.2d, v9.2d *)
  w 0x6e0740ea; (* 0x1ae8: ext v10.16b, v7.16b, v7.16b, #8 *)
  w 0x6eea84ab; (* 0x1aec: sub v11.2d, v5.2d, v10.2d *)
  w 0xad07aca9; (* 0x1af0: stp q9, q11, [x5, #240] *)
  w 0x6e084109; (* 0x1af4: ext v9.16b, v8.16b, v8.16b, #8 *)
  w 0x6ee984ab; (* 0x1af8: sub v11.2d, v5.2d, v9.2d *)
  w 0x6eea84ca; (* 0x1afc: sub v10.2d, v6.2d, v10.2d *)
  w 0xad08a8ab; (* 0x1b00: stp q11, q10, [x5, #272] *)
  w 0x6ee984ca; (* 0x1b04: sub v10.2d, v6.2d, v9.2d *)
  w 0x4f41554a; (* 0x1b08: shl v10.2d, v10.2d, #1 *)
  w 0x6ee984e9; (* 0x1b0c: sub v9.2d, v7.2d, v9.2d *)
  w 0x4f415529; (* 0x1b10: shl v9.2d, v9.2d, #1 *)
  w 0xad09a4aa; (* 0x1b14: stp q10, q9, [x5, #304] *)
  w 0x4ec628a9; (* 0x1b18: trn1 v9.2d, v5.2d, v6.2d *)
  w 0x4ec668a5; (* 0x1b1c: trn2 v5.2d, v5.2d, v6.2d *)
  w 0x6ee58525; (* 0x1b20: sub v5.2d, v9.2d, v5.2d *)
  w 0x4ec828e6; (* 0x1b24: trn1 v6.2d, v7.2d, v8.2d *)
  w 0x4ec868e7; (* 0x1b28: trn2 v7.2d, v7.2d, v8.2d *)
  w 0x6ee784c6; (* 0x1b2c: sub v6.2d, v6.2d, v7.2d *)
  w 0x4f4154c6; (* 0x1b30: shl v6.2d, v6.2d, #1 *)
  w 0xad0a98a5; (* 0x1b34: stp q5, q6, [x5, #336] *)
  w 0xd65f03c0; (* 0x1b38: ret *)
  w 0xd503201f; (* 0x1b3c: nop *)
  w 0xa9b653f3; (* 0x1b40: stp x19, x20, [sp, #-160]! *)
  w 0xa9015bf5; (* 0x1b44: stp x21, x22, [sp, #16] *)
  w 0xa90263f7; (* 0x1b48: stp x23, x24, [sp, #32] *)
  w 0xa9036bf9; (* 0x1b4c: stp x25, x26, [sp, #48] *)
  w 0xa90473fb; (* 0x1b50: stp x27, x28, [sp, #64] *)
  w 0xa9057bfd; (* 0x1b54: stp x29, x30, [sp, #80] *)
  w 0x6d0627e8; (* 0x1b58: stp d8, d9, [sp, #96] *)
  w 0x6d072fea; (* 0x1b5c: stp d10, d11, [sp, #112] *)
  w 0x6d0837ec; (* 0x1b60: stp d12, d13, [sp, #128] *)
  w 0x6d093fee; (* 0x1b64: stp d14, d15, [sp, #144] *)
  w 0x910003fd; (* 0x1b68: mov x29, sp *)
  w 0x910003e9; (* 0x1b6c: mov x9, sp *)
  w 0xd140092a; (* 0x1b70: sub x10, x9, #0x2, lsl #12 *)
  w 0xd106014a; (* 0x1b74: sub x10, x10, #0x180 *)
  w 0x9275d15f; (* 0x1b78: and sp, x10, #0xfffffffffffff800 *)
  w 0x910c83ea; (* 0x1b7c: add x10, sp, #0x320 *)
  w 0xf9000140; (* 0x1b80: str x0, [x10] *)
  w 0xf9000942; (* 0x1b84: str x2, [x10, #16] *)
  w 0x910b43e9; (* 0x1b88: add x9, sp, #0x2d0 *)
  w 0x6f00e405; (* 0x1b8c: movi v5.2d, #0x0 *)
  w 0xad001525; (* 0x1b90: stp q5, q5, [x9] *)
  w 0xad011525; (* 0x1b94: stp q5, q5, [x9, #32] *)
  w 0x3d801125; (* 0x1b98: str q5, [x9, #64] *)
  w 0x9102804a; (* 0x1b9c: add x10, x2, #0xa0 *)
  w 0xad401945; (* 0x1ba0: ldp q5, q6, [x10] *)
  w 0xad414147; (* 0x1ba4: ldp q7, q16, [x10, #32] *)
  w 0x910d83e9; (* 0x1ba8: add x9, sp, #0x360 *)
  w 0xad001925; (* 0x1bac: stp q5, q6, [x9] *)
  w 0xad014127; (* 0x1bb0: stp q7, q16, [x9, #32] *)
  w 0xad421945; (* 0x1bb4: ldp q5, q6, [x10, #64] *)
  w 0xad434147; (* 0x1bb8: ldp q7, q16, [x10, #96] *)
  w 0x910e83e9; (* 0x1bbc: add x9, sp, #0x3a0 *)
  w 0xad001925; (* 0x1bc0: stp q5, q6, [x9] *)
  w 0xad014127; (* 0x1bc4: stp q7, q16, [x9, #32] *)
  w 0xad441945; (* 0x1bc8: ldp q5, q6, [x10, #128] *)
  w 0xad454147; (* 0x1bcc: ldp q7, q16, [x10, #160] *)
  w 0x911b43e9; (* 0x1bd0: add x9, sp, #0x6d0 *)
  w 0xad001925; (* 0x1bd4: stp q5, q6, [x9] *)
  w 0xad014127; (* 0x1bd8: stp q7, q16, [x9, #32] *)
  w 0xad461945; (* 0x1bdc: ldp q5, q6, [x10, #192] *)
  w 0xad474147; (* 0x1be0: ldp q7, q16, [x10, #224] *)
  w 0x911c43e9; (* 0x1be4: add x9, sp, #0x710 *)
  w 0xad001925; (* 0x1be8: stp q5, q6, [x9] *)
  w 0xad014127; (* 0x1bec: stp q7, q16, [x9, #32] *)
  w 0xad481945; (* 0x1bf0: ldp q5, q6, [x10, #256] *)
  w 0xad494147; (* 0x1bf4: ldp q7, q16, [x10, #288] *)
  w 0x911d43e9; (* 0x1bf8: add x9, sp, #0x750 *)
  w 0xad001925; (* 0x1bfc: stp q5, q6, [x9] *)
  w 0xad014127; (* 0x1c00: stp q7, q16, [x9, #32] *)
  w 0xaa0203e9; (* 0x1c04: mov x9, x2 *)
  w 0xad405d36; (* 0x1c08: ldp q22, q23, [x9] *)
  w 0xad416538; (* 0x1c0c: ldp q24, q25, [x9, #32] *)
  w 0xad426d3a; (* 0x1c10: ldp q26, q27, [x9, #64] *)
  w 0xad43753c; (* 0x1c14: ldp q28, q29, [x9, #96] *)
  w 0xad447d3e; (* 0x1c18: ldp q30, q31, [x9, #128] *)
  w 0x6f00e400; (* 0x1c1c: movi v0.2d, #0x0 *)
  w 0x6f00e401; (* 0x1c20: movi v1.2d, #0x0 *)
  w 0x6f00e402; (* 0x1c24: movi v2.2d, #0x0 *)
  w 0x6f00e403; (* 0x1c28: movi v3.2d, #0x0 *)
  w 0x6f00e404; (* 0x1c2c: movi v4.2d, #0x0 *)
  w 0xaa0103fb; (* 0x1c30: mov x27, x1 *)
  w 0x914007fc; (* 0x1c34: add x28, sp, #0x1, lsl #12 *)
  w 0x9120039c; (* 0x1c38: add x28, x28, #0x800 *)
  w 0xd280005a; (* 0x1c3c: mov x26, #0x2 // #2 *)
  w 0x91000360; (* 0x1c40: add x0, x27, #0x0 *)
  w 0x91028361; (* 0x1c44: add x1, x27, #0xa0 *)
  w 0x91000384; (* 0x1c48: add x4, x28, #0x0 *)
  w 0x91014385; (* 0x1c4c: add x5, x28, #0x50 *)
  w 0x97fffefc; (* 0x1c50: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x91014385; (* 0x1c54: add x5, x28, #0x50 *)
  w 0x97ffff8a; (* 0x1c58: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x91050360; (* 0x1c5c: add x0, x27, #0x140 *)
  w 0x91078361; (* 0x1c60: add x1, x27, #0x1e0 *)
  w 0x91070384; (* 0x1c64: add x4, x28, #0x1c0 *)
  w 0x91084385; (* 0x1c68: add x5, x28, #0x210 *)
  w 0x97fffef5; (* 0x1c6c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x91084385; (* 0x1c70: add x5, x28, #0x210 *)
  w 0x97ffff83; (* 0x1c74: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x91014360; (* 0x1c78: add x0, x27, #0x50 *)
  w 0x9103c361; (* 0x1c7c: add x1, x27, #0xf0 *)
  w 0x910e0384; (* 0x1c80: add x4, x28, #0x380 *)
  w 0x910f4385; (* 0x1c84: add x5, x28, #0x3d0 *)
  w 0x97fffeee; (* 0x1c88: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x91064360; (* 0x1c8c: add x0, x27, #0x190 *)
  w 0x9108c361; (* 0x1c90: add x1, x27, #0x230 *)
  w 0x91108384; (* 0x1c94: add x4, x28, #0x420 *)
  w 0x9111c385; (* 0x1c98: add x5, x28, #0x470 *)
  w 0x97fffee9; (* 0x1c9c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x910a037b; (* 0x1ca0: add x27, x27, #0x280 *)
  w 0x9113039c; (* 0x1ca4: add x28, x28, #0x4c0 *)
  w 0xf100075a; (* 0x1ca8: subs x26, x26, #0x1 *)
  w 0x54fffca1; (* 0x1cac: b.ne 1c40 <Lp521_jscalarmulbase_alt_cb_n1_1> // b.any *)
  w 0xaa1b03f8; (* 0x1cb0: mov x24, x27 *)
  w 0x914007fc; (* 0x1cb4: add x28, sp, #0x1, lsl #12 *)
  w 0x9120039c; (* 0x1cb8: add x28, x28, #0x800 *)
  w 0x91400bfb; (* 0x1cbc: add x27, sp, #0x2, lsl #12 *)
  w 0x914007f9; (* 0x1cc0: add x25, sp, #0x1, lsl #12 *)
  w 0x91330339; (* 0x1cc4: add x25, x25, #0xcc0 *)
  w 0x9105c3e2; (* 0x1cc8: add x2, sp, #0x170 *)
  w 0x91014380; (* 0x1ccc: add x0, x28, #0x50 *)
  w 0x91084381; (* 0x1cd0: add x1, x28, #0x210 *)
  w 0x911e43e4; (* 0x1cd4: add x4, sp, #0x790 *)
  w 0x97fffc1a; (* 0x1cd8: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x91084380; (* 0x1cdc: add x0, x28, #0x210 *)
  w 0x910f4381; (* 0x1ce0: add x1, x28, #0x3d0 *)
  w 0x9137c3e4; (* 0x1ce4: add x4, sp, #0xdf0 *)
  w 0x97fffd66; (* 0x1ce8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x1cec: add x0, sp, #0xdf0 *)
  w 0x9137c3e1; (* 0x1cf0: add x1, sp, #0xdf0 *)
  w 0x913d83e4; (* 0x1cf4: add x4, sp, #0xf60 *)
  w 0x97fffd62; (* 0x1cf8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x91014380; (* 0x1cfc: add x0, x28, #0x50 *)
  w 0x9111c381; (* 0x1d00: add x1, x28, #0x470 *)
  w 0xd13cc364; (* 0x1d04: sub x4, x27, #0xf30 *)
  w 0x97fffd5e; (* 0x1d08: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd13cc360; (* 0x1d0c: sub x0, x27, #0xf30 *)
  w 0x91000381; (* 0x1d10: add x1, x28, #0x0 *)
  w 0xd1370364; (* 0x1d14: sub x4, x27, #0xdc0 *)
  w 0x97fffd5a; (* 0x1d18: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd13cc360; (* 0x1d1c: sub x0, x27, #0xf30 *)
  w 0x91070381; (* 0x1d20: add x1, x28, #0x1c0 *)
  w 0xd1314364; (* 0x1d24: sub x4, x27, #0xc50 *)
  w 0x97fffc06; (* 0x1d28: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x1d2c: add x0, sp, #0xf60 *)
  w 0x913d83e1; (* 0x1d30: add x1, sp, #0xf60 *)
  w 0xd1300364; (* 0x1d34: sub x4, x27, #0xc00 *)
  w 0x97fffc02; (* 0x1d38: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1314369; (* 0x1d3c: sub x9, x27, #0xc50 *)
  w 0xad401925; (* 0x1d40: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x1d44: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x1d48: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x1d4c: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x1d50: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x1d54: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x1d58: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x1d5c: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x1d60: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x1d64: sub v4.2d, v18.2d, v17.2d *)
  w 0xd1370360; (* 0x1d68: sub x0, x27, #0xdc0 *)
  w 0xd1370361; (* 0x1d6c: sub x1, x27, #0xdc0 *)
  w 0xd12ec364; (* 0x1d70: sub x4, x27, #0xbb0 *)
  w 0x97fffaa3; (* 0x1d74: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1300369; (* 0x1d78: sub x9, x27, #0xc00 *)
  w 0xad401925; (* 0x1d7c: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x1d80: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x1d84: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x1d88: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x1d8c: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x1d90: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x1d94: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x1d98: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x1d9c: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x1da0: sub v4.2d, v18.2d, v17.2d *)
  w 0xd13cc360; (* 0x1da4: sub x0, x27, #0xf30 *)
  w 0x9137c3e1; (* 0x1da8: add x1, sp, #0xdf0 *)
  w 0xd12d8364; (* 0x1dac: sub x4, x27, #0xb60 *)
  w 0x97fffa94; (* 0x1db0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd12ec360; (* 0x1db4: sub x0, x27, #0xbb0 *)
  w 0xd1314361; (* 0x1db8: sub x1, x27, #0xc50 *)
  w 0x911b43e3; (* 0x1dbc: add x3, sp, #0x6d0 *)
  w 0xd13cc364; (* 0x1dc0: sub x4, x27, #0xf30 *)
  w 0x97fffeef; (* 0x1dc4: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x91014320; (* 0x1dc8: add x0, x25, #0x50 *)
  w 0x91084321; (* 0x1dcc: add x1, x25, #0x210 *)
  w 0xd12c4364; (* 0x1dd0: sub x4, x27, #0xb10 *)
  w 0x97fffd2b; (* 0x1dd4: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd12d8360; (* 0x1dd8: sub x0, x27, #0xb60 *)
  w 0xd1300361; (* 0x1ddc: sub x1, x27, #0xc00 *)
  w 0x911b43e3; (* 0x1de0: add x3, sp, #0x6d0 *)
  w 0xd13b8364; (* 0x1de4: sub x4, x27, #0xee0 *)
  w 0x97fffee6; (* 0x1de8: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd12ec360; (* 0x1dec: sub x0, x27, #0xbb0 *)
  w 0xd12d8361; (* 0x1df0: sub x1, x27, #0xb60 *)
  w 0xd13a4364; (* 0x1df4: sub x4, x27, #0xe90 *)
  w 0xd1390365; (* 0x1df8: sub x5, x27, #0xe40 *)
  w 0x97fffe91; (* 0x1dfc: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd12c4360; (* 0x1e00: sub x0, x27, #0xb10 *)
  w 0x910e0381; (* 0x1e04: add x1, x28, #0x380 *)
  w 0xd1268364; (* 0x1e08: sub x4, x27, #0x9a0 *)
  w 0x97fffd1d; (* 0x1e0c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd12c4360; (* 0x1e10: sub x0, x27, #0xb10 *)
  w 0x91108381; (* 0x1e14: add x1, x28, #0x420 *)
  w 0xd1314364; (* 0x1e18: sub x4, x27, #0xc50 *)
  w 0x97fffbc9; (* 0x1e1c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1268360; (* 0x1e20: sub x0, x27, #0x9a0 *)
  w 0xd1390361; (* 0x1e24: sub x1, x27, #0xe40 *)
  w 0xd1300364; (* 0x1e28: sub x4, x27, #0xc00 *)
  w 0x97fffbc5; (* 0x1e2c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x1e30: add x0, sp, #0xf60 *)
  w 0xd13cc361; (* 0x1e34: sub x1, x27, #0xf30 *)
  w 0xd12ec364; (* 0x1e38: sub x4, x27, #0xbb0 *)
  w 0x97fffd11; (* 0x1e3c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd1314369; (* 0x1e40: sub x9, x27, #0xc50 *)
  w 0xad400520; (* 0x1e44: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x1e48: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x1e4c: ldr q4, [x9, #64] *)
  w 0xd1370360; (* 0x1e50: sub x0, x27, #0xdc0 *)
  w 0xd13b8361; (* 0x1e54: sub x1, x27, #0xee0 *)
  w 0x913d83e4; (* 0x1e58: add x4, sp, #0xf60 *)
  w 0x97fffa69; (* 0x1e5c: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1300369; (* 0x1e60: sub x9, x27, #0xc00 *)
  w 0xad400520; (* 0x1e64: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x1e68: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x1e6c: ldr q4, [x9, #64] *)
  w 0xd12ec360; (* 0x1e70: sub x0, x27, #0xbb0 *)
  w 0xd12ec361; (* 0x1e74: sub x1, x27, #0xbb0 *)
  w 0x913ec3e4; (* 0x1e78: add x4, sp, #0xfb0 *)
  w 0x97fffa61; (* 0x1e7c: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x9137c3e0; (* 0x1e80: add x0, sp, #0xdf0 *)
  w 0xd1390361; (* 0x1e84: sub x1, x27, #0xe40 *)
  w 0xd1400764; (* 0x1e88: sub x4, x27, #0x1, lsl #12 *)
  w 0x97fffbad; (* 0x1e8c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x1e90: add x0, sp, #0xf60 *)
  w 0x913ec3e1; (* 0x1e94: add x1, sp, #0xfb0 *)
  w 0x9137c3e4; (* 0x1e98: add x4, sp, #0xdf0 *)
  w 0x913903e5; (* 0x1e9c: add x5, sp, #0xe40 *)
  w 0x97fffe68; (* 0x1ea0: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1268360; (* 0x1ea4: sub x0, x27, #0x9a0 *)
  w 0x913903e1; (* 0x1ea8: add x1, sp, #0xe40 *)
  w 0x913a43e4; (* 0x1eac: add x4, sp, #0xe90 *)
  w 0x97fffba4; (* 0x1eb0: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1400760; (* 0x1eb4: sub x0, x27, #0x1, lsl #12 *)
  w 0x910b43e1; (* 0x1eb8: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x1ebc: add x3, sp, #0x750 *)
  w 0xd1390364; (* 0x1ec0: sub x4, x27, #0xe40 *)
  w 0x97fffeaf; (* 0x1ec4: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd1390365; (* 0x1ec8: sub x5, x27, #0xe40 *)
  w 0x97fffeed; (* 0x1ecc: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd1390360; (* 0x1ed0: sub x0, x27, #0xe40 *)
  w 0xd13a4361; (* 0x1ed4: sub x1, x27, #0xe90 *)
  w 0x913b83e4; (* 0x1ed8: add x4, sp, #0xee0 *)
  w 0x97fffce9; (* 0x1edc: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913a43e0; (* 0x1ee0: add x0, sp, #0xe90 *)
  w 0x910b43e1; (* 0x1ee4: add x1, sp, #0x2d0 *)
  w 0x911c43e3; (* 0x1ee8: add x3, sp, #0x710 *)
  w 0xd13ec364; (* 0x1eec: sub x4, x27, #0xfb0 *)
  w 0x97fffea4; (* 0x1ef0: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd13ec365; (* 0x1ef4: sub x5, x27, #0xfb0 *)
  w 0x97fffee2; (* 0x1ef8: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd1390360; (* 0x1efc: sub x0, x27, #0xe40 *)
  w 0xd12ec361; (* 0x1f00: sub x1, x27, #0xbb0 *)
  w 0x913903e4; (* 0x1f04: add x4, sp, #0xe40 *)
  w 0x97fffb8e; (* 0x1f08: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913b83e0; (* 0x1f0c: add x0, sp, #0xee0 *)
  w 0x913b83e1; (* 0x1f10: add x1, sp, #0xee0 *)
  w 0xd1390364; (* 0x1f14: sub x4, x27, #0xe40 *)
  w 0x97fffcda; (* 0x1f18: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913903e9; (* 0x1f1c: add x9, sp, #0xe40 *)
  w 0xad401925; (* 0x1f20: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x1f24: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x1f28: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x1f2c: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x1f30: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x1f34: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x1f38: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x1f3c: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x1f40: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x1f44: sub v4.2d, v18.2d, v17.2d *)
  w 0xd13ec360; (* 0x1f48: sub x0, x27, #0xfb0 *)
  w 0x91084321; (* 0x1f4c: add x1, x25, #0x210 *)
  w 0x912403e4; (* 0x1f50: add x4, sp, #0x900 *)
  w 0x97fffa2b; (* 0x1f54: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1390360; (* 0x1f58: sub x0, x27, #0xe40 *)
  w 0x9137c3e1; (* 0x1f5c: add x1, sp, #0xdf0 *)
  w 0x912c43e4; (* 0x1f60: add x4, sp, #0xb10 *)
  w 0x97fffcc7; (* 0x1f64: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x912403e0; (* 0x1f68: add x0, sp, #0x900 *)
  w 0x913903e1; (* 0x1f6c: add x1, sp, #0xe40 *)
  w 0x911b43e3; (* 0x1f70: add x3, sp, #0x6d0 *)
  w 0x9137c3e4; (* 0x1f74: add x4, sp, #0xdf0 *)
  w 0x97fffe82; (* 0x1f78: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x91014320; (* 0x1f7c: add x0, x25, #0x50 *)
  w 0xd13ec361; (* 0x1f80: sub x1, x27, #0xfb0 *)
  w 0x913903e4; (* 0x1f84: add x4, sp, #0xe40 *)
  w 0x97fffb6e; (* 0x1f88: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x91014320; (* 0x1f8c: add x0, x25, #0x50 *)
  w 0x912c43e1; (* 0x1f90: add x1, sp, #0xb10 *)
  w 0x913203e4; (* 0x1f94: add x4, sp, #0xc80 *)
  w 0x97fffcba; (* 0x1f98: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913b83e0; (* 0x1f9c: add x0, sp, #0xee0 *)
  w 0x9137c3e1; (* 0x1fa0: add x1, sp, #0xdf0 *)
  w 0x912683e4; (* 0x1fa4: add x4, sp, #0x9a0 *)
  w 0x97fffcb6; (* 0x1fa8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913903e9; (* 0x1fac: add x9, sp, #0xe40 *)
  w 0xad400520; (* 0x1fb0: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x1fb4: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x1fb8: ldr q4, [x9, #64] *)
  w 0xd28001da; (* 0x1fbc: mov x26, #0xe // #14 *)
  w 0xaa1c03e9; (* 0x1fc0: mov x9, x28 *)
  w 0xaa1903fc; (* 0x1fc4: mov x28, x25 *)
  w 0xaa0903f9; (* 0x1fc8: mov x25, x9 *)
  w 0xf90197fa; (* 0x1fcc: str x26, [sp, #808] *)
  w 0x912683e0; (* 0x1fd0: add x0, sp, #0x9a0 *)
  w 0x912683e1; (* 0x1fd4: add x1, sp, #0x9a0 *)
  w 0x912543e4; (* 0x1fd8: add x4, sp, #0x950 *)
  w 0x97fffa09; (* 0x1fdc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x912c43e0; (* 0x1fe0: add x0, sp, #0xb10 *)
  w 0x910f4381; (* 0x1fe4: add x1, x28, #0x3d0 *)
  w 0x9137c3e4; (* 0x1fe8: add x4, sp, #0xdf0 *)
  w 0x97fffca5; (* 0x1fec: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x91000300; (* 0x1ff0: add x0, x24, #0x0 *)
  w 0x91028301; (* 0x1ff4: add x1, x24, #0xa0 *)
  w 0x91000324; (* 0x1ff8: add x4, x25, #0x0 *)
  w 0x91014325; (* 0x1ffc: add x5, x25, #0x50 *)
  w 0x97fffe10; (* 0x2000: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x913203e0; (* 0x2004: add x0, sp, #0xc80 *)
  w 0x9111c381; (* 0x2008: add x1, x28, #0x470 *)
  w 0x913d83e4; (* 0x200c: add x4, sp, #0xf60 *)
  w 0x97fffc9c; (* 0x2010: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x91014325; (* 0x2014: add x5, x25, #0x50 *)
  w 0x97fffe9a; (* 0x2018: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x9137c3e0; (* 0x201c: add x0, sp, #0xdf0 *)
  w 0x91000381; (* 0x2020: add x1, x28, #0x0 *)
  w 0xd13cc364; (* 0x2024: sub x4, x27, #0xf30 *)
  w 0x97fffc96; (* 0x2028: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x91050300; (* 0x202c: add x0, x24, #0x140 *)
  w 0x91078301; (* 0x2030: add x1, x24, #0x1e0 *)
  w 0x91070324; (* 0x2034: add x4, x25, #0x1c0 *)
  w 0x91084325; (* 0x2038: add x5, x25, #0x210 *)
  w 0x97fffe01; (* 0x203c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x9137c3e0; (* 0x2040: add x0, sp, #0xdf0 *)
  w 0x91070381; (* 0x2044: add x1, x28, #0x1c0 *)
  w 0xd1370364; (* 0x2048: sub x4, x27, #0xdc0 *)
  w 0x97fffb3d; (* 0x204c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x91014300; (* 0x2050: add x0, x24, #0x50 *)
  w 0x9103c301; (* 0x2054: add x1, x24, #0xf0 *)
  w 0x910e0324; (* 0x2058: add x4, x25, #0x380 *)
  w 0x910f4325; (* 0x205c: add x5, x25, #0x3d0 *)
  w 0x97fffdf8; (* 0x2060: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x913d83e0; (* 0x2064: add x0, sp, #0xf60 *)
  w 0x913d83e1; (* 0x2068: add x1, sp, #0xf60 *)
  w 0xd135c364; (* 0x206c: sub x4, x27, #0xd70 *)
  w 0x97fffb34; (* 0x2070: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x91064300; (* 0x2074: add x0, x24, #0x190 *)
  w 0x9108c301; (* 0x2078: add x1, x24, #0x230 *)
  w 0x91108324; (* 0x207c: add x4, x25, #0x420 *)
  w 0x9111c325; (* 0x2080: add x5, x25, #0x470 *)
  w 0x97fffdef; (* 0x2084: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x910a0318; (* 0x2088: add x24, x24, #0x280 *)
  w 0xd1370369; (* 0x208c: sub x9, x27, #0xdc0 *)
  w 0xad401925; (* 0x2090: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x2094: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x2098: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x209c: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x20a0: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x20a4: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x20a8: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x20ac: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x20b0: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x20b4: sub v4.2d, v18.2d, v17.2d *)
  w 0xd13cc360; (* 0x20b8: sub x0, x27, #0xf30 *)
  w 0xd13cc361; (* 0x20bc: sub x1, x27, #0xf30 *)
  w 0xd1348364; (* 0x20c0: sub x4, x27, #0xd20 *)
  w 0x97fff9cf; (* 0x20c4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd135c369; (* 0x20c8: sub x9, x27, #0xd70 *)
  w 0xad401925; (* 0x20cc: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x20d0: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x20d4: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x20d8: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x20dc: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x20e0: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x20e4: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x20e8: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x20ec: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x20f0: sub v4.2d, v18.2d, v17.2d *)
  w 0x9137c3e0; (* 0x20f4: add x0, sp, #0xdf0 *)
  w 0x912683e1; (* 0x20f8: add x1, sp, #0x9a0 *)
  w 0xd1334364; (* 0x20fc: sub x4, x27, #0xcd0 *)
  w 0x97fff9c0; (* 0x2100: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1348360; (* 0x2104: sub x0, x27, #0xd20 *)
  w 0xd1370361; (* 0x2108: sub x1, x27, #0xdc0 *)
  w 0x911b43e3; (* 0x210c: add x3, sp, #0x6d0 *)
  w 0x9137c3e4; (* 0x2110: add x4, sp, #0xdf0 *)
  w 0x97fffe1b; (* 0x2114: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd1348360; (* 0x2118: sub x0, x27, #0xd20 *)
  w 0x912403e1; (* 0x211c: add x1, sp, #0x900 *)
  w 0x913903e4; (* 0x2120: add x4, sp, #0xe40 *)
  w 0xd1320365; (* 0x2124: sub x5, x27, #0xc80 *)
  w 0x97fffdc6; (* 0x2128: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1320365; (* 0x212c: sub x5, x27, #0xc80 *)
  w 0x97fffe54; (* 0x2130: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x91014320; (* 0x2134: add x0, x25, #0x50 *)
  w 0x91084321; (* 0x2138: add x1, x25, #0x210 *)
  w 0xd12c4364; (* 0x213c: sub x4, x27, #0xb10 *)
  w 0x97fffc50; (* 0x2140: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd1334360; (* 0x2144: sub x0, x27, #0xcd0 *)
  w 0xd135c361; (* 0x2148: sub x1, x27, #0xd70 *)
  w 0x911b43e3; (* 0x214c: add x3, sp, #0x6d0 *)
  w 0x913a43e4; (* 0x2150: add x4, sp, #0xe90 *)
  w 0x97fffe0b; (* 0x2154: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd1334360; (* 0x2158: sub x0, x27, #0xcd0 *)
  w 0x912403e1; (* 0x215c: add x1, sp, #0x900 *)
  w 0x913b83e4; (* 0x2160: add x4, sp, #0xee0 *)
  w 0xd1370365; (* 0x2164: sub x5, x27, #0xdc0 *)
  w 0x97fffdb6; (* 0x2168: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd12c4360; (* 0x216c: sub x0, x27, #0xb10 *)
  w 0x910e0381; (* 0x2170: add x1, x28, #0x380 *)
  w 0xd1268364; (* 0x2174: sub x4, x27, #0x9a0 *)
  w 0x97fffc42; (* 0x2178: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd12c4360; (* 0x217c: sub x0, x27, #0xb10 *)
  w 0x91108381; (* 0x2180: add x1, x28, #0x420 *)
  w 0xd135c364; (* 0x2184: sub x4, x27, #0xd70 *)
  w 0x97fffaee; (* 0x2188: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1320360; (* 0x218c: sub x0, x27, #0xc80 *)
  w 0xd1370361; (* 0x2190: sub x1, x27, #0xdc0 *)
  w 0xd1348364; (* 0x2194: sub x4, x27, #0xd20 *)
  w 0x97fffaea; (* 0x2198: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x219c: add x0, sp, #0xf60 *)
  w 0x9137c3e1; (* 0x21a0: add x1, sp, #0xdf0 *)
  w 0xd12c4364; (* 0x21a4: sub x4, x27, #0xb10 *)
  w 0x97fffc36; (* 0x21a8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd135c369; (* 0x21ac: sub x9, x27, #0xd70 *)
  w 0xad400520; (* 0x21b0: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x21b4: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x21b8: ldr q4, [x9, #64] *)
  w 0xd13cc360; (* 0x21bc: sub x0, x27, #0xf30 *)
  w 0x913a43e1; (* 0x21c0: add x1, sp, #0xe90 *)
  w 0x9137c3e4; (* 0x21c4: add x4, sp, #0xdf0 *)
  w 0x97fff98e; (* 0x21c8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1348369; (* 0x21cc: sub x9, x27, #0xd20 *)
  w 0xad400520; (* 0x21d0: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x21d4: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x21d8: ldr q4, [x9, #64] *)
  w 0xd12c4360; (* 0x21dc: sub x0, x27, #0xb10 *)
  w 0xd12c4361; (* 0x21e0: sub x1, x27, #0xb10 *)
  w 0x913a43e4; (* 0x21e4: add x4, sp, #0xe90 *)
  w 0x97fff986; (* 0x21e8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x9137c3e0; (* 0x21ec: add x0, sp, #0xdf0 *)
  w 0x912543e1; (* 0x21f0: add x1, sp, #0x950 *)
  w 0x913cc3e4; (* 0x21f4: add x4, sp, #0xf30 *)
  w 0x913e03e5; (* 0x21f8: add x5, sp, #0xf80 *)
  w 0x97fffd91; (* 0x21fc: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x913e03e5; (* 0x2200: add x5, sp, #0xf80 *)
  w 0x97fffe1f; (* 0x2204: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x913e03e0; (* 0x2208: add x0, sp, #0xf80 *)
  w 0xd1370361; (* 0x220c: sub x1, x27, #0xdc0 *)
  w 0x9137c3e4; (* 0x2210: add x4, sp, #0xdf0 *)
  w 0x97fffacb; (* 0x2214: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913a43e0; (* 0x2218: add x0, sp, #0xe90 *)
  w 0x912543e1; (* 0x221c: add x1, sp, #0x950 *)
  w 0x913e03e4; (* 0x2220: add x4, sp, #0xf80 *)
  w 0x913f43e5; (* 0x2224: add x5, sp, #0xfd0 *)
  w 0x97fffd86; (* 0x2228: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1320360; (* 0x222c: sub x0, x27, #0xc80 *)
  w 0x913f43e1; (* 0x2230: add x1, sp, #0xfd0 *)
  w 0xd13f8364; (* 0x2234: sub x4, x27, #0xfe0 *)
  w 0x97fffc12; (* 0x2238: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x223c: add x0, sp, #0xdf0 *)
  w 0x910b43e1; (* 0x2240: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x2244: add x3, sp, #0x750 *)
  w 0xd139c364; (* 0x2248: sub x4, x27, #0xe70 *)
  w 0x97fffdcd; (* 0x224c: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd139c365; (* 0x2250: sub x5, x27, #0xe70 *)
  w 0x97fffe0b; (* 0x2254: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd139c360; (* 0x2258: sub x0, x27, #0xe70 *)
  w 0x913903e1; (* 0x225c: add x1, sp, #0xe40 *)
  w 0xd1340364; (* 0x2260: sub x4, x27, #0xd00 *)
  w 0x97fffc07; (* 0x2264: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd139c360; (* 0x2268: sub x0, x27, #0xe70 *)
  w 0x913b83e1; (* 0x226c: add x1, sp, #0xee0 *)
  w 0x9137c3e4; (* 0x2270: add x4, sp, #0xdf0 *)
  w 0x97fffab3; (* 0x2274: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd13f8360; (* 0x2278: sub x0, x27, #0xfe0 *)
  w 0xd13f8361; (* 0x227c: sub x1, x27, #0xfe0 *)
  w 0x913903e4; (* 0x2280: add x4, sp, #0xe40 *)
  w 0x97fffaaf; (* 0x2284: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x9137c3e9; (* 0x2288: add x9, sp, #0xdf0 *)
  w 0xad401925; (* 0x228c: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x2290: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x2294: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x2298: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x229c: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x22a0: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x22a4: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x22a8: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x22ac: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x22b0: sub v4.2d, v18.2d, v17.2d *)
  w 0xd1340360; (* 0x22b4: sub x0, x27, #0xd00 *)
  w 0xd1340361; (* 0x22b8: sub x1, x27, #0xd00 *)
  w 0x913a43e4; (* 0x22bc: add x4, sp, #0xe90 *)
  w 0x97fff950; (* 0x22c0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913903e9; (* 0x22c4: add x9, sp, #0xe40 *)
  w 0xad401925; (* 0x22c8: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x22cc: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x22d0: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x22d4: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x22d8: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x22dc: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x22e0: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x22e4: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x22e8: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x22ec: sub v4.2d, v18.2d, v17.2d *)
  w 0xd139c360; (* 0x22f0: sub x0, x27, #0xe70 *)
  w 0xd12c4361; (* 0x22f4: sub x1, x27, #0xb10 *)
  w 0x913b83e4; (* 0x22f8: add x4, sp, #0xee0 *)
  w 0x97fff941; (* 0x22fc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913a43e0; (* 0x2300: add x0, sp, #0xe90 *)
  w 0x9137c3e1; (* 0x2304: add x1, sp, #0xdf0 *)
  w 0x911b43e3; (* 0x2308: add x3, sp, #0x6d0 *)
  w 0x913f43e4; (* 0x230c: add x4, sp, #0xfd0 *)
  w 0x97fffd9c; (* 0x2310: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x912683e0; (* 0x2314: add x0, sp, #0x9a0 *)
  w 0xd12c4361; (* 0x2318: sub x1, x27, #0xb10 *)
  w 0xd139c364; (* 0x231c: sub x4, x27, #0xe70 *)
  w 0x97fffbd8; (* 0x2320: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913b83e0; (* 0x2324: add x0, sp, #0xee0 *)
  w 0x913903e1; (* 0x2328: add x1, sp, #0xe40 *)
  w 0x911b43e3; (* 0x232c: add x3, sp, #0x6d0 *)
  w 0x9137c3e4; (* 0x2330: add x4, sp, #0xdf0 *)
  w 0x97fffd93; (* 0x2334: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x913a43e0; (* 0x2338: add x0, sp, #0xe90 *)
  w 0x913b83e1; (* 0x233c: add x1, sp, #0xee0 *)
  w 0x913903e4; (* 0x2340: add x4, sp, #0xe40 *)
  w 0xd12e4365; (* 0x2344: sub x5, x27, #0xb90 *)
  w 0x97fffd3e; (* 0x2348: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd12e4365; (* 0x234c: sub x5, x27, #0xb90 *)
  w 0x97fffdcc; (* 0x2350: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd139c360; (* 0x2354: sub x0, x27, #0xe70 *)
  w 0x913cc3e1; (* 0x2358: add x1, sp, #0xf30 *)
  w 0x913a43e4; (* 0x235c: add x4, sp, #0xe90 *)
  w 0x97fffa78; (* 0x2360: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd139c360; (* 0x2364: sub x0, x27, #0xe70 *)
  w 0x913e03e1; (* 0x2368: add x1, sp, #0xf80 *)
  w 0x913b83e4; (* 0x236c: add x4, sp, #0xee0 *)
  w 0x97fffa74; (* 0x2370: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd12e4360; (* 0x2374: sub x0, x27, #0xb90 *)
  w 0xd1268361; (* 0x2378: sub x1, x27, #0x9a0 *)
  w 0x913cc3e4; (* 0x237c: add x4, sp, #0xf30 *)
  w 0x97fffa70; (* 0x2380: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd13f8360; (* 0x2384: sub x0, x27, #0xfe0 *)
  w 0x913f43e1; (* 0x2388: add x1, sp, #0xfd0 *)
  w 0xd139c364; (* 0x238c: sub x4, x27, #0xe70 *)
  w 0x97fffbbc; (* 0x2390: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913b83e9; (* 0x2394: add x9, sp, #0xee0 *)
  w 0xad400520; (* 0x2398: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x239c: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x23a0: ldr q4, [x9, #64] *)
  w 0xd1340360; (* 0x23a4: sub x0, x27, #0xd00 *)
  w 0x9137c3e1; (* 0x23a8: add x1, sp, #0xdf0 *)
  w 0x913e03e4; (* 0x23ac: add x4, sp, #0xf80 *)
  w 0x97fff914; (* 0x23b0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913cc3e9; (* 0x23b4: add x9, sp, #0xf30 *)
  w 0xad400520; (* 0x23b8: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x23bc: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x23c0: ldr q4, [x9, #64] *)
  w 0xd139c360; (* 0x23c4: sub x0, x27, #0xe70 *)
  w 0xd139c361; (* 0x23c8: sub x1, x27, #0xe70 *)
  w 0x9137c3e4; (* 0x23cc: add x4, sp, #0xdf0 *)
  w 0x97fff90c; (* 0x23d0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd12e4360; (* 0x23d4: sub x0, x27, #0xb90 *)
  w 0x913a43e1; (* 0x23d8: add x1, sp, #0xe90 *)
  w 0x913b83e4; (* 0x23dc: add x4, sp, #0xee0 *)
  w 0x97fffa58; (* 0x23e0: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913e03e0; (* 0x23e4: add x0, sp, #0xf80 *)
  w 0x9137c3e1; (* 0x23e8: add x1, sp, #0xdf0 *)
  w 0x913a43e4; (* 0x23ec: add x4, sp, #0xe90 *)
  w 0x913cc3e5; (* 0x23f0: add x5, sp, #0xf30 *)
  w 0x97fffd13; (* 0x23f4: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1268360; (* 0x23f8: sub x0, x27, #0x9a0 *)
  w 0x913cc3e1; (* 0x23fc: add x1, sp, #0xf30 *)
  w 0x9137c3e4; (* 0x2400: add x4, sp, #0xdf0 *)
  w 0x97fffa4f; (* 0x2404: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913b83e0; (* 0x2408: add x0, sp, #0xee0 *)
  w 0x910b43e1; (* 0x240c: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x2410: add x3, sp, #0x750 *)
  w 0x913cc3e4; (* 0x2414: add x4, sp, #0xf30 *)
  w 0x97fffd5a; (* 0x2418: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x913cc3e5; (* 0x241c: add x5, sp, #0xf30 *)
  w 0x97fffd98; (* 0x2420: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x913cc3e0; (* 0x2424: add x0, sp, #0xf30 *)
  w 0x913903e1; (* 0x2428: add x1, sp, #0xe40 *)
  w 0xd1340364; (* 0x242c: sub x4, x27, #0xd00 *)
  w 0x97fffb94; (* 0x2430: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x2434: add x0, sp, #0xdf0 *)
  w 0x910b43e1; (* 0x2438: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x243c: add x3, sp, #0x750 *)
  w 0xd12e4364; (* 0x2440: sub x4, x27, #0xb90 *)
  w 0x97fffd4f; (* 0x2444: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd12e4365; (* 0x2448: sub x5, x27, #0xb90 *)
  w 0x97fffd8d; (* 0x244c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x913cc3e0; (* 0x2450: add x0, sp, #0xf30 *)
  w 0xd139c361; (* 0x2454: sub x1, x27, #0xe70 *)
  w 0x9137c3e4; (* 0x2458: add x4, sp, #0xdf0 *)
  w 0x97fffa39; (* 0x245c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1340360; (* 0x2460: sub x0, x27, #0xd00 *)
  w 0xd1340361; (* 0x2464: sub x1, x27, #0xd00 *)
  w 0x913b83e4; (* 0x2468: add x4, sp, #0xee0 *)
  w 0x97fffb85; (* 0x246c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e9; (* 0x2470: add x9, sp, #0xdf0 *)
  w 0xad401925; (* 0x2474: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x2478: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x247c: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x2480: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x2484: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x2488: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x248c: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x2490: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x2494: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x2498: sub v4.2d, v18.2d, v17.2d *)
  w 0xd12e4360; (* 0x249c: sub x0, x27, #0xb90 *)
  w 0x91084321; (* 0x24a0: add x1, x25, #0x210 *)
  w 0x912403e4; (* 0x24a4: add x4, sp, #0x900 *)
  w 0x97fff8d6; (* 0x24a8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913b83e0; (* 0x24ac: add x0, sp, #0xee0 *)
  w 0x913a43e1; (* 0x24b0: add x1, sp, #0xe90 *)
  w 0x912c43e4; (* 0x24b4: add x4, sp, #0xb10 *)
  w 0x97fffb72; (* 0x24b8: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x912403e0; (* 0x24bc: add x0, sp, #0x900 *)
  w 0x9137c3e1; (* 0x24c0: add x1, sp, #0xdf0 *)
  w 0x911b43e3; (* 0x24c4: add x3, sp, #0x6d0 *)
  w 0x913903e4; (* 0x24c8: add x4, sp, #0xe40 *)
  w 0x97fffd2d; (* 0x24cc: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x91014320; (* 0x24d0: add x0, x25, #0x50 *)
  w 0xd12e4361; (* 0x24d4: sub x1, x27, #0xb90 *)
  w 0x9137c3e4; (* 0x24d8: add x4, sp, #0xdf0 *)
  w 0x97fffa19; (* 0x24dc: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x91014320; (* 0x24e0: add x0, x25, #0x50 *)
  w 0x912c43e1; (* 0x24e4: add x1, sp, #0xb10 *)
  w 0x913203e4; (* 0x24e8: add x4, sp, #0xc80 *)
  w 0x97fffb65; (* 0x24ec: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd1340360; (* 0x24f0: sub x0, x27, #0xd00 *)
  w 0x913903e1; (* 0x24f4: add x1, sp, #0xe40 *)
  w 0x912683e4; (* 0x24f8: add x4, sp, #0x9a0 *)
  w 0x97fffb61; (* 0x24fc: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e9; (* 0x2500: add x9, sp, #0xdf0 *)
  w 0xad400520; (* 0x2504: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x2508: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x250c: ldr q4, [x9, #64] *)
  w 0xf94197fa; (* 0x2510: ldr x26, [sp, #808] *)
  w 0xf100075a; (* 0x2514: subs x26, x26, #0x1 *)
  w 0x54ffd541; (* 0x2518: b.ne 1fc0 <Lp521_jscalarmulbase_alt_cb_n2_1> // b.any *)
  w 0xaa1c03e9; (* 0x251c: mov x9, x28 *)
  w 0xaa1903fc; (* 0x2520: mov x28, x25 *)
  w 0xaa0903f9; (* 0x2524: mov x25, x9 *)
  w 0x912683e0; (* 0x2528: add x0, sp, #0x9a0 *)
  w 0x912683e1; (* 0x252c: add x1, sp, #0x9a0 *)
  w 0x912543e4; (* 0x2530: add x4, sp, #0x950 *)
  w 0x97fff8b3; (* 0x2534: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x912c43e0; (* 0x2538: add x0, sp, #0xb10 *)
  w 0x910f4381; (* 0x253c: add x1, x28, #0x3d0 *)
  w 0x9137c3e4; (* 0x2540: add x4, sp, #0xdf0 *)
  w 0x97fffb4f; (* 0x2544: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913203e0; (* 0x2548: add x0, sp, #0xc80 *)
  w 0x9111c381; (* 0x254c: add x1, x28, #0x470 *)
  w 0x913d83e4; (* 0x2550: add x4, sp, #0xf60 *)
  w 0x97fffb4b; (* 0x2554: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x2558: add x0, sp, #0xdf0 *)
  w 0x91000381; (* 0x255c: add x1, x28, #0x0 *)
  w 0xd13cc364; (* 0x2560: sub x4, x27, #0xf30 *)
  w 0x97fffb47; (* 0x2564: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x2568: add x0, sp, #0xdf0 *)
  w 0x91070381; (* 0x256c: add x1, x28, #0x1c0 *)
  w 0xd1370364; (* 0x2570: sub x4, x27, #0xdc0 *)
  w 0x97fff9f3; (* 0x2574: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x2578: add x0, sp, #0xf60 *)
  w 0x913d83e1; (* 0x257c: add x1, sp, #0xf60 *)
  w 0xd135c364; (* 0x2580: sub x4, x27, #0xd70 *)
  w 0x97fff9ef; (* 0x2584: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1370369; (* 0x2588: sub x9, x27, #0xdc0 *)
  w 0xad401925; (* 0x258c: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x2590: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x2594: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x2598: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x259c: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x25a0: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x25a4: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x25a8: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x25ac: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x25b0: sub v4.2d, v18.2d, v17.2d *)
  w 0xd13cc360; (* 0x25b4: sub x0, x27, #0xf30 *)
  w 0xd13cc361; (* 0x25b8: sub x1, x27, #0xf30 *)
  w 0xd1348364; (* 0x25bc: sub x4, x27, #0xd20 *)
  w 0x97fff890; (* 0x25c0: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd135c369; (* 0x25c4: sub x9, x27, #0xd70 *)
  w 0xad401925; (* 0x25c8: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x25cc: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x25d0: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x25d4: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x25d8: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x25dc: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x25e0: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x25e4: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x25e8: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x25ec: sub v4.2d, v18.2d, v17.2d *)
  w 0x9137c3e0; (* 0x25f0: add x0, sp, #0xdf0 *)
  w 0x912683e1; (* 0x25f4: add x1, sp, #0x9a0 *)
  w 0xd1334364; (* 0x25f8: sub x4, x27, #0xcd0 *)
  w 0x97fff881; (* 0x25fc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1348360; (* 0x2600: sub x0, x27, #0xd20 *)
  w 0xd1370361; (* 0x2604: sub x1, x27, #0xdc0 *)
  w 0x911b43e3; (* 0x2608: add x3, sp, #0x6d0 *)
  w 0x9137c3e4; (* 0x260c: add x4, sp, #0xdf0 *)
  w 0x97fffcdc; (* 0x2610: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd1348360; (* 0x2614: sub x0, x27, #0xd20 *)
  w 0x912403e1; (* 0x2618: add x1, sp, #0x900 *)
  w 0x913903e4; (* 0x261c: add x4, sp, #0xe40 *)
  w 0xd1320365; (* 0x2620: sub x5, x27, #0xc80 *)
  w 0x97fffc87; (* 0x2624: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1320365; (* 0x2628: sub x5, x27, #0xc80 *)
  w 0x97fffd15; (* 0x262c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x911e43e0; (* 0x2630: add x0, sp, #0x790 *)
  w 0x911e43e1; (* 0x2634: add x1, sp, #0x790 *)
  w 0xd12c4364; (* 0x2638: sub x4, x27, #0xb10 *)
  w 0x97fffb11; (* 0x263c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd1334360; (* 0x2640: sub x0, x27, #0xcd0 *)
  w 0xd135c361; (* 0x2644: sub x1, x27, #0xd70 *)
  w 0x911b43e3; (* 0x2648: add x3, sp, #0x6d0 *)
  w 0x913a43e4; (* 0x264c: add x4, sp, #0xe90 *)
  w 0x97fffccc; (* 0x2650: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd1334360; (* 0x2654: sub x0, x27, #0xcd0 *)
  w 0x912403e1; (* 0x2658: add x1, sp, #0x900 *)
  w 0x913b83e4; (* 0x265c: add x4, sp, #0xee0 *)
  w 0xd1370365; (* 0x2660: sub x5, x27, #0xdc0 *)
  w 0x97fffc77; (* 0x2664: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd12c4360; (* 0x2668: sub x0, x27, #0xb10 *)
  w 0x910e0381; (* 0x266c: add x1, x28, #0x380 *)
  w 0x911e43e4; (* 0x2670: add x4, sp, #0x790 *)
  w 0x97fff9b3; (* 0x2674: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd12c4360; (* 0x2678: sub x0, x27, #0xb10 *)
  w 0x91108381; (* 0x267c: add x1, x28, #0x420 *)
  w 0xd135c364; (* 0x2680: sub x4, x27, #0xd70 *)
  w 0x97fff9af; (* 0x2684: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd1320360; (* 0x2688: sub x0, x27, #0xc80 *)
  w 0xd1370361; (* 0x268c: sub x1, x27, #0xdc0 *)
  w 0xd1348364; (* 0x2690: sub x4, x27, #0xd20 *)
  w 0x97fff9ab; (* 0x2694: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913d83e0; (* 0x2698: add x0, sp, #0xf60 *)
  w 0x9137c3e1; (* 0x269c: add x1, sp, #0xdf0 *)
  w 0xd12c4364; (* 0x26a0: sub x4, x27, #0xb10 *)
  w 0x97fffaf7; (* 0x26a4: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd135c369; (* 0x26a8: sub x9, x27, #0xd70 *)
  w 0xad400520; (* 0x26ac: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x26b0: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x26b4: ldr q4, [x9, #64] *)
  w 0xd13cc360; (* 0x26b8: sub x0, x27, #0xf30 *)
  w 0x913a43e1; (* 0x26bc: add x1, sp, #0xe90 *)
  w 0x9137c3e4; (* 0x26c0: add x4, sp, #0xdf0 *)
  w 0x97fff84f; (* 0x26c4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd1348369; (* 0x26c8: sub x9, x27, #0xd20 *)
  w 0xad400520; (* 0x26cc: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x26d0: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x26d4: ldr q4, [x9, #64] *)
  w 0xd12c4360; (* 0x26d8: sub x0, x27, #0xb10 *)
  w 0xd12c4361; (* 0x26dc: sub x1, x27, #0xb10 *)
  w 0x913a43e4; (* 0x26e0: add x4, sp, #0xe90 *)
  w 0x97fff847; (* 0x26e4: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x9137c3e0; (* 0x26e8: add x0, sp, #0xdf0 *)
  w 0x912543e1; (* 0x26ec: add x1, sp, #0x950 *)
  w 0x913cc3e4; (* 0x26f0: add x4, sp, #0xf30 *)
  w 0x913e03e5; (* 0x26f4: add x5, sp, #0xf80 *)
  w 0x97fffc52; (* 0x26f8: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0x913e03e5; (* 0x26fc: add x5, sp, #0xf80 *)
  w 0x97fffce0; (* 0x2700: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x913e03e0; (* 0x2704: add x0, sp, #0xf80 *)
  w 0xd1370361; (* 0x2708: sub x1, x27, #0xdc0 *)
  w 0x9137c3e4; (* 0x270c: add x4, sp, #0xdf0 *)
  w 0x97fff98c; (* 0x2710: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913a43e0; (* 0x2714: add x0, sp, #0xe90 *)
  w 0x912543e1; (* 0x2718: add x1, sp, #0x950 *)
  w 0x913e03e4; (* 0x271c: add x4, sp, #0xf80 *)
  w 0x913f43e5; (* 0x2720: add x5, sp, #0xfd0 *)
  w 0x97fffc47; (* 0x2724: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd1320360; (* 0x2728: sub x0, x27, #0xc80 *)
  w 0x913f43e1; (* 0x272c: add x1, sp, #0xfd0 *)
  w 0xd13f8364; (* 0x2730: sub x4, x27, #0xfe0 *)
  w 0x97fffad3; (* 0x2734: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x9137c3e0; (* 0x2738: add x0, sp, #0xdf0 *)
  w 0x910b43e1; (* 0x273c: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x2740: add x3, sp, #0x750 *)
  w 0xd139c364; (* 0x2744: sub x4, x27, #0xe70 *)
  w 0x97fffc8e; (* 0x2748: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd139c365; (* 0x274c: sub x5, x27, #0xe70 *)
  w 0x97fffccc; (* 0x2750: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd139c360; (* 0x2754: sub x0, x27, #0xe70 *)
  w 0x913903e1; (* 0x2758: add x1, sp, #0xe40 *)
  w 0xd1340364; (* 0x275c: sub x4, x27, #0xd00 *)
  w 0x97fffac8; (* 0x2760: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0xd139c360; (* 0x2764: sub x0, x27, #0xe70 *)
  w 0x913b83e1; (* 0x2768: add x1, sp, #0xee0 *)
  w 0x9137c3e4; (* 0x276c: add x4, sp, #0xdf0 *)
  w 0x97fff974; (* 0x2770: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd13f8360; (* 0x2774: sub x0, x27, #0xfe0 *)
  w 0xd13f8361; (* 0x2778: sub x1, x27, #0xfe0 *)
  w 0x913903e4; (* 0x277c: add x4, sp, #0xe40 *)
  w 0x97fff970; (* 0x2780: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x9137c3e9; (* 0x2784: add x9, sp, #0xdf0 *)
  w 0xad401925; (* 0x2788: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x278c: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x2790: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x2794: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x2798: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x279c: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x27a0: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x27a4: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x27a8: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x27ac: sub v4.2d, v18.2d, v17.2d *)
  w 0xd1340360; (* 0x27b0: sub x0, x27, #0xd00 *)
  w 0xd1340361; (* 0x27b4: sub x1, x27, #0xd00 *)
  w 0x913a43e4; (* 0x27b8: add x4, sp, #0xe90 *)
  w 0x97fff811; (* 0x27bc: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913903e9; (* 0x27c0: add x9, sp, #0xe40 *)
  w 0xad401925; (* 0x27c4: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x27c8: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x27cc: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x27d0: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x27d4: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x27d8: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x27dc: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x27e0: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x27e4: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x27e8: sub v4.2d, v18.2d, v17.2d *)
  w 0xd139c360; (* 0x27ec: sub x0, x27, #0xe70 *)
  w 0xd12c4361; (* 0x27f0: sub x1, x27, #0xb10 *)
  w 0x913b83e4; (* 0x27f4: add x4, sp, #0xee0 *)
  w 0x97fff802; (* 0x27f8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913a43e0; (* 0x27fc: add x0, sp, #0xe90 *)
  w 0x9137c3e1; (* 0x2800: add x1, sp, #0xdf0 *)
  w 0x911b43e3; (* 0x2804: add x3, sp, #0x6d0 *)
  w 0x913f43e4; (* 0x2808: add x4, sp, #0xfd0 *)
  w 0x97fffc5d; (* 0x280c: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x912683e0; (* 0x2810: add x0, sp, #0x9a0 *)
  w 0xd12c4361; (* 0x2814: sub x1, x27, #0xb10 *)
  w 0xd139c364; (* 0x2818: sub x4, x27, #0xe70 *)
  w 0x97fffa99; (* 0x281c: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913b83e0; (* 0x2820: add x0, sp, #0xee0 *)
  w 0x913903e1; (* 0x2824: add x1, sp, #0xe40 *)
  w 0x911b43e3; (* 0x2828: add x3, sp, #0x6d0 *)
  w 0x9137c3e4; (* 0x282c: add x4, sp, #0xdf0 *)
  w 0x97fffc54; (* 0x2830: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x913a43e0; (* 0x2834: add x0, sp, #0xe90 *)
  w 0x913b83e1; (* 0x2838: add x1, sp, #0xee0 *)
  w 0x913903e4; (* 0x283c: add x4, sp, #0xe40 *)
  w 0xd12e4365; (* 0x2840: sub x5, x27, #0xb90 *)
  w 0x97fffbff; (* 0x2844: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd12e4365; (* 0x2848: sub x5, x27, #0xb90 *)
  w 0x97fffc8d; (* 0x284c: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd139c360; (* 0x2850: sub x0, x27, #0xe70 *)
  w 0x913cc3e1; (* 0x2854: add x1, sp, #0xf30 *)
  w 0x913a43e4; (* 0x2858: add x4, sp, #0xe90 *)
  w 0x97fff939; (* 0x285c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd139c360; (* 0x2860: sub x0, x27, #0xe70 *)
  w 0x913e03e1; (* 0x2864: add x1, sp, #0xf80 *)
  w 0x913b83e4; (* 0x2868: add x4, sp, #0xee0 *)
  w 0x97fff935; (* 0x286c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd12e4360; (* 0x2870: sub x0, x27, #0xb90 *)
  w 0xd12e4361; (* 0x2874: sub x1, x27, #0xb90 *)
  w 0x913cc3e4; (* 0x2878: add x4, sp, #0xf30 *)
  w 0x97fff931; (* 0x287c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0xd13f8360; (* 0x2880: sub x0, x27, #0xfe0 *)
  w 0x913f43e1; (* 0x2884: add x1, sp, #0xfd0 *)
  w 0x913e03e4; (* 0x2888: add x4, sp, #0xf80 *)
  w 0x97fff92d; (* 0x288c: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913b83e9; (* 0x2890: add x9, sp, #0xee0 *)
  w 0xad400520; (* 0x2894: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x2898: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x289c: ldr q4, [x9, #64] *)
  w 0xd1340360; (* 0x28a0: sub x0, x27, #0xd00 *)
  w 0x9137c3e1; (* 0x28a4: add x1, sp, #0xdf0 *)
  w 0x913f43e4; (* 0x28a8: add x4, sp, #0xfd0 *)
  w 0x97fff7d5; (* 0x28ac: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x913e03e0; (* 0x28b0: add x0, sp, #0xf80 *)
  w 0x910b43e1; (* 0x28b4: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x28b8: add x3, sp, #0x750 *)
  w 0xd13f8364; (* 0x28bc: sub x4, x27, #0xfe0 *)
  w 0x97fffc30; (* 0x28c0: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd13f8365; (* 0x28c4: sub x5, x27, #0xfe0 *)
  w 0x97fffc6e; (* 0x28c8: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0x913cc3e9; (* 0x28cc: add x9, sp, #0xf30 *)
  w 0xad400520; (* 0x28d0: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x28d4: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x28d8: ldr q4, [x9, #64] *)
  w 0xd13f8360; (* 0x28dc: sub x0, x27, #0xfe0 *)
  w 0x913903e1; (* 0x28e0: add x1, sp, #0xe40 *)
  w 0x9137c3e4; (* 0x28e4: add x4, sp, #0xdf0 *)
  w 0x97fff7c6; (* 0x28e8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd13f8360; (* 0x28ec: sub x0, x27, #0xfe0 *)
  w 0xd12e4361; (* 0x28f0: sub x1, x27, #0xb90 *)
  w 0x913903e4; (* 0x28f4: add x4, sp, #0xe40 *)
  w 0x97fff912; (* 0x28f8: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913f43e0; (* 0x28fc: add x0, sp, #0xfd0 *)
  w 0x9137c3e1; (* 0x2900: add x1, sp, #0xdf0 *)
  w 0x913b83e4; (* 0x2904: add x4, sp, #0xee0 *)
  w 0xd13f8365; (* 0x2908: sub x5, x27, #0xfe0 *)
  w 0x97fffbcd; (* 0x290c: bl 1840 <Lp521_jscalarmulbase_alt_cb_lin_bf> *)
  w 0xd13f8365; (* 0x2910: sub x5, x27, #0xfe0 *)
  w 0x97fffc5b; (* 0x2914: bl 1a80 <Lp521_jscalarmulbase_alt_cb_lform> *)
  w 0xd13f8360; (* 0x2918: sub x0, x27, #0xfe0 *)
  w 0xd13f8361; (* 0x291c: sub x1, x27, #0xfe0 *)
  w 0xd139c364; (* 0x2920: sub x4, x27, #0xe70 *)
  w 0x97fffa57; (* 0x2924: bl 1280 <Lp521_jscalarmulbase_alt_cb_leaf_mL> *)
  w 0x913903e9; (* 0x2928: add x9, sp, #0xe40 *)
  w 0xad401925; (* 0x292c: ldp q5, q6, [x9] *)
  w 0xad414127; (* 0x2930: ldp q7, q16, [x9, #32] *)
  w 0x3dc01131; (* 0x2934: ldr q17, [x9, #64] *)
  w 0x4f4457f2; (* 0x2938: shl v18.2d, v31.2d, #4 *)
  w 0x4f4457d3; (* 0x293c: shl v19.2d, v30.2d, #4 *)
  w 0x6ee58640; (* 0x2940: sub v0.2d, v18.2d, v5.2d *)
  w 0x6ee68641; (* 0x2944: sub v1.2d, v18.2d, v6.2d *)
  w 0x6ee78642; (* 0x2948: sub v2.2d, v18.2d, v7.2d *)
  w 0x6ef08663; (* 0x294c: sub v3.2d, v19.2d, v16.2d *)
  w 0x6ef18644; (* 0x2950: sub v4.2d, v18.2d, v17.2d *)
  w 0xd139c360; (* 0x2954: sub x0, x27, #0xe70 *)
  w 0x913b83e1; (* 0x2958: add x1, sp, #0xee0 *)
  w 0x912403e4; (* 0x295c: add x4, sp, #0x900 *)
  w 0x97fff7a8; (* 0x2960: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0xd12e4360; (* 0x2964: sub x0, x27, #0xb90 *)
  w 0x913a43e1; (* 0x2968: add x1, sp, #0xe90 *)
  w 0x9137c3e4; (* 0x296c: add x4, sp, #0xdf0 *)
  w 0x97fff8f4; (* 0x2970: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x912403e0; (* 0x2974: add x0, sp, #0x900 *)
  w 0x913903e1; (* 0x2978: add x1, sp, #0xe40 *)
  w 0x911b43e3; (* 0x297c: add x3, sp, #0x6d0 *)
  w 0x913a43e4; (* 0x2980: add x4, sp, #0xe90 *)
  w 0x97fffbff; (* 0x2984: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0xd13f8360; (* 0x2988: sub x0, x27, #0xfe0 *)
  w 0x913a43e1; (* 0x298c: add x1, sp, #0xe90 *)
  w 0x913903e4; (* 0x2990: add x4, sp, #0xe40 *)
  w 0x97fff8eb; (* 0x2994: bl d40 <Lp521_jscalarmulbase_alt_cb_leaf_m0> *)
  w 0x913903e0; (* 0x2998: add x0, sp, #0xe40 *)
  w 0x910b43e1; (* 0x299c: add x1, sp, #0x2d0 *)
  w 0x911d43e3; (* 0x29a0: add x3, sp, #0x750 *)
  w 0x913a43e4; (* 0x29a4: add x4, sp, #0xe90 *)
  w 0x97fffbf6; (* 0x29a8: bl 1980 <Lp521_jscalarmulbase_alt_cb_lin1> *)
  w 0x9137c3e9; (* 0x29ac: add x9, sp, #0xdf0 *)
  w 0xad400520; (* 0x29b0: ldp q0, q1, [x9] *)
  w 0xad410d22; (* 0x29b4: ldp q2, q3, [x9, #32] *)
  w 0x3dc01124; (* 0x29b8: ldr q4, [x9, #64] *)
  w 0x911e43e0; (* 0x29bc: add x0, sp, #0x790 *)
  w 0x911e43e1; (* 0x29c0: add x1, sp, #0x790 *)
  w 0x912543e4; (* 0x29c4: add x4, sp, #0x950 *)
  w 0x97fff78e; (* 0x29c8: bl 800 <Lp521_jscalarmulbase_alt_cb_leaf_m> *)
  w 0x910c83e9; (* 0x29cc: add x9, sp, #0x320 *)
  w 0xf9400120; (* 0x29d0: ldr x0, [x9] *)
  w 0x912403ea; (* 0x29d4: add x10, sp, #0x900 *)
  w 0xad401945; (* 0x29d8: ldp q5, q6, [x10] *)
  w 0xad414147; (* 0x29dc: ldp q7, q16, [x10, #32] *)
  w 0x3dc01151; (* 0x29e0: ldr q17, [x10, #64] *)
  w 0xad001805; (* 0x29e4: stp q5, q6, [x0] *)
  w 0xad014007; (* 0x29e8: stp q7, q16, [x0, #32] *)
  w 0x3d801011; (* 0x29ec: str q17, [x0, #64] *)
  w 0x912543ea; (* 0x29f0: add x10, sp, #0x950 *)
  w 0xad401945; (* 0x29f4: ldp q5, q6, [x10] *)
  w 0xad414147; (* 0x29f8: ldp q7, q16, [x10, #32] *)
  w 0x3dc01151; (* 0x29fc: ldr q17, [x10, #64] *)
  w 0xad029805; (* 0x2a00: stp q5, q6, [x0, #80] *)
  w 0xad03c007; (* 0x2a04: stp q7, q16, [x0, #112] *)
  w 0x3d802411; (* 0x2a08: str q17, [x0, #144] *)
  w 0x913a43ea; (* 0x2a0c: add x10, sp, #0xe90 *)
  w 0xad401945; (* 0x2a10: ldp q5, q6, [x10] *)
  w 0xad414147; (* 0x2a14: ldp q7, q16, [x10, #32] *)
  w 0x3dc01151; (* 0x2a18: ldr q17, [x10, #64] *)
  w 0xad051805; (* 0x2a1c: stp q5, q6, [x0, #160] *)
  w 0xad064007; (* 0x2a20: stp q7, q16, [x0, #192] *)
  w 0x3d803811; (* 0x2a24: str q17, [x0, #224] *)
  w 0x910003bf; (* 0x2a28: mov sp, x29 *)
  w 0x6d493fee; (* 0x2a2c: ldp d14, d15, [sp, #144] *)
  w 0x6d4837ec; (* 0x2a30: ldp d12, d13, [sp, #128] *)
  w 0x6d472fea; (* 0x2a34: ldp d10, d11, [sp, #112] *)
  w 0x6d4627e8; (* 0x2a38: ldp d8, d9, [sp, #96] *)
  w 0xa9457bfd; (* 0x2a3c: ldp x29, x30, [sp, #80] *)
  w 0xa94473fb; (* 0x2a40: ldp x27, x28, [sp, #64] *)
  w 0xa9436bf9; (* 0x2a44: ldp x25, x26, [sp, #48] *)
  w 0xa94263f7; (* 0x2a48: ldp x23, x24, [sp, #32] *)
  w 0xa9415bf5; (* 0x2a4c: ldp x21, x22, [sp, #16] *)
  w 0xa8ca53f3; (* 0x2a50: ldp x19, x20, [sp], #160 *)
  w 0xd65f03c0; (* 0x2a54: ret *)
  w 0xd503201f; (* 0x2a58: nop *)
  w 0xd503201f; (* 0x2a5c: nop *)
  w 0xd503201f; (* 0x2a60: nop *)
  w 0xd503201f; (* 0x2a64: nop *)
  w 0xd503201f; (* 0x2a68: nop *)
  w 0xd503201f; (* 0x2a6c: nop *)
  w 0xd503201f; (* 0x2a70: nop *)
  w 0xd503201f; (* 0x2a74: nop *)
  w 0xd503201f; (* 0x2a78: nop *)
  w 0xd503201f; (* 0x2a7c: nop *)
  w 0x6dbc27e8; (* 0x2a80: stp d8, d9, [sp, #-64]! *)
  w 0x6d012fea; (* 0x2a84: stp d10, d11, [sp, #16] *)
  w 0x6d0237ec; (* 0x2a88: stp d12, d13, [sp, #32] *)
  w 0x6d033fee; (* 0x2a8c: stp d14, d15, [sp, #48] *)
  w 0xaa0003e6; (* 0x2a90: mov x6, x0 *)
  w 0xaa0103e7; (* 0x2a94: mov x7, x1 *)
  w 0xd2800065; (* 0x2a98: mov x5, #0x3 // #3 *)
  w 0xd503201f; (* 0x2a9c: nop *)
  w 0xd503201f; (* 0x2aa0: nop *)
  w 0xd503201f; (* 0x2aa4: nop *)
  w 0xd503201f; (* 0x2aa8: nop *)
  w 0xd503201f; (* 0x2aac: nop *)
  w 0xd503201f; (* 0x2ab0: nop *)
  w 0xd503201f; (* 0x2ab4: nop *)
  w 0xd503201f; (* 0x2ab8: nop *)
  w 0xd503201f; (* 0x2abc: nop *)
  w 0x3dc000e8; (* 0x2ac0: ldr q8, [x7] *)
  w 0x3dc010e5; (* 0x2ac4: ldr q5, [x7, #64] *)
  w 0x4f01e404; (* 0x2ac8: movi v4.16b, #0x20 *)
  w 0x6e248509; (* 0x2acc: sub v9.16b, v8.16b, v4.16b *)
  w 0x6e24852a; (* 0x2ad0: sub v10.16b, v9.16b, v4.16b *)
  w 0x6e24854b; (* 0x2ad4: sub v11.16b, v10.16b, v4.16b *)
  w 0x4f07e706; (* 0x2ad8: movi v6.16b, #0xf8 *)
  w 0x4f00e7e7; (* 0x2adc: movi v7.16b, #0x1f *)
  w 0x4e251cc6; (* 0x2ae0: and v6.16b, v6.16b, v5.16b *)
  w 0x4e251ce7; (* 0x2ae4: and v7.16b, v7.16b, v5.16b *)
  w 0xaa0603e3; (* 0x2ae8: mov x3, x6 *)
  w 0xd2800084; (* 0x2aec: mov x4, #0x4 // #4 *)
  w 0xd503201f; (* 0x2af0: nop *)
  w 0xd503201f; (* 0x2af4: nop *)
  w 0xd503201f; (* 0x2af8: nop *)
  w 0xd503201f; (* 0x2afc: nop *)
  w 0xad400440; (* 0x2b00: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x2b04: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x2b08: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x2b0c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x2b10: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x2b14: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x2b18: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x2b1c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x2b20: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x2b24: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x2b28: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x2b2c: ldp q0, q1, [x2, #128] *)
  w 0x4e082011; (* 0x2b30: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x2b34: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x2b38: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x2b3c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad460440; (* 0x2b40: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x2b44: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x2b48: orr v17.16b, v17.16b, v4.16b *)
  w 0xad470c42; (* 0x2b4c: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x2b50: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x2b54: orr v17.16b, v17.16b, v4.16b *)
  w 0xad480440; (* 0x2b58: ldp q0, q1, [x2, #256] *)
  w 0x4e082012; (* 0x2b5c: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x2b60: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x2b64: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x2b68: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4a0440; (* 0x2b6c: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x2b70: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x2b74: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4b0c42; (* 0x2b78: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x2b7c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x2b80: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4c0440; (* 0x2b84: ldp q0, q1, [x2, #384] *)
  w 0x4e082013; (* 0x2b88: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x2b8c: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x2b90: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x2b94: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4e0440; (* 0x2b98: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x2b9c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x2ba0: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4f0c42; (* 0x2ba4: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x2ba8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x2bac: orr v19.16b, v19.16b, v4.16b *)
  w 0xad500440; (* 0x2bb0: ldp q0, q1, [x2, #512] *)
  w 0x4e082014; (* 0x2bb4: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x2bb8: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x2bbc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x2bc0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad520440; (* 0x2bc4: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x2bc8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x2bcc: orr v20.16b, v20.16b, v4.16b *)
  w 0xad530c42; (* 0x2bd0: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x2bd4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x2bd8: orr v20.16b, v20.16b, v4.16b *)
  w 0xad540440; (* 0x2bdc: ldp q0, q1, [x2, #640] *)
  w 0x4e082015; (* 0x2be0: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x2be4: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x2be8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x2bec: orr v21.16b, v21.16b, v4.16b *)
  w 0xad560440; (* 0x2bf0: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x2bf4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x2bf8: orr v21.16b, v21.16b, v4.16b *)
  w 0xad570c42; (* 0x2bfc: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x2c00: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x2c04: orr v21.16b, v21.16b, v4.16b *)
  w 0xad580440; (* 0x2c08: ldp q0, q1, [x2, #768] *)
  w 0x4e082016; (* 0x2c0c: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x2c10: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x2c14: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x2c18: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5a0440; (* 0x2c1c: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x2c20: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x2c24: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5b0c42; (* 0x2c28: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x2c2c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x2c30: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5c0440; (* 0x2c34: ldp q0, q1, [x2, #896] *)
  w 0x4e082017; (* 0x2c38: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x2c3c: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x2c40: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x2c44: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x2c48: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x2c4c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x2c50: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x2c54: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x2c58: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x2c5c: orr v23.16b, v23.16b, v4.16b *)
  w 0x91100042; (* 0x2c60: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x2c64: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x2c68: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x2c6c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x2c70: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x2c74: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x2c78: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x2c7c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x2c80: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x2c84: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x2c88: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x2c8c: orr v24.16b, v24.16b, v4.16b *)
  w 0xad440440; (* 0x2c90: ldp q0, q1, [x2, #128] *)
  w 0x4e082019; (* 0x2c94: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x2c98: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x2c9c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x2ca0: orr v25.16b, v25.16b, v4.16b *)
  w 0xad460440; (* 0x2ca4: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x2ca8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x2cac: orr v25.16b, v25.16b, v4.16b *)
  w 0xad470c42; (* 0x2cb0: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x2cb4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x2cb8: orr v25.16b, v25.16b, v4.16b *)
  w 0xad480440; (* 0x2cbc: ldp q0, q1, [x2, #256] *)
  w 0x4e08201a; (* 0x2cc0: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x2cc4: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x2cc8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x2ccc: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4a0440; (* 0x2cd0: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x2cd4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x2cd8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4b0c42; (* 0x2cdc: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x2ce0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x2ce4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4c0440; (* 0x2ce8: ldp q0, q1, [x2, #384] *)
  w 0x4e08201b; (* 0x2cec: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x2cf0: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x2cf4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x2cf8: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4e0440; (* 0x2cfc: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x2d00: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x2d04: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4f0c42; (* 0x2d08: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x2d0c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x2d10: orr v27.16b, v27.16b, v4.16b *)
  w 0xad500440; (* 0x2d14: ldp q0, q1, [x2, #512] *)
  w 0x4e08201c; (* 0x2d18: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x2d1c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x2d20: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x2d24: orr v28.16b, v28.16b, v4.16b *)
  w 0xad520440; (* 0x2d28: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x2d2c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x2d30: orr v28.16b, v28.16b, v4.16b *)
  w 0xad530c42; (* 0x2d34: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x2d38: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x2d3c: orr v28.16b, v28.16b, v4.16b *)
  w 0xad540440; (* 0x2d40: ldp q0, q1, [x2, #640] *)
  w 0x4e08201d; (* 0x2d44: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x2d48: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x2d4c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x2d50: orr v29.16b, v29.16b, v4.16b *)
  w 0xad560440; (* 0x2d54: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x2d58: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x2d5c: orr v29.16b, v29.16b, v4.16b *)
  w 0xad570c42; (* 0x2d60: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x2d64: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x2d68: orr v29.16b, v29.16b, v4.16b *)
  w 0xad580440; (* 0x2d6c: ldp q0, q1, [x2, #768] *)
  w 0x4e08201e; (* 0x2d70: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x2d74: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x2d78: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x2d7c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5a0440; (* 0x2d80: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x2d84: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x2d88: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5b0c42; (* 0x2d8c: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x2d90: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x2d94: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5c0440; (* 0x2d98: ldp q0, q1, [x2, #896] *)
  w 0x4e08201f; (* 0x2d9c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x2da0: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x2da4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x2da8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x2dac: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x2db0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x2db4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x2db8: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x2dbc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x2dc0: orr v31.16b, v31.16b, v4.16b *)
  w 0x91100042; (* 0x2dc4: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x2dc8: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x2dcc: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x2dd0: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x2dd4: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x2dd8: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x2ddc: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x2de0: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x2de4: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x2de8: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x2dec: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x2df0: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x2df4: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x2df8: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x2dfc: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x2e00: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x2e04: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x2e08: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x2e0c: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x2e10: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x2e14: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x2e18: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x2e1c: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x2e20: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x2e24: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x2e28: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x2e2c: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x2e30: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x2e34: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x2e38: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x2e3c: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x2e40: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x2e44: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x2e48: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x2e4c: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x2e50: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x2e54: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x2e58: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x2e5c: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x2e60: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x2e64: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x2e68: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x2e6c: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x2e70: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x2e74: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x2e78: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x2e7c: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x2e80: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x2e84: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x2e88: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x2e8c: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x2e90: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x2e94: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x2e98: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x2e9c: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x2ea0: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x2ea4: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x2ea8: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x2eac: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x2eb0: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x2eb4: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x2eb8: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x2ebc: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x2ec0: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x2ec4: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x2ec8: str q27, [x3] *)
  w 0x3d80a07e; (* 0x2ecc: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x2ed0: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x2ed4: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x2ed8: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x2edc: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x2ee0: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x2ee4: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x2ee8: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x2eec: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x2ef0: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x2ef4: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x2ef8: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x2efc: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x2f00: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x2f04: str q31, [x3, #9600] *)
  w 0x91004063; (* 0x2f08: add x3, x3, #0x10 *)
  w 0xf1000484; (* 0x2f0c: subs x4, x4, #0x1 *)
  w 0x54ffdf81; (* 0x2f10: b.ne 2b00 <Lp521_jscalarmulbase_alt_cb_c4l_a_x> // b.any *)
  w 0xad400440; (* 0x2f14: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x2f18: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x2f1c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x2f20: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x2f24: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x2f28: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x2f2c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x2f30: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x2f34: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x2f38: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x2f3c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x2f40: ldp q0, q1, [x2, #128] *)
  w 0x4e082011; (* 0x2f44: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x2f48: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x2f4c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x2f50: orr v17.16b, v17.16b, v4.16b *)
  w 0xad460440; (* 0x2f54: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x2f58: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x2f5c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad470c42; (* 0x2f60: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x2f64: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x2f68: orr v17.16b, v17.16b, v4.16b *)
  w 0xad480440; (* 0x2f6c: ldp q0, q1, [x2, #256] *)
  w 0x4e082012; (* 0x2f70: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x2f74: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x2f78: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x2f7c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4a0440; (* 0x2f80: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x2f84: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x2f88: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4b0c42; (* 0x2f8c: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x2f90: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x2f94: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4c0440; (* 0x2f98: ldp q0, q1, [x2, #384] *)
  w 0x4e082013; (* 0x2f9c: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x2fa0: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x2fa4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x2fa8: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4e0440; (* 0x2fac: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x2fb0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x2fb4: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4f0c42; (* 0x2fb8: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x2fbc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x2fc0: orr v19.16b, v19.16b, v4.16b *)
  w 0xad500440; (* 0x2fc4: ldp q0, q1, [x2, #512] *)
  w 0x4e082014; (* 0x2fc8: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x2fcc: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x2fd0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x2fd4: orr v20.16b, v20.16b, v4.16b *)
  w 0xad520440; (* 0x2fd8: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x2fdc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x2fe0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad530c42; (* 0x2fe4: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x2fe8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x2fec: orr v20.16b, v20.16b, v4.16b *)
  w 0xad540440; (* 0x2ff0: ldp q0, q1, [x2, #640] *)
  w 0x4e082015; (* 0x2ff4: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x2ff8: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x2ffc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x3000: orr v21.16b, v21.16b, v4.16b *)
  w 0xad560440; (* 0x3004: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x3008: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x300c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad570c42; (* 0x3010: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x3014: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x3018: orr v21.16b, v21.16b, v4.16b *)
  w 0xad580440; (* 0x301c: ldp q0, q1, [x2, #768] *)
  w 0x4e082016; (* 0x3020: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x3024: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x3028: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x302c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5a0440; (* 0x3030: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x3034: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x3038: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5b0c42; (* 0x303c: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3040: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x3044: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5c0440; (* 0x3048: ldp q0, q1, [x2, #896] *)
  w 0x4e082017; (* 0x304c: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x3050: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x3054: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x3058: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x305c: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x3060: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x3064: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x3068: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x306c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x3070: orr v23.16b, v23.16b, v4.16b *)
  w 0x91100042; (* 0x3074: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x3078: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x307c: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x3080: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3084: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x3088: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x308c: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x3090: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x3094: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x3098: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x309c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x30a0: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x30a4: eor v24.16b, v24.16b, v6.16b *)
  w 0xad440440; (* 0x30a8: ldp q0, q1, [x2, #128] *)
  w 0x4e082019; (* 0x30ac: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x30b0: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x30b4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x30b8: orr v25.16b, v25.16b, v4.16b *)
  w 0xad460440; (* 0x30bc: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x30c0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x30c4: orr v25.16b, v25.16b, v4.16b *)
  w 0xad470c42; (* 0x30c8: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x30cc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x30d0: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x30d4: eor v25.16b, v25.16b, v5.16b *)
  w 0xad480440; (* 0x30d8: ldp q0, q1, [x2, #256] *)
  w 0x4e08201a; (* 0x30dc: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x30e0: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x30e4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x30e8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4a0440; (* 0x30ec: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x30f0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x30f4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4b0c42; (* 0x30f8: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x30fc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x3100: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x3104: eor v26.16b, v26.16b, v5.16b *)
  w 0xad4c0440; (* 0x3108: ldp q0, q1, [x2, #384] *)
  w 0x4e08201b; (* 0x310c: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x3110: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x3114: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x3118: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4e0440; (* 0x311c: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x3120: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x3124: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3128: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x312c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x3130: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x3134: eor v27.16b, v27.16b, v5.16b *)
  w 0xad500440; (* 0x3138: ldp q0, q1, [x2, #512] *)
  w 0x4e08201c; (* 0x313c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x3140: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3144: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x3148: orr v28.16b, v28.16b, v4.16b *)
  w 0xad520440; (* 0x314c: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x3150: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x3154: orr v28.16b, v28.16b, v4.16b *)
  w 0xad530c42; (* 0x3158: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x315c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x3160: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x3164: eor v28.16b, v28.16b, v5.16b *)
  w 0xad540440; (* 0x3168: ldp q0, q1, [x2, #640] *)
  w 0x4e08201d; (* 0x316c: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x3170: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x3174: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x3178: orr v29.16b, v29.16b, v4.16b *)
  w 0xad560440; (* 0x317c: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x3180: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x3184: orr v29.16b, v29.16b, v4.16b *)
  w 0xad570c42; (* 0x3188: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x318c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x3190: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x3194: eor v29.16b, v29.16b, v5.16b *)
  w 0xad580440; (* 0x3198: ldp q0, q1, [x2, #768] *)
  w 0x4e08201e; (* 0x319c: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x31a0: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x31a4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x31a8: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5a0440; (* 0x31ac: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x31b0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x31b4: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5b0c42; (* 0x31b8: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x31bc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x31c0: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x31c4: eor v30.16b, v30.16b, v5.16b *)
  w 0xad5c0440; (* 0x31c8: ldp q0, q1, [x2, #896] *)
  w 0x4e08201f; (* 0x31cc: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x31d0: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x31d4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x31d8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x31dc: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x31e0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x31e4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x31e8: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x31ec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x31f0: orr v31.16b, v31.16b, v4.16b *)
  w 0x6e271fff; (* 0x31f4: eor v31.16b, v31.16b, v7.16b *)
  w 0x91100042; (* 0x31f8: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x31fc: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x3200: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x3204: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x3208: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x320c: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x3210: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x3214: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x3218: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x321c: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x3220: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x3224: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x3228: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x322c: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x3230: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x3234: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x3238: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x323c: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x3240: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x3244: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x3248: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x324c: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x3250: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x3254: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x3258: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x325c: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x3260: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x3264: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x3268: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x326c: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x3270: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x3274: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x3278: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x327c: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x3280: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x3284: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x3288: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x328c: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x3290: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x3294: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x3298: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x329c: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x32a0: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x32a4: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x32a8: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x32ac: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x32b0: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x32b4: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x32b8: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x32bc: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x32c0: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x32c4: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x32c8: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x32cc: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x32d0: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x32d4: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x32d8: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x32dc: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x32e0: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x32e4: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x32e8: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x32ec: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x32f0: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x32f4: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x32f8: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d8010db; (* 0x32fc: str q27, [x6, #64] *)
  w 0x5e180777; (* 0x3300: mov d23, v27.d[1] *)
  w 0xfd0048d7; (* 0x3304: str d23, [x6, #144] *)
  w 0x3d80b0de; (* 0x3308: str q30, [x6, #704] *)
  w 0x5e1807d7; (* 0x330c: mov d23, v30.d[1] *)
  w 0xfd0188d7; (* 0x3310: str d23, [x6, #784] *)
  w 0x3d8150dd; (* 0x3314: str q29, [x6, #1344] *)
  w 0x5e1807b7; (* 0x3318: mov d23, v29.d[1] *)
  w 0xfd02c8d7; (* 0x331c: str d23, [x6, #1424] *)
  w 0x3d81f0d6; (* 0x3320: str q22, [x6, #1984] *)
  w 0x5e1806d7; (* 0x3324: mov d23, v22.d[1] *)
  w 0xfd0408d7; (* 0x3328: str d23, [x6, #2064] *)
  w 0x3d8290c4; (* 0x332c: str q4, [x6, #2624] *)
  w 0x5e180497; (* 0x3330: mov d23, v4.d[1] *)
  w 0xfd0548d7; (* 0x3334: str d23, [x6, #2704] *)
  w 0x3d8330d0; (* 0x3338: str q16, [x6, #3264] *)
  w 0x5e180617; (* 0x333c: mov d23, v16.d[1] *)
  w 0xfd0688d7; (* 0x3340: str d23, [x6, #3344] *)
  w 0x3d83d0d2; (* 0x3344: str q18, [x6, #3904] *)
  w 0x5e180657; (* 0x3348: mov d23, v18.d[1] *)
  w 0xfd07c8d7; (* 0x334c: str d23, [x6, #3984] *)
  w 0x3d8470dc; (* 0x3350: str q28, [x6, #4544] *)
  w 0x5e180797; (* 0x3354: mov d23, v28.d[1] *)
  w 0xfd0908d7; (* 0x3358: str d23, [x6, #4624] *)
  w 0x3d8510d4; (* 0x335c: str q20, [x6, #5184] *)
  w 0x5e180697; (* 0x3360: mov d23, v20.d[1] *)
  w 0xfd0a48d7; (* 0x3364: str d23, [x6, #5264] *)
  w 0x3d85b0da; (* 0x3368: str q26, [x6, #5824] *)
  w 0x5e180757; (* 0x336c: mov d23, v26.d[1] *)
  w 0xfd0b88d7; (* 0x3370: str d23, [x6, #5904] *)
  w 0x3d8650d8; (* 0x3374: str q24, [x6, #6464] *)
  w 0x5e180717; (* 0x3378: mov d23, v24.d[1] *)
  w 0xfd0cc8d7; (* 0x337c: str d23, [x6, #6544] *)
  w 0x3d86f0d9; (* 0x3380: str q25, [x6, #7104] *)
  w 0x5e180737; (* 0x3384: mov d23, v25.d[1] *)
  w 0xfd0e08d7; (* 0x3388: str d23, [x6, #7184] *)
  w 0x3d8790d1; (* 0x338c: str q17, [x6, #7744] *)
  w 0x5e180637; (* 0x3390: mov d23, v17.d[1] *)
  w 0xfd0f48d7; (* 0x3394: str d23, [x6, #7824] *)
  w 0x3d8830d3; (* 0x3398: str q19, [x6, #8384] *)
  w 0x5e180677; (* 0x339c: mov d23, v19.d[1] *)
  w 0xfd1088d7; (* 0x33a0: str d23, [x6, #8464] *)
  w 0x3d88d0d5; (* 0x33a4: str q21, [x6, #9024] *)
  w 0x5e1806b7; (* 0x33a8: mov d23, v21.d[1] *)
  w 0xfd11c8d7; (* 0x33ac: str d23, [x6, #9104] *)
  w 0x3d8970df; (* 0x33b0: str q31, [x6, #9664] *)
  w 0x5e1807f7; (* 0x33b4: mov d23, v31.d[1] *)
  w 0xfd1308d7; (* 0x33b8: str d23, [x6, #9744] *)
  w 0x910140c3; (* 0x33bc: add x3, x6, #0x50 *)
  w 0xd2800064; (* 0x33c0: mov x4, #0x3 // #3 *)
  w 0xd503201f; (* 0x33c4: nop *)
  w 0xd503201f; (* 0x33c8: nop *)
  w 0xd503201f; (* 0x33cc: nop *)
  w 0xd503201f; (* 0x33d0: nop *)
  w 0xd503201f; (* 0x33d4: nop *)
  w 0xd503201f; (* 0x33d8: nop *)
  w 0xd503201f; (* 0x33dc: nop *)
  w 0xd503201f; (* 0x33e0: nop *)
  w 0xd503201f; (* 0x33e4: nop *)
  w 0xd503201f; (* 0x33e8: nop *)
  w 0xd503201f; (* 0x33ec: nop *)
  w 0xd503201f; (* 0x33f0: nop *)
  w 0xd503201f; (* 0x33f4: nop *)
  w 0xd503201f; (* 0x33f8: nop *)
  w 0xd503201f; (* 0x33fc: nop *)
  w 0xad400440; (* 0x3400: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x3404: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x3408: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x340c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x3410: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x3414: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x3418: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x341c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x3420: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x3424: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x3428: orr v16.16b, v16.16b, v4.16b *)
  w 0x6e261e10; (* 0x342c: eor v16.16b, v16.16b, v6.16b *)
  w 0xad440440; (* 0x3430: ldp q0, q1, [x2, #128] *)
  w 0x4e082011; (* 0x3434: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x3438: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x343c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x3440: orr v17.16b, v17.16b, v4.16b *)
  w 0xad460440; (* 0x3444: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x3448: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x344c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad470c42; (* 0x3450: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x3454: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x3458: orr v17.16b, v17.16b, v4.16b *)
  w 0x6e251e31; (* 0x345c: eor v17.16b, v17.16b, v5.16b *)
  w 0xad480440; (* 0x3460: ldp q0, q1, [x2, #256] *)
  w 0x4e082012; (* 0x3464: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x3468: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x346c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x3470: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4a0440; (* 0x3474: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x3478: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x347c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4b0c42; (* 0x3480: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x3484: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x3488: orr v18.16b, v18.16b, v4.16b *)
  w 0x6e251e52; (* 0x348c: eor v18.16b, v18.16b, v5.16b *)
  w 0xad4c0440; (* 0x3490: ldp q0, q1, [x2, #384] *)
  w 0x4e082013; (* 0x3494: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x3498: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x349c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x34a0: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4e0440; (* 0x34a4: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x34a8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x34ac: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4f0c42; (* 0x34b0: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x34b4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x34b8: orr v19.16b, v19.16b, v4.16b *)
  w 0x6e251e73; (* 0x34bc: eor v19.16b, v19.16b, v5.16b *)
  w 0xad500440; (* 0x34c0: ldp q0, q1, [x2, #512] *)
  w 0x4e082014; (* 0x34c4: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x34c8: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x34cc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x34d0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad520440; (* 0x34d4: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x34d8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x34dc: orr v20.16b, v20.16b, v4.16b *)
  w 0xad530c42; (* 0x34e0: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x34e4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x34e8: orr v20.16b, v20.16b, v4.16b *)
  w 0x6e251e94; (* 0x34ec: eor v20.16b, v20.16b, v5.16b *)
  w 0xad540440; (* 0x34f0: ldp q0, q1, [x2, #640] *)
  w 0x4e082015; (* 0x34f4: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x34f8: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x34fc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x3500: orr v21.16b, v21.16b, v4.16b *)
  w 0xad560440; (* 0x3504: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x3508: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x350c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad570c42; (* 0x3510: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x3514: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x3518: orr v21.16b, v21.16b, v4.16b *)
  w 0x6e251eb5; (* 0x351c: eor v21.16b, v21.16b, v5.16b *)
  w 0xad580440; (* 0x3520: ldp q0, q1, [x2, #768] *)
  w 0x4e082016; (* 0x3524: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x3528: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x352c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x3530: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5a0440; (* 0x3534: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x3538: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x353c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5b0c42; (* 0x3540: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3544: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x3548: orr v22.16b, v22.16b, v4.16b *)
  w 0x6e251ed6; (* 0x354c: eor v22.16b, v22.16b, v5.16b *)
  w 0xad5c0440; (* 0x3550: ldp q0, q1, [x2, #896] *)
  w 0x4e082017; (* 0x3554: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x3558: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x355c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x3560: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x3564: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x3568: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x356c: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x3570: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x3574: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x3578: orr v23.16b, v23.16b, v4.16b *)
  w 0x6e271ef7; (* 0x357c: eor v23.16b, v23.16b, v7.16b *)
  w 0x91100042; (* 0x3580: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x3584: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x3588: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x358c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3590: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x3594: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x3598: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x359c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x35a0: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x35a4: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x35a8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x35ac: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x35b0: eor v24.16b, v24.16b, v6.16b *)
  w 0xad440440; (* 0x35b4: ldp q0, q1, [x2, #128] *)
  w 0x4e082019; (* 0x35b8: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x35bc: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x35c0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x35c4: orr v25.16b, v25.16b, v4.16b *)
  w 0xad460440; (* 0x35c8: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x35cc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x35d0: orr v25.16b, v25.16b, v4.16b *)
  w 0xad470c42; (* 0x35d4: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x35d8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x35dc: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x35e0: eor v25.16b, v25.16b, v5.16b *)
  w 0xad480440; (* 0x35e4: ldp q0, q1, [x2, #256] *)
  w 0x4e08201a; (* 0x35e8: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x35ec: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x35f0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x35f4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4a0440; (* 0x35f8: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x35fc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x3600: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4b0c42; (* 0x3604: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x3608: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x360c: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x3610: eor v26.16b, v26.16b, v5.16b *)
  w 0xad4c0440; (* 0x3614: ldp q0, q1, [x2, #384] *)
  w 0x4e08201b; (* 0x3618: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x361c: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x3620: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x3624: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4e0440; (* 0x3628: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x362c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x3630: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3634: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x3638: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x363c: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x3640: eor v27.16b, v27.16b, v5.16b *)
  w 0xad500440; (* 0x3644: ldp q0, q1, [x2, #512] *)
  w 0x4e08201c; (* 0x3648: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x364c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3650: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x3654: orr v28.16b, v28.16b, v4.16b *)
  w 0xad520440; (* 0x3658: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x365c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x3660: orr v28.16b, v28.16b, v4.16b *)
  w 0xad530c42; (* 0x3664: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x3668: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x366c: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x3670: eor v28.16b, v28.16b, v5.16b *)
  w 0xad540440; (* 0x3674: ldp q0, q1, [x2, #640] *)
  w 0x4e08201d; (* 0x3678: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x367c: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x3680: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x3684: orr v29.16b, v29.16b, v4.16b *)
  w 0xad560440; (* 0x3688: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x368c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x3690: orr v29.16b, v29.16b, v4.16b *)
  w 0xad570c42; (* 0x3694: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x3698: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x369c: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x36a0: eor v29.16b, v29.16b, v5.16b *)
  w 0xad580440; (* 0x36a4: ldp q0, q1, [x2, #768] *)
  w 0x4e08201e; (* 0x36a8: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x36ac: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x36b0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x36b4: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5a0440; (* 0x36b8: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x36bc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x36c0: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5b0c42; (* 0x36c4: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x36c8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x36cc: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x36d0: eor v30.16b, v30.16b, v5.16b *)
  w 0xad5c0440; (* 0x36d4: ldp q0, q1, [x2, #896] *)
  w 0x4e08201f; (* 0x36d8: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x36dc: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x36e0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x36e4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x36e8: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x36ec: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x36f0: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x36f4: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x36f8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x36fc: orr v31.16b, v31.16b, v4.16b *)
  w 0x6e271fff; (* 0x3700: eor v31.16b, v31.16b, v7.16b *)
  w 0x91100042; (* 0x3704: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x3708: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x370c: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x3710: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x3714: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x3718: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x371c: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x3720: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x3724: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x3728: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x372c: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x3730: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x3734: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x3738: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x373c: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x3740: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x3744: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x3748: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x374c: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x3750: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x3754: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x3758: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x375c: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x3760: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x3764: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x3768: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x376c: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x3770: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x3774: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x3778: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x377c: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x3780: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x3784: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x3788: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x378c: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x3790: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x3794: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x3798: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x379c: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x37a0: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x37a4: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x37a8: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x37ac: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x37b0: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x37b4: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x37b8: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x37bc: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x37c0: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x37c4: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x37c8: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x37cc: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x37d0: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x37d4: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x37d8: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x37dc: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x37e0: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x37e4: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x37e8: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x37ec: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x37f0: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x37f4: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x37f8: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x37fc: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x3800: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x3804: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x3808: str q27, [x3] *)
  w 0x3d80a07e; (* 0x380c: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x3810: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x3814: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x3818: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x381c: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x3820: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x3824: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x3828: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x382c: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x3830: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x3834: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x3838: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x383c: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x3840: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x3844: str q31, [x3, #9600] *)
  w 0x91004063; (* 0x3848: add x3, x3, #0x10 *)
  w 0xf1000484; (* 0x384c: subs x4, x4, #0x1 *)
  w 0x54ffdd81; (* 0x3850: b.ne 3400 <Lp521_jscalarmulbase_alt_cb_c4l_a_y> // b.any *)
  w 0xad400440; (* 0x3854: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x3858: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x385c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3860: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x3864: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x3868: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x386c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x3870: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x3874: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x3878: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x387c: orr v16.16b, v16.16b, v4.16b *)
  w 0x6e261e10; (* 0x3880: eor v16.16b, v16.16b, v6.16b *)
  w 0xad440440; (* 0x3884: ldp q0, q1, [x2, #128] *)
  w 0x4e082011; (* 0x3888: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x388c: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x3890: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x3894: orr v17.16b, v17.16b, v4.16b *)
  w 0xad460440; (* 0x3898: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x389c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x38a0: orr v17.16b, v17.16b, v4.16b *)
  w 0xad470c42; (* 0x38a4: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x38a8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x38ac: orr v17.16b, v17.16b, v4.16b *)
  w 0x6e251e31; (* 0x38b0: eor v17.16b, v17.16b, v5.16b *)
  w 0xad480440; (* 0x38b4: ldp q0, q1, [x2, #256] *)
  w 0x4e082012; (* 0x38b8: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x38bc: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x38c0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x38c4: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4a0440; (* 0x38c8: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x38cc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x38d0: orr v18.16b, v18.16b, v4.16b *)
  w 0xad4b0c42; (* 0x38d4: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x38d8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x38dc: orr v18.16b, v18.16b, v4.16b *)
  w 0x6e251e52; (* 0x38e0: eor v18.16b, v18.16b, v5.16b *)
  w 0xad4c0440; (* 0x38e4: ldp q0, q1, [x2, #384] *)
  w 0x4e082013; (* 0x38e8: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x38ec: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x38f0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x38f4: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4e0440; (* 0x38f8: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x38fc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x3900: orr v19.16b, v19.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3904: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x3908: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x390c: orr v19.16b, v19.16b, v4.16b *)
  w 0x6e251e73; (* 0x3910: eor v19.16b, v19.16b, v5.16b *)
  w 0xad500440; (* 0x3914: ldp q0, q1, [x2, #512] *)
  w 0x4e082014; (* 0x3918: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x391c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3920: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x3924: orr v20.16b, v20.16b, v4.16b *)
  w 0xad520440; (* 0x3928: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x392c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x3930: orr v20.16b, v20.16b, v4.16b *)
  w 0xad530c42; (* 0x3934: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x3938: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x393c: orr v20.16b, v20.16b, v4.16b *)
  w 0x6e251e94; (* 0x3940: eor v20.16b, v20.16b, v5.16b *)
  w 0xad540440; (* 0x3944: ldp q0, q1, [x2, #640] *)
  w 0x4e082015; (* 0x3948: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x394c: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x3950: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x3954: orr v21.16b, v21.16b, v4.16b *)
  w 0xad560440; (* 0x3958: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x395c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x3960: orr v21.16b, v21.16b, v4.16b *)
  w 0xad570c42; (* 0x3964: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x3968: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x396c: orr v21.16b, v21.16b, v4.16b *)
  w 0x6e251eb5; (* 0x3970: eor v21.16b, v21.16b, v5.16b *)
  w 0xad580440; (* 0x3974: ldp q0, q1, [x2, #768] *)
  w 0x4e082016; (* 0x3978: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x397c: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x3980: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x3984: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5a0440; (* 0x3988: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x398c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x3990: orr v22.16b, v22.16b, v4.16b *)
  w 0xad5b0c42; (* 0x3994: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3998: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x399c: orr v22.16b, v22.16b, v4.16b *)
  w 0x6e251ed6; (* 0x39a0: eor v22.16b, v22.16b, v5.16b *)
  w 0xad5c0440; (* 0x39a4: ldp q0, q1, [x2, #896] *)
  w 0x4e082017; (* 0x39a8: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x39ac: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x39b0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x39b4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x39b8: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x39bc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x39c0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x39c4: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x39c8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x39cc: orr v23.16b, v23.16b, v4.16b *)
  w 0x6e271ef7; (* 0x39d0: eor v23.16b, v23.16b, v7.16b *)
  w 0x91100042; (* 0x39d4: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x39d8: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x39dc: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x39e0: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x39e4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x39e8: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x39ec: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x39f0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x39f4: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x39f8: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x39fc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x3a00: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x3a04: eor v24.16b, v24.16b, v6.16b *)
  w 0xad440440; (* 0x3a08: ldp q0, q1, [x2, #128] *)
  w 0x4e082019; (* 0x3a0c: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad450c42; (* 0x3a10: ldp q2, q3, [x2, #160] *)
  w 0x4e092044; (* 0x3a14: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x3a18: orr v25.16b, v25.16b, v4.16b *)
  w 0xad460440; (* 0x3a1c: ldp q0, q1, [x2, #192] *)
  w 0x4e0a2004; (* 0x3a20: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x3a24: orr v25.16b, v25.16b, v4.16b *)
  w 0xad470c42; (* 0x3a28: ldp q2, q3, [x2, #224] *)
  w 0x4e0b2044; (* 0x3a2c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x3a30: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x3a34: eor v25.16b, v25.16b, v5.16b *)
  w 0xad480440; (* 0x3a38: ldp q0, q1, [x2, #256] *)
  w 0x4e08201a; (* 0x3a3c: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x3a40: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x3a44: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x3a48: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4a0440; (* 0x3a4c: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x3a50: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x3a54: orr v26.16b, v26.16b, v4.16b *)
  w 0xad4b0c42; (* 0x3a58: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x3a5c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x3a60: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x3a64: eor v26.16b, v26.16b, v5.16b *)
  w 0xad4c0440; (* 0x3a68: ldp q0, q1, [x2, #384] *)
  w 0x4e08201b; (* 0x3a6c: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad4d0c42; (* 0x3a70: ldp q2, q3, [x2, #416] *)
  w 0x4e092044; (* 0x3a74: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x3a78: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4e0440; (* 0x3a7c: ldp q0, q1, [x2, #448] *)
  w 0x4e0a2004; (* 0x3a80: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x3a84: orr v27.16b, v27.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3a88: ldp q2, q3, [x2, #480] *)
  w 0x4e0b2044; (* 0x3a8c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x3a90: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x3a94: eor v27.16b, v27.16b, v5.16b *)
  w 0xad500440; (* 0x3a98: ldp q0, q1, [x2, #512] *)
  w 0x4e08201c; (* 0x3a9c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x3aa0: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3aa4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x3aa8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad520440; (* 0x3aac: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x3ab0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x3ab4: orr v28.16b, v28.16b, v4.16b *)
  w 0xad530c42; (* 0x3ab8: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x3abc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x3ac0: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x3ac4: eor v28.16b, v28.16b, v5.16b *)
  w 0xad540440; (* 0x3ac8: ldp q0, q1, [x2, #640] *)
  w 0x4e08201d; (* 0x3acc: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad550c42; (* 0x3ad0: ldp q2, q3, [x2, #672] *)
  w 0x4e092044; (* 0x3ad4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x3ad8: orr v29.16b, v29.16b, v4.16b *)
  w 0xad560440; (* 0x3adc: ldp q0, q1, [x2, #704] *)
  w 0x4e0a2004; (* 0x3ae0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x3ae4: orr v29.16b, v29.16b, v4.16b *)
  w 0xad570c42; (* 0x3ae8: ldp q2, q3, [x2, #736] *)
  w 0x4e0b2044; (* 0x3aec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x3af0: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x3af4: eor v29.16b, v29.16b, v5.16b *)
  w 0xad580440; (* 0x3af8: ldp q0, q1, [x2, #768] *)
  w 0x4e08201e; (* 0x3afc: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x3b00: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x3b04: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x3b08: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5a0440; (* 0x3b0c: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x3b10: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x3b14: orr v30.16b, v30.16b, v4.16b *)
  w 0xad5b0c42; (* 0x3b18: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3b1c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x3b20: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x3b24: eor v30.16b, v30.16b, v5.16b *)
  w 0xad5c0440; (* 0x3b28: ldp q0, q1, [x2, #896] *)
  w 0x4e08201f; (* 0x3b2c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad5d0c42; (* 0x3b30: ldp q2, q3, [x2, #928] *)
  w 0x4e092044; (* 0x3b34: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x3b38: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x3b3c: ldp q0, q1, [x2, #960] *)
  w 0x4e0a2004; (* 0x3b40: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x3b44: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x3b48: ldp q2, q3, [x2, #992] *)
  w 0x4e0b2044; (* 0x3b4c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x3b50: orr v31.16b, v31.16b, v4.16b *)
  w 0x4f00e5e4; (* 0x3b54: movi v4.16b, #0xf *)
  w 0x4e251c84; (* 0x3b58: and v4.16b, v4.16b, v5.16b *)
  w 0x6e241fff; (* 0x3b5c: eor v31.16b, v31.16b, v4.16b *)
  w 0x91100042; (* 0x3b60: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x3b64: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x3b68: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x3b6c: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x3b70: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x3b74: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x3b78: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x3b7c: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x3b80: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x3b84: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x3b88: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x3b8c: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x3b90: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x3b94: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x3b98: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x3b9c: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x3ba0: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x3ba4: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x3ba8: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x3bac: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x3bb0: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x3bb4: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x3bb8: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x3bbc: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x3bc0: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x3bc4: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x3bc8: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x3bcc: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x3bd0: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x3bd4: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x3bd8: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x3bdc: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x3be0: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x3be4: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x3be8: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x3bec: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x3bf0: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x3bf4: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x3bf8: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x3bfc: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x3c00: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x3c04: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x3c08: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x3c0c: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x3c10: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x3c14: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x3c18: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x3c1c: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x3c20: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x3c24: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x3c28: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x3c2c: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x3c30: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x3c34: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x3c38: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x3c3c: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x3c40: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x3c44: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x3c48: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x3c4c: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x3c50: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x3c54: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x3c58: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x3c5c: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x3c60: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x3c64: str q27, [x3] *)
  w 0x3d80a07e; (* 0x3c68: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x3c6c: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x3c70: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x3c74: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x3c78: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x3c7c: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x3c80: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x3c84: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x3c88: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x3c8c: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x3c90: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x3c94: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x3c98: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x3c9c: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x3ca0: str q31, [x3, #9600] *)
  w 0x910280c6; (* 0x3ca4: add x6, x6, #0xa0 *)
  w 0x910040e7; (* 0x3ca8: add x7, x7, #0x10 *)
  w 0xf10004a5; (* 0x3cac: subs x5, x5, #0x1 *)
  w 0x54ff7081; (* 0x3cb0: b.ne 2ac0 <Lp521_jscalarmulbase_alt_cb_c4l_tab> // b.any *)
  w 0x3dc000e8; (* 0x3cb4: ldr q8, [x7] *)
  w 0x3dc010e5; (* 0x3cb8: ldr q5, [x7, #64] *)
  w 0x4f01e404; (* 0x3cbc: movi v4.16b, #0x20 *)
  w 0x6e248509; (* 0x3cc0: sub v9.16b, v8.16b, v4.16b *)
  w 0x6e24852a; (* 0x3cc4: sub v10.16b, v9.16b, v4.16b *)
  w 0x6e24854b; (* 0x3cc8: sub v11.16b, v10.16b, v4.16b *)
  w 0x6e24856c; (* 0x3ccc: sub v12.16b, v11.16b, v4.16b *)
  w 0x6e24858d; (* 0x3cd0: sub v13.16b, v12.16b, v4.16b *)
  w 0x6e2485ae; (* 0x3cd4: sub v14.16b, v13.16b, v4.16b *)
  w 0x6e2485cf; (* 0x3cd8: sub v15.16b, v14.16b, v4.16b *)
  w 0x4f07e706; (* 0x3cdc: movi v6.16b, #0xf8 *)
  w 0x4f00e7e7; (* 0x3ce0: movi v7.16b, #0x1f *)
  w 0x4e251cc6; (* 0x3ce4: and v6.16b, v6.16b, v5.16b *)
  w 0x4e251ce7; (* 0x3ce8: and v7.16b, v7.16b, v5.16b *)
  w 0xaa0603e3; (* 0x3cec: mov x3, x6 *)
  w 0xd2800084; (* 0x3cf0: mov x4, #0x4 // #4 *)
  w 0xd503201f; (* 0x3cf4: nop *)
  w 0xd503201f; (* 0x3cf8: nop *)
  w 0xd503201f; (* 0x3cfc: nop *)
  w 0xad400440; (* 0x3d00: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x3d04: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x3d08: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3d0c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x3d10: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x3d14: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x3d18: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x3d1c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x3d20: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x3d24: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x3d28: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x3d2c: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x3d30: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e10; (* 0x3d34: orr v16.16b, v16.16b, v4.16b *)
  w 0xad450c42; (* 0x3d38: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x3d3c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e10; (* 0x3d40: orr v16.16b, v16.16b, v4.16b *)
  w 0xad460440; (* 0x3d44: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x3d48: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e10; (* 0x3d4c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad470c42; (* 0x3d50: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x3d54: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e10; (* 0x3d58: orr v16.16b, v16.16b, v4.16b *)
  w 0xad480440; (* 0x3d5c: ldp q0, q1, [x2, #256] *)
  w 0x4e082011; (* 0x3d60: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x3d64: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x3d68: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x3d6c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4a0440; (* 0x3d70: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x3d74: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x3d78: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4b0c42; (* 0x3d7c: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x3d80: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x3d84: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4c0440; (* 0x3d88: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x3d8c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e31; (* 0x3d90: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4d0c42; (* 0x3d94: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x3d98: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e31; (* 0x3d9c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4e0440; (* 0x3da0: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x3da4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e31; (* 0x3da8: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3dac: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x3db0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e31; (* 0x3db4: orr v17.16b, v17.16b, v4.16b *)
  w 0xad500440; (* 0x3db8: ldp q0, q1, [x2, #512] *)
  w 0x4e082012; (* 0x3dbc: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x3dc0: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3dc4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x3dc8: orr v18.16b, v18.16b, v4.16b *)
  w 0xad520440; (* 0x3dcc: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x3dd0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x3dd4: orr v18.16b, v18.16b, v4.16b *)
  w 0xad530c42; (* 0x3dd8: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x3ddc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x3de0: orr v18.16b, v18.16b, v4.16b *)
  w 0xad540440; (* 0x3de4: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x3de8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e52; (* 0x3dec: orr v18.16b, v18.16b, v4.16b *)
  w 0xad550c42; (* 0x3df0: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x3df4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e52; (* 0x3df8: orr v18.16b, v18.16b, v4.16b *)
  w 0xad560440; (* 0x3dfc: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x3e00: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e52; (* 0x3e04: orr v18.16b, v18.16b, v4.16b *)
  w 0xad570c42; (* 0x3e08: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x3e0c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e52; (* 0x3e10: orr v18.16b, v18.16b, v4.16b *)
  w 0xad580440; (* 0x3e14: ldp q0, q1, [x2, #768] *)
  w 0x4e082013; (* 0x3e18: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x3e1c: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x3e20: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x3e24: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5a0440; (* 0x3e28: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x3e2c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x3e30: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5b0c42; (* 0x3e34: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3e38: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x3e3c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5c0440; (* 0x3e40: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x3e44: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e73; (* 0x3e48: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5d0c42; (* 0x3e4c: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x3e50: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e73; (* 0x3e54: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5e0440; (* 0x3e58: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x3e5c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e73; (* 0x3e60: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5f0c42; (* 0x3e64: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x3e68: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e73; (* 0x3e6c: orr v19.16b, v19.16b, v4.16b *)
  w 0x91100042; (* 0x3e70: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x3e74: ldp q0, q1, [x2] *)
  w 0x4e082014; (* 0x3e78: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x3e7c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3e80: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x3e84: orr v20.16b, v20.16b, v4.16b *)
  w 0xad420440; (* 0x3e88: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x3e8c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x3e90: orr v20.16b, v20.16b, v4.16b *)
  w 0xad430c42; (* 0x3e94: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x3e98: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x3e9c: orr v20.16b, v20.16b, v4.16b *)
  w 0xad440440; (* 0x3ea0: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x3ea4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e94; (* 0x3ea8: orr v20.16b, v20.16b, v4.16b *)
  w 0xad450c42; (* 0x3eac: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x3eb0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e94; (* 0x3eb4: orr v20.16b, v20.16b, v4.16b *)
  w 0xad460440; (* 0x3eb8: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x3ebc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e94; (* 0x3ec0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad470c42; (* 0x3ec4: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x3ec8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e94; (* 0x3ecc: orr v20.16b, v20.16b, v4.16b *)
  w 0xad480440; (* 0x3ed0: ldp q0, q1, [x2, #256] *)
  w 0x4e082015; (* 0x3ed4: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x3ed8: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x3edc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x3ee0: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4a0440; (* 0x3ee4: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x3ee8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x3eec: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4b0c42; (* 0x3ef0: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x3ef4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x3ef8: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4c0440; (* 0x3efc: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x3f00: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41eb5; (* 0x3f04: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4d0c42; (* 0x3f08: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x3f0c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41eb5; (* 0x3f10: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4e0440; (* 0x3f14: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x3f18: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41eb5; (* 0x3f1c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4f0c42; (* 0x3f20: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x3f24: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41eb5; (* 0x3f28: orr v21.16b, v21.16b, v4.16b *)
  w 0xad500440; (* 0x3f2c: ldp q0, q1, [x2, #512] *)
  w 0x4e082016; (* 0x3f30: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x3f34: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x3f38: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x3f3c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad520440; (* 0x3f40: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x3f44: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x3f48: orr v22.16b, v22.16b, v4.16b *)
  w 0xad530c42; (* 0x3f4c: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x3f50: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x3f54: orr v22.16b, v22.16b, v4.16b *)
  w 0xad540440; (* 0x3f58: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x3f5c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ed6; (* 0x3f60: orr v22.16b, v22.16b, v4.16b *)
  w 0xad550c42; (* 0x3f64: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x3f68: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ed6; (* 0x3f6c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad560440; (* 0x3f70: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x3f74: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ed6; (* 0x3f78: orr v22.16b, v22.16b, v4.16b *)
  w 0xad570c42; (* 0x3f7c: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x3f80: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ed6; (* 0x3f84: orr v22.16b, v22.16b, v4.16b *)
  w 0xad580440; (* 0x3f88: ldp q0, q1, [x2, #768] *)
  w 0x4e082017; (* 0x3f8c: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x3f90: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x3f94: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x3f98: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5a0440; (* 0x3f9c: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x3fa0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x3fa4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5b0c42; (* 0x3fa8: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x3fac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x3fb0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5c0440; (* 0x3fb4: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x3fb8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ef7; (* 0x3fbc: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5d0c42; (* 0x3fc0: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x3fc4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ef7; (* 0x3fc8: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x3fcc: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x3fd0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ef7; (* 0x3fd4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x3fd8: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x3fdc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ef7; (* 0x3fe0: orr v23.16b, v23.16b, v4.16b *)
  w 0x91100042; (* 0x3fe4: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x3fe8: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x3fec: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x3ff0: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x3ff4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x3ff8: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x3ffc: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4000: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x4004: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x4008: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x400c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x4010: orr v24.16b, v24.16b, v4.16b *)
  w 0xad440440; (* 0x4014: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x4018: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f18; (* 0x401c: orr v24.16b, v24.16b, v4.16b *)
  w 0xad450c42; (* 0x4020: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4024: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f18; (* 0x4028: orr v24.16b, v24.16b, v4.16b *)
  w 0xad460440; (* 0x402c: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x4030: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f18; (* 0x4034: orr v24.16b, v24.16b, v4.16b *)
  w 0xad470c42; (* 0x4038: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x403c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f18; (* 0x4040: orr v24.16b, v24.16b, v4.16b *)
  w 0xad480440; (* 0x4044: ldp q0, q1, [x2, #256] *)
  w 0x4e082019; (* 0x4048: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x404c: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4050: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x4054: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4a0440; (* 0x4058: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x405c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x4060: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4064: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4068: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x406c: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4c0440; (* 0x4070: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4074: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f39; (* 0x4078: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4d0c42; (* 0x407c: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4080: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f39; (* 0x4084: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4e0440; (* 0x4088: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x408c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f39; (* 0x4090: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4094: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x4098: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f39; (* 0x409c: orr v25.16b, v25.16b, v4.16b *)
  w 0xad500440; (* 0x40a0: ldp q0, q1, [x2, #512] *)
  w 0x4e08201a; (* 0x40a4: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x40a8: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x40ac: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x40b0: orr v26.16b, v26.16b, v4.16b *)
  w 0xad520440; (* 0x40b4: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x40b8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x40bc: orr v26.16b, v26.16b, v4.16b *)
  w 0xad530c42; (* 0x40c0: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x40c4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x40c8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad540440; (* 0x40cc: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x40d0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f5a; (* 0x40d4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad550c42; (* 0x40d8: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x40dc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f5a; (* 0x40e0: orr v26.16b, v26.16b, v4.16b *)
  w 0xad560440; (* 0x40e4: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x40e8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f5a; (* 0x40ec: orr v26.16b, v26.16b, v4.16b *)
  w 0xad570c42; (* 0x40f0: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x40f4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f5a; (* 0x40f8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad580440; (* 0x40fc: ldp q0, q1, [x2, #768] *)
  w 0x4e08201b; (* 0x4100: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x4104: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x4108: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x410c: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5a0440; (* 0x4110: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x4114: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x4118: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5b0c42; (* 0x411c: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4120: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x4124: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5c0440; (* 0x4128: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x412c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f7b; (* 0x4130: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5d0c42; (* 0x4134: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x4138: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f7b; (* 0x413c: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5e0440; (* 0x4140: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x4144: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f7b; (* 0x4148: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5f0c42; (* 0x414c: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x4150: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f7b; (* 0x4154: orr v27.16b, v27.16b, v4.16b *)
  w 0x91100042; (* 0x4158: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x415c: ldp q0, q1, [x2] *)
  w 0x4e08201c; (* 0x4160: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4164: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4168: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x416c: orr v28.16b, v28.16b, v4.16b *)
  w 0xad420440; (* 0x4170: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4174: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x4178: orr v28.16b, v28.16b, v4.16b *)
  w 0xad430c42; (* 0x417c: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4180: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x4184: orr v28.16b, v28.16b, v4.16b *)
  w 0xad440440; (* 0x4188: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x418c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f9c; (* 0x4190: orr v28.16b, v28.16b, v4.16b *)
  w 0xad450c42; (* 0x4194: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4198: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f9c; (* 0x419c: orr v28.16b, v28.16b, v4.16b *)
  w 0xad460440; (* 0x41a0: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x41a4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f9c; (* 0x41a8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad470c42; (* 0x41ac: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x41b0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f9c; (* 0x41b4: orr v28.16b, v28.16b, v4.16b *)
  w 0xad480440; (* 0x41b8: ldp q0, q1, [x2, #256] *)
  w 0x4e08201d; (* 0x41bc: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x41c0: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x41c4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x41c8: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4a0440; (* 0x41cc: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x41d0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x41d4: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4b0c42; (* 0x41d8: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x41dc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x41e0: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4c0440; (* 0x41e4: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x41e8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fbd; (* 0x41ec: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4d0c42; (* 0x41f0: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x41f4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fbd; (* 0x41f8: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4e0440; (* 0x41fc: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4200: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fbd; (* 0x4204: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4208: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x420c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fbd; (* 0x4210: orr v29.16b, v29.16b, v4.16b *)
  w 0xad500440; (* 0x4214: ldp q0, q1, [x2, #512] *)
  w 0x4e08201e; (* 0x4218: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x421c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4220: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x4224: orr v30.16b, v30.16b, v4.16b *)
  w 0xad520440; (* 0x4228: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x422c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x4230: orr v30.16b, v30.16b, v4.16b *)
  w 0xad530c42; (* 0x4234: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x4238: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x423c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad540440; (* 0x4240: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4244: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fde; (* 0x4248: orr v30.16b, v30.16b, v4.16b *)
  w 0xad550c42; (* 0x424c: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4250: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fde; (* 0x4254: orr v30.16b, v30.16b, v4.16b *)
  w 0xad560440; (* 0x4258: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x425c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fde; (* 0x4260: orr v30.16b, v30.16b, v4.16b *)
  w 0xad570c42; (* 0x4264: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x4268: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fde; (* 0x426c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad580440; (* 0x4270: ldp q0, q1, [x2, #768] *)
  w 0x4e08201f; (* 0x4274: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x4278: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x427c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x4280: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5a0440; (* 0x4284: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x4288: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x428c: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5b0c42; (* 0x4290: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4294: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x4298: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5c0440; (* 0x429c: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x42a0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fff; (* 0x42a4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5d0c42; (* 0x42a8: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x42ac: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fff; (* 0x42b0: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x42b4: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x42b8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fff; (* 0x42bc: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x42c0: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x42c4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fff; (* 0x42c8: orr v31.16b, v31.16b, v4.16b *)
  w 0x91100042; (* 0x42cc: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x42d0: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x42d4: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x42d8: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x42dc: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x42e0: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x42e4: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x42e8: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x42ec: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x42f0: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x42f4: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x42f8: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x42fc: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x4300: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x4304: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x4308: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x430c: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x4310: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x4314: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x4318: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x431c: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x4320: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x4324: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x4328: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x432c: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x4330: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x4334: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x4338: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x433c: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x4340: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x4344: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x4348: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x434c: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x4350: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x4354: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x4358: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x435c: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x4360: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x4364: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x4368: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x436c: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x4370: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x4374: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x4378: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x437c: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x4380: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x4384: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x4388: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x438c: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x4390: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x4394: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x4398: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x439c: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x43a0: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x43a4: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x43a8: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x43ac: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x43b0: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x43b4: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x43b8: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x43bc: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x43c0: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x43c4: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x43c8: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x43cc: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x43d0: str q27, [x3] *)
  w 0x3d80a07e; (* 0x43d4: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x43d8: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x43dc: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x43e0: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x43e4: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x43e8: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x43ec: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x43f0: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x43f4: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x43f8: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x43fc: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x4400: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x4404: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x4408: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x440c: str q31, [x3, #9600] *)
  w 0x91004063; (* 0x4410: add x3, x3, #0x10 *)
  w 0xf1000484; (* 0x4414: subs x4, x4, #0x1 *)
  w 0x54ffc741; (* 0x4418: b.ne 3d00 <Lp521_jscalarmulbase_alt_cb_c4l_b_x> // b.any *)
  w 0xad400440; (* 0x441c: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x4420: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4424: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4428: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x442c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x4430: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4434: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x4438: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x443c: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4440: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x4444: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x4448: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x444c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e10; (* 0x4450: orr v16.16b, v16.16b, v4.16b *)
  w 0xad450c42; (* 0x4454: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4458: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e10; (* 0x445c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad460440; (* 0x4460: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x4464: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e10; (* 0x4468: orr v16.16b, v16.16b, v4.16b *)
  w 0xad470c42; (* 0x446c: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x4470: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e10; (* 0x4474: orr v16.16b, v16.16b, v4.16b *)
  w 0xad480440; (* 0x4478: ldp q0, q1, [x2, #256] *)
  w 0x4e082011; (* 0x447c: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x4480: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4484: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x4488: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4a0440; (* 0x448c: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4490: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x4494: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4498: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x449c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x44a0: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4c0440; (* 0x44a4: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x44a8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e31; (* 0x44ac: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4d0c42; (* 0x44b0: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x44b4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e31; (* 0x44b8: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4e0440; (* 0x44bc: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x44c0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e31; (* 0x44c4: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4f0c42; (* 0x44c8: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x44cc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e31; (* 0x44d0: orr v17.16b, v17.16b, v4.16b *)
  w 0xad500440; (* 0x44d4: ldp q0, q1, [x2, #512] *)
  w 0x4e082012; (* 0x44d8: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x44dc: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x44e0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x44e4: orr v18.16b, v18.16b, v4.16b *)
  w 0xad520440; (* 0x44e8: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x44ec: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x44f0: orr v18.16b, v18.16b, v4.16b *)
  w 0xad530c42; (* 0x44f4: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x44f8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x44fc: orr v18.16b, v18.16b, v4.16b *)
  w 0xad540440; (* 0x4500: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4504: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e52; (* 0x4508: orr v18.16b, v18.16b, v4.16b *)
  w 0xad550c42; (* 0x450c: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4510: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e52; (* 0x4514: orr v18.16b, v18.16b, v4.16b *)
  w 0xad560440; (* 0x4518: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x451c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e52; (* 0x4520: orr v18.16b, v18.16b, v4.16b *)
  w 0xad570c42; (* 0x4524: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x4528: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e52; (* 0x452c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad580440; (* 0x4530: ldp q0, q1, [x2, #768] *)
  w 0x4e082013; (* 0x4534: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x4538: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x453c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x4540: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5a0440; (* 0x4544: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x4548: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x454c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5b0c42; (* 0x4550: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4554: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x4558: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5c0440; (* 0x455c: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x4560: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e73; (* 0x4564: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5d0c42; (* 0x4568: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x456c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e73; (* 0x4570: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5e0440; (* 0x4574: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x4578: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e73; (* 0x457c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5f0c42; (* 0x4580: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x4584: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e73; (* 0x4588: orr v19.16b, v19.16b, v4.16b *)
  w 0x91100042; (* 0x458c: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x4590: ldp q0, q1, [x2] *)
  w 0x4e082014; (* 0x4594: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4598: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x459c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x45a0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad420440; (* 0x45a4: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x45a8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x45ac: orr v20.16b, v20.16b, v4.16b *)
  w 0xad430c42; (* 0x45b0: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x45b4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x45b8: orr v20.16b, v20.16b, v4.16b *)
  w 0xad440440; (* 0x45bc: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x45c0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e94; (* 0x45c4: orr v20.16b, v20.16b, v4.16b *)
  w 0xad450c42; (* 0x45c8: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x45cc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e94; (* 0x45d0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad460440; (* 0x45d4: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x45d8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e94; (* 0x45dc: orr v20.16b, v20.16b, v4.16b *)
  w 0xad470c42; (* 0x45e0: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x45e4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e94; (* 0x45e8: orr v20.16b, v20.16b, v4.16b *)
  w 0xad480440; (* 0x45ec: ldp q0, q1, [x2, #256] *)
  w 0x4e082015; (* 0x45f0: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x45f4: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x45f8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x45fc: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4a0440; (* 0x4600: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4604: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x4608: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4b0c42; (* 0x460c: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4610: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x4614: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4c0440; (* 0x4618: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x461c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41eb5; (* 0x4620: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4d0c42; (* 0x4624: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4628: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41eb5; (* 0x462c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4e0440; (* 0x4630: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4634: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41eb5; (* 0x4638: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4f0c42; (* 0x463c: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x4640: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41eb5; (* 0x4644: orr v21.16b, v21.16b, v4.16b *)
  w 0xad500440; (* 0x4648: ldp q0, q1, [x2, #512] *)
  w 0x4e082016; (* 0x464c: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x4650: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4654: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x4658: orr v22.16b, v22.16b, v4.16b *)
  w 0xad520440; (* 0x465c: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x4660: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x4664: orr v22.16b, v22.16b, v4.16b *)
  w 0xad530c42; (* 0x4668: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x466c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x4670: orr v22.16b, v22.16b, v4.16b *)
  w 0xad540440; (* 0x4674: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4678: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ed6; (* 0x467c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad550c42; (* 0x4680: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4684: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ed6; (* 0x4688: orr v22.16b, v22.16b, v4.16b *)
  w 0xad560440; (* 0x468c: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x4690: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ed6; (* 0x4694: orr v22.16b, v22.16b, v4.16b *)
  w 0xad570c42; (* 0x4698: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x469c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ed6; (* 0x46a0: orr v22.16b, v22.16b, v4.16b *)
  w 0xad580440; (* 0x46a4: ldp q0, q1, [x2, #768] *)
  w 0x4e082017; (* 0x46a8: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x46ac: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x46b0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x46b4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5a0440; (* 0x46b8: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x46bc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x46c0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5b0c42; (* 0x46c4: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x46c8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x46cc: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5c0440; (* 0x46d0: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x46d4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ef7; (* 0x46d8: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5d0c42; (* 0x46dc: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x46e0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ef7; (* 0x46e4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x46e8: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x46ec: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ef7; (* 0x46f0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x46f4: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x46f8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ef7; (* 0x46fc: orr v23.16b, v23.16b, v4.16b *)
  w 0x91100042; (* 0x4700: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x4704: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x4708: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x470c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4710: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x4714: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x4718: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x471c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x4720: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x4724: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4728: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x472c: orr v24.16b, v24.16b, v4.16b *)
  w 0xad440440; (* 0x4730: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x4734: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f18; (* 0x4738: orr v24.16b, v24.16b, v4.16b *)
  w 0xad450c42; (* 0x473c: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4740: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f18; (* 0x4744: orr v24.16b, v24.16b, v4.16b *)
  w 0xad460440; (* 0x4748: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x474c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f18; (* 0x4750: orr v24.16b, v24.16b, v4.16b *)
  w 0xad470c42; (* 0x4754: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x4758: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f18; (* 0x475c: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x4760: eor v24.16b, v24.16b, v6.16b *)
  w 0xad480440; (* 0x4764: ldp q0, q1, [x2, #256] *)
  w 0x4e082019; (* 0x4768: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x476c: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4770: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x4774: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4a0440; (* 0x4778: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x477c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x4780: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4784: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4788: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x478c: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4c0440; (* 0x4790: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4794: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f39; (* 0x4798: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4d0c42; (* 0x479c: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x47a0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f39; (* 0x47a4: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4e0440; (* 0x47a8: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x47ac: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f39; (* 0x47b0: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4f0c42; (* 0x47b4: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x47b8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f39; (* 0x47bc: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x47c0: eor v25.16b, v25.16b, v5.16b *)
  w 0xad500440; (* 0x47c4: ldp q0, q1, [x2, #512] *)
  w 0x4e08201a; (* 0x47c8: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x47cc: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x47d0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x47d4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad520440; (* 0x47d8: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x47dc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x47e0: orr v26.16b, v26.16b, v4.16b *)
  w 0xad530c42; (* 0x47e4: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x47e8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x47ec: orr v26.16b, v26.16b, v4.16b *)
  w 0xad540440; (* 0x47f0: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x47f4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f5a; (* 0x47f8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad550c42; (* 0x47fc: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4800: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f5a; (* 0x4804: orr v26.16b, v26.16b, v4.16b *)
  w 0xad560440; (* 0x4808: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x480c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f5a; (* 0x4810: orr v26.16b, v26.16b, v4.16b *)
  w 0xad570c42; (* 0x4814: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x4818: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f5a; (* 0x481c: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x4820: eor v26.16b, v26.16b, v5.16b *)
  w 0xad580440; (* 0x4824: ldp q0, q1, [x2, #768] *)
  w 0x4e08201b; (* 0x4828: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x482c: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x4830: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x4834: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5a0440; (* 0x4838: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x483c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x4840: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5b0c42; (* 0x4844: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4848: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x484c: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5c0440; (* 0x4850: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x4854: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f7b; (* 0x4858: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5d0c42; (* 0x485c: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x4860: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f7b; (* 0x4864: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5e0440; (* 0x4868: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x486c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f7b; (* 0x4870: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5f0c42; (* 0x4874: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x4878: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f7b; (* 0x487c: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x4880: eor v27.16b, v27.16b, v5.16b *)
  w 0x91100042; (* 0x4884: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x4888: ldp q0, q1, [x2] *)
  w 0x4e08201c; (* 0x488c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4890: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4894: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x4898: orr v28.16b, v28.16b, v4.16b *)
  w 0xad420440; (* 0x489c: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x48a0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x48a4: orr v28.16b, v28.16b, v4.16b *)
  w 0xad430c42; (* 0x48a8: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x48ac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x48b0: orr v28.16b, v28.16b, v4.16b *)
  w 0xad440440; (* 0x48b4: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x48b8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f9c; (* 0x48bc: orr v28.16b, v28.16b, v4.16b *)
  w 0xad450c42; (* 0x48c0: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x48c4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f9c; (* 0x48c8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad460440; (* 0x48cc: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x48d0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f9c; (* 0x48d4: orr v28.16b, v28.16b, v4.16b *)
  w 0xad470c42; (* 0x48d8: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x48dc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f9c; (* 0x48e0: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x48e4: eor v28.16b, v28.16b, v5.16b *)
  w 0xad480440; (* 0x48e8: ldp q0, q1, [x2, #256] *)
  w 0x4e08201d; (* 0x48ec: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x48f0: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x48f4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x48f8: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4a0440; (* 0x48fc: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4900: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x4904: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4908: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x490c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x4910: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4c0440; (* 0x4914: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4918: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fbd; (* 0x491c: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4d0c42; (* 0x4920: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4924: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fbd; (* 0x4928: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4e0440; (* 0x492c: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4930: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fbd; (* 0x4934: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4938: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x493c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fbd; (* 0x4940: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x4944: eor v29.16b, v29.16b, v5.16b *)
  w 0xad500440; (* 0x4948: ldp q0, q1, [x2, #512] *)
  w 0x4e08201e; (* 0x494c: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x4950: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4954: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x4958: orr v30.16b, v30.16b, v4.16b *)
  w 0xad520440; (* 0x495c: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x4960: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x4964: orr v30.16b, v30.16b, v4.16b *)
  w 0xad530c42; (* 0x4968: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x496c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x4970: orr v30.16b, v30.16b, v4.16b *)
  w 0xad540440; (* 0x4974: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4978: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fde; (* 0x497c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad550c42; (* 0x4980: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4984: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fde; (* 0x4988: orr v30.16b, v30.16b, v4.16b *)
  w 0xad560440; (* 0x498c: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x4990: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fde; (* 0x4994: orr v30.16b, v30.16b, v4.16b *)
  w 0xad570c42; (* 0x4998: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x499c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fde; (* 0x49a0: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x49a4: eor v30.16b, v30.16b, v5.16b *)
  w 0xad580440; (* 0x49a8: ldp q0, q1, [x2, #768] *)
  w 0x4e08201f; (* 0x49ac: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x49b0: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x49b4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x49b8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5a0440; (* 0x49bc: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x49c0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x49c4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5b0c42; (* 0x49c8: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x49cc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x49d0: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5c0440; (* 0x49d4: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x49d8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fff; (* 0x49dc: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5d0c42; (* 0x49e0: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x49e4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fff; (* 0x49e8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x49ec: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x49f0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fff; (* 0x49f4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x49f8: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x49fc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fff; (* 0x4a00: orr v31.16b, v31.16b, v4.16b *)
  w 0x6e271fff; (* 0x4a04: eor v31.16b, v31.16b, v7.16b *)
  w 0x91100042; (* 0x4a08: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x4a0c: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x4a10: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x4a14: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x4a18: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x4a1c: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x4a20: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x4a24: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x4a28: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x4a2c: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x4a30: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x4a34: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x4a38: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x4a3c: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x4a40: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x4a44: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x4a48: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x4a4c: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x4a50: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x4a54: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x4a58: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x4a5c: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x4a60: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x4a64: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x4a68: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x4a6c: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x4a70: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x4a74: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x4a78: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x4a7c: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x4a80: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x4a84: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x4a88: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x4a8c: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x4a90: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x4a94: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x4a98: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x4a9c: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x4aa0: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x4aa4: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x4aa8: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x4aac: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x4ab0: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x4ab4: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x4ab8: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x4abc: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x4ac0: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x4ac4: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x4ac8: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x4acc: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x4ad0: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x4ad4: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x4ad8: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x4adc: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x4ae0: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x4ae4: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x4ae8: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x4aec: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x4af0: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x4af4: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x4af8: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x4afc: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x4b00: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x4b04: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x4b08: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d8010db; (* 0x4b0c: str q27, [x6, #64] *)
  w 0x5e180777; (* 0x4b10: mov d23, v27.d[1] *)
  w 0xfd0048d7; (* 0x4b14: str d23, [x6, #144] *)
  w 0x3d80b0de; (* 0x4b18: str q30, [x6, #704] *)
  w 0x5e1807d7; (* 0x4b1c: mov d23, v30.d[1] *)
  w 0xfd0188d7; (* 0x4b20: str d23, [x6, #784] *)
  w 0x3d8150dd; (* 0x4b24: str q29, [x6, #1344] *)
  w 0x5e1807b7; (* 0x4b28: mov d23, v29.d[1] *)
  w 0xfd02c8d7; (* 0x4b2c: str d23, [x6, #1424] *)
  w 0x3d81f0d6; (* 0x4b30: str q22, [x6, #1984] *)
  w 0x5e1806d7; (* 0x4b34: mov d23, v22.d[1] *)
  w 0xfd0408d7; (* 0x4b38: str d23, [x6, #2064] *)
  w 0x3d8290c4; (* 0x4b3c: str q4, [x6, #2624] *)
  w 0x5e180497; (* 0x4b40: mov d23, v4.d[1] *)
  w 0xfd0548d7; (* 0x4b44: str d23, [x6, #2704] *)
  w 0x3d8330d0; (* 0x4b48: str q16, [x6, #3264] *)
  w 0x5e180617; (* 0x4b4c: mov d23, v16.d[1] *)
  w 0xfd0688d7; (* 0x4b50: str d23, [x6, #3344] *)
  w 0x3d83d0d2; (* 0x4b54: str q18, [x6, #3904] *)
  w 0x5e180657; (* 0x4b58: mov d23, v18.d[1] *)
  w 0xfd07c8d7; (* 0x4b5c: str d23, [x6, #3984] *)
  w 0x3d8470dc; (* 0x4b60: str q28, [x6, #4544] *)
  w 0x5e180797; (* 0x4b64: mov d23, v28.d[1] *)
  w 0xfd0908d7; (* 0x4b68: str d23, [x6, #4624] *)
  w 0x3d8510d4; (* 0x4b6c: str q20, [x6, #5184] *)
  w 0x5e180697; (* 0x4b70: mov d23, v20.d[1] *)
  w 0xfd0a48d7; (* 0x4b74: str d23, [x6, #5264] *)
  w 0x3d85b0da; (* 0x4b78: str q26, [x6, #5824] *)
  w 0x5e180757; (* 0x4b7c: mov d23, v26.d[1] *)
  w 0xfd0b88d7; (* 0x4b80: str d23, [x6, #5904] *)
  w 0x3d8650d8; (* 0x4b84: str q24, [x6, #6464] *)
  w 0x5e180717; (* 0x4b88: mov d23, v24.d[1] *)
  w 0xfd0cc8d7; (* 0x4b8c: str d23, [x6, #6544] *)
  w 0x3d86f0d9; (* 0x4b90: str q25, [x6, #7104] *)
  w 0x5e180737; (* 0x4b94: mov d23, v25.d[1] *)
  w 0xfd0e08d7; (* 0x4b98: str d23, [x6, #7184] *)
  w 0x3d8790d1; (* 0x4b9c: str q17, [x6, #7744] *)
  w 0x5e180637; (* 0x4ba0: mov d23, v17.d[1] *)
  w 0xfd0f48d7; (* 0x4ba4: str d23, [x6, #7824] *)
  w 0x3d8830d3; (* 0x4ba8: str q19, [x6, #8384] *)
  w 0x5e180677; (* 0x4bac: mov d23, v19.d[1] *)
  w 0xfd1088d7; (* 0x4bb0: str d23, [x6, #8464] *)
  w 0x3d88d0d5; (* 0x4bb4: str q21, [x6, #9024] *)
  w 0x5e1806b7; (* 0x4bb8: mov d23, v21.d[1] *)
  w 0xfd11c8d7; (* 0x4bbc: str d23, [x6, #9104] *)
  w 0x3d8970df; (* 0x4bc0: str q31, [x6, #9664] *)
  w 0x5e1807f7; (* 0x4bc4: mov d23, v31.d[1] *)
  w 0xfd1308d7; (* 0x4bc8: str d23, [x6, #9744] *)
  w 0x910140c3; (* 0x4bcc: add x3, x6, #0x50 *)
  w 0xd2800064; (* 0x4bd0: mov x4, #0x3 // #3 *)
  w 0xd503201f; (* 0x4bd4: nop *)
  w 0xd503201f; (* 0x4bd8: nop *)
  w 0xd503201f; (* 0x4bdc: nop *)
  w 0xd503201f; (* 0x4be0: nop *)
  w 0xd503201f; (* 0x4be4: nop *)
  w 0xd503201f; (* 0x4be8: nop *)
  w 0xd503201f; (* 0x4bec: nop *)
  w 0xd503201f; (* 0x4bf0: nop *)
  w 0xd503201f; (* 0x4bf4: nop *)
  w 0xd503201f; (* 0x4bf8: nop *)
  w 0xd503201f; (* 0x4bfc: nop *)
  w 0xad400440; (* 0x4c00: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x4c04: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4c08: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4c0c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x4c10: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x4c14: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4c18: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x4c1c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x4c20: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4c24: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x4c28: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x4c2c: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x4c30: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e10; (* 0x4c34: orr v16.16b, v16.16b, v4.16b *)
  w 0xad450c42; (* 0x4c38: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4c3c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e10; (* 0x4c40: orr v16.16b, v16.16b, v4.16b *)
  w 0xad460440; (* 0x4c44: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x4c48: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e10; (* 0x4c4c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad470c42; (* 0x4c50: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x4c54: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e10; (* 0x4c58: orr v16.16b, v16.16b, v4.16b *)
  w 0x6e261e10; (* 0x4c5c: eor v16.16b, v16.16b, v6.16b *)
  w 0xad480440; (* 0x4c60: ldp q0, q1, [x2, #256] *)
  w 0x4e082011; (* 0x4c64: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x4c68: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4c6c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x4c70: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4a0440; (* 0x4c74: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4c78: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x4c7c: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4c80: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4c84: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x4c88: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4c0440; (* 0x4c8c: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4c90: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e31; (* 0x4c94: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4d0c42; (* 0x4c98: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4c9c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e31; (* 0x4ca0: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4e0440; (* 0x4ca4: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4ca8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e31; (* 0x4cac: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4cb0: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x4cb4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e31; (* 0x4cb8: orr v17.16b, v17.16b, v4.16b *)
  w 0x6e251e31; (* 0x4cbc: eor v17.16b, v17.16b, v5.16b *)
  w 0xad500440; (* 0x4cc0: ldp q0, q1, [x2, #512] *)
  w 0x4e082012; (* 0x4cc4: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x4cc8: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4ccc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x4cd0: orr v18.16b, v18.16b, v4.16b *)
  w 0xad520440; (* 0x4cd4: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x4cd8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x4cdc: orr v18.16b, v18.16b, v4.16b *)
  w 0xad530c42; (* 0x4ce0: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x4ce4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x4ce8: orr v18.16b, v18.16b, v4.16b *)
  w 0xad540440; (* 0x4cec: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4cf0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e52; (* 0x4cf4: orr v18.16b, v18.16b, v4.16b *)
  w 0xad550c42; (* 0x4cf8: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4cfc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e52; (* 0x4d00: orr v18.16b, v18.16b, v4.16b *)
  w 0xad560440; (* 0x4d04: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x4d08: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e52; (* 0x4d0c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad570c42; (* 0x4d10: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x4d14: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e52; (* 0x4d18: orr v18.16b, v18.16b, v4.16b *)
  w 0x6e251e52; (* 0x4d1c: eor v18.16b, v18.16b, v5.16b *)
  w 0xad580440; (* 0x4d20: ldp q0, q1, [x2, #768] *)
  w 0x4e082013; (* 0x4d24: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x4d28: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x4d2c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x4d30: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5a0440; (* 0x4d34: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x4d38: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x4d3c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5b0c42; (* 0x4d40: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4d44: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x4d48: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5c0440; (* 0x4d4c: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x4d50: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e73; (* 0x4d54: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5d0c42; (* 0x4d58: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x4d5c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e73; (* 0x4d60: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5e0440; (* 0x4d64: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x4d68: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e73; (* 0x4d6c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5f0c42; (* 0x4d70: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x4d74: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e73; (* 0x4d78: orr v19.16b, v19.16b, v4.16b *)
  w 0x6e251e73; (* 0x4d7c: eor v19.16b, v19.16b, v5.16b *)
  w 0x91100042; (* 0x4d80: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x4d84: ldp q0, q1, [x2] *)
  w 0x4e082014; (* 0x4d88: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4d8c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4d90: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x4d94: orr v20.16b, v20.16b, v4.16b *)
  w 0xad420440; (* 0x4d98: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4d9c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x4da0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad430c42; (* 0x4da4: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4da8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x4dac: orr v20.16b, v20.16b, v4.16b *)
  w 0xad440440; (* 0x4db0: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x4db4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e94; (* 0x4db8: orr v20.16b, v20.16b, v4.16b *)
  w 0xad450c42; (* 0x4dbc: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4dc0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e94; (* 0x4dc4: orr v20.16b, v20.16b, v4.16b *)
  w 0xad460440; (* 0x4dc8: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x4dcc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e94; (* 0x4dd0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad470c42; (* 0x4dd4: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x4dd8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e94; (* 0x4ddc: orr v20.16b, v20.16b, v4.16b *)
  w 0x6e251e94; (* 0x4de0: eor v20.16b, v20.16b, v5.16b *)
  w 0xad480440; (* 0x4de4: ldp q0, q1, [x2, #256] *)
  w 0x4e082015; (* 0x4de8: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x4dec: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4df0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x4df4: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4a0440; (* 0x4df8: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4dfc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x4e00: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4e04: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4e08: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x4e0c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4c0440; (* 0x4e10: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4e14: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41eb5; (* 0x4e18: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4d0c42; (* 0x4e1c: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4e20: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41eb5; (* 0x4e24: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4e0440; (* 0x4e28: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4e2c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41eb5; (* 0x4e30: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4e34: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x4e38: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41eb5; (* 0x4e3c: orr v21.16b, v21.16b, v4.16b *)
  w 0x6e251eb5; (* 0x4e40: eor v21.16b, v21.16b, v5.16b *)
  w 0xad500440; (* 0x4e44: ldp q0, q1, [x2, #512] *)
  w 0x4e082016; (* 0x4e48: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x4e4c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4e50: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x4e54: orr v22.16b, v22.16b, v4.16b *)
  w 0xad520440; (* 0x4e58: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x4e5c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x4e60: orr v22.16b, v22.16b, v4.16b *)
  w 0xad530c42; (* 0x4e64: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x4e68: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x4e6c: orr v22.16b, v22.16b, v4.16b *)
  w 0xad540440; (* 0x4e70: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4e74: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ed6; (* 0x4e78: orr v22.16b, v22.16b, v4.16b *)
  w 0xad550c42; (* 0x4e7c: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x4e80: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ed6; (* 0x4e84: orr v22.16b, v22.16b, v4.16b *)
  w 0xad560440; (* 0x4e88: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x4e8c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ed6; (* 0x4e90: orr v22.16b, v22.16b, v4.16b *)
  w 0xad570c42; (* 0x4e94: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x4e98: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ed6; (* 0x4e9c: orr v22.16b, v22.16b, v4.16b *)
  w 0x6e251ed6; (* 0x4ea0: eor v22.16b, v22.16b, v5.16b *)
  w 0xad580440; (* 0x4ea4: ldp q0, q1, [x2, #768] *)
  w 0x4e082017; (* 0x4ea8: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x4eac: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x4eb0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x4eb4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5a0440; (* 0x4eb8: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x4ebc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x4ec0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5b0c42; (* 0x4ec4: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x4ec8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x4ecc: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5c0440; (* 0x4ed0: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x4ed4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ef7; (* 0x4ed8: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5d0c42; (* 0x4edc: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x4ee0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ef7; (* 0x4ee4: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x4ee8: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x4eec: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ef7; (* 0x4ef0: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x4ef4: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x4ef8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ef7; (* 0x4efc: orr v23.16b, v23.16b, v4.16b *)
  w 0x6e271ef7; (* 0x4f00: eor v23.16b, v23.16b, v7.16b *)
  w 0x91100042; (* 0x4f04: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x4f08: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x4f0c: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x4f10: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x4f14: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x4f18: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x4f1c: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x4f20: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x4f24: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x4f28: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x4f2c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x4f30: orr v24.16b, v24.16b, v4.16b *)
  w 0xad440440; (* 0x4f34: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x4f38: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f18; (* 0x4f3c: orr v24.16b, v24.16b, v4.16b *)
  w 0xad450c42; (* 0x4f40: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x4f44: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f18; (* 0x4f48: orr v24.16b, v24.16b, v4.16b *)
  w 0xad460440; (* 0x4f4c: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x4f50: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f18; (* 0x4f54: orr v24.16b, v24.16b, v4.16b *)
  w 0xad470c42; (* 0x4f58: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x4f5c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f18; (* 0x4f60: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x4f64: eor v24.16b, v24.16b, v6.16b *)
  w 0xad480440; (* 0x4f68: ldp q0, q1, [x2, #256] *)
  w 0x4e082019; (* 0x4f6c: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x4f70: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x4f74: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x4f78: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4a0440; (* 0x4f7c: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x4f80: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x4f84: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4b0c42; (* 0x4f88: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x4f8c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x4f90: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4c0440; (* 0x4f94: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x4f98: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f39; (* 0x4f9c: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4d0c42; (* 0x4fa0: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x4fa4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f39; (* 0x4fa8: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4e0440; (* 0x4fac: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x4fb0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f39; (* 0x4fb4: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4f0c42; (* 0x4fb8: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x4fbc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f39; (* 0x4fc0: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x4fc4: eor v25.16b, v25.16b, v5.16b *)
  w 0xad500440; (* 0x4fc8: ldp q0, q1, [x2, #512] *)
  w 0x4e08201a; (* 0x4fcc: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x4fd0: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x4fd4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x4fd8: orr v26.16b, v26.16b, v4.16b *)
  w 0xad520440; (* 0x4fdc: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x4fe0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x4fe4: orr v26.16b, v26.16b, v4.16b *)
  w 0xad530c42; (* 0x4fe8: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x4fec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x4ff0: orr v26.16b, v26.16b, v4.16b *)
  w 0xad540440; (* 0x4ff4: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x4ff8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f5a; (* 0x4ffc: orr v26.16b, v26.16b, v4.16b *)
  w 0xad550c42; (* 0x5000: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x5004: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f5a; (* 0x5008: orr v26.16b, v26.16b, v4.16b *)
  w 0xad560440; (* 0x500c: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x5010: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f5a; (* 0x5014: orr v26.16b, v26.16b, v4.16b *)
  w 0xad570c42; (* 0x5018: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x501c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f5a; (* 0x5020: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x5024: eor v26.16b, v26.16b, v5.16b *)
  w 0xad580440; (* 0x5028: ldp q0, q1, [x2, #768] *)
  w 0x4e08201b; (* 0x502c: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x5030: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x5034: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x5038: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5a0440; (* 0x503c: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x5040: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x5044: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5b0c42; (* 0x5048: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x504c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x5050: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5c0440; (* 0x5054: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x5058: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f7b; (* 0x505c: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5d0c42; (* 0x5060: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x5064: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f7b; (* 0x5068: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5e0440; (* 0x506c: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x5070: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f7b; (* 0x5074: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5f0c42; (* 0x5078: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x507c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f7b; (* 0x5080: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x5084: eor v27.16b, v27.16b, v5.16b *)
  w 0x91100042; (* 0x5088: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x508c: ldp q0, q1, [x2] *)
  w 0x4e08201c; (* 0x5090: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x5094: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x5098: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x509c: orr v28.16b, v28.16b, v4.16b *)
  w 0xad420440; (* 0x50a0: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x50a4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x50a8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad430c42; (* 0x50ac: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x50b0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x50b4: orr v28.16b, v28.16b, v4.16b *)
  w 0xad440440; (* 0x50b8: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x50bc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f9c; (* 0x50c0: orr v28.16b, v28.16b, v4.16b *)
  w 0xad450c42; (* 0x50c4: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x50c8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f9c; (* 0x50cc: orr v28.16b, v28.16b, v4.16b *)
  w 0xad460440; (* 0x50d0: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x50d4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f9c; (* 0x50d8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad470c42; (* 0x50dc: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x50e0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f9c; (* 0x50e4: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x50e8: eor v28.16b, v28.16b, v5.16b *)
  w 0xad480440; (* 0x50ec: ldp q0, q1, [x2, #256] *)
  w 0x4e08201d; (* 0x50f0: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x50f4: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x50f8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x50fc: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4a0440; (* 0x5100: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x5104: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x5108: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4b0c42; (* 0x510c: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x5110: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x5114: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4c0440; (* 0x5118: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x511c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fbd; (* 0x5120: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4d0c42; (* 0x5124: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x5128: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fbd; (* 0x512c: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4e0440; (* 0x5130: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x5134: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fbd; (* 0x5138: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4f0c42; (* 0x513c: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x5140: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fbd; (* 0x5144: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x5148: eor v29.16b, v29.16b, v5.16b *)
  w 0xad500440; (* 0x514c: ldp q0, q1, [x2, #512] *)
  w 0x4e08201e; (* 0x5150: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x5154: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x5158: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x515c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad520440; (* 0x5160: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x5164: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x5168: orr v30.16b, v30.16b, v4.16b *)
  w 0xad530c42; (* 0x516c: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x5170: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x5174: orr v30.16b, v30.16b, v4.16b *)
  w 0xad540440; (* 0x5178: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x517c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fde; (* 0x5180: orr v30.16b, v30.16b, v4.16b *)
  w 0xad550c42; (* 0x5184: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x5188: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fde; (* 0x518c: orr v30.16b, v30.16b, v4.16b *)
  w 0xad560440; (* 0x5190: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x5194: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fde; (* 0x5198: orr v30.16b, v30.16b, v4.16b *)
  w 0xad570c42; (* 0x519c: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x51a0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fde; (* 0x51a4: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x51a8: eor v30.16b, v30.16b, v5.16b *)
  w 0xad580440; (* 0x51ac: ldp q0, q1, [x2, #768] *)
  w 0x4e08201f; (* 0x51b0: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x51b4: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x51b8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x51bc: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5a0440; (* 0x51c0: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x51c4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x51c8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5b0c42; (* 0x51cc: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x51d0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x51d4: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5c0440; (* 0x51d8: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x51dc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fff; (* 0x51e0: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5d0c42; (* 0x51e4: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x51e8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fff; (* 0x51ec: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x51f0: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x51f4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fff; (* 0x51f8: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x51fc: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x5200: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fff; (* 0x5204: orr v31.16b, v31.16b, v4.16b *)
  w 0x6e271fff; (* 0x5208: eor v31.16b, v31.16b, v7.16b *)
  w 0x91100042; (* 0x520c: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x5210: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x5214: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x5218: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x521c: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x5220: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x5224: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x5228: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x522c: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x5230: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x5234: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x5238: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x523c: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x5240: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x5244: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x5248: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x524c: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x5250: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x5254: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x5258: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x525c: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x5260: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x5264: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x5268: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x526c: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x5270: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x5274: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x5278: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x527c: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x5280: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x5284: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x5288: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x528c: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x5290: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x5294: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x5298: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x529c: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x52a0: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x52a4: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x52a8: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x52ac: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x52b0: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x52b4: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x52b8: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x52bc: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x52c0: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x52c4: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x52c8: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x52cc: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x52d0: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x52d4: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x52d8: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x52dc: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x52e0: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x52e4: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x52e8: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x52ec: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x52f0: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x52f4: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x52f8: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x52fc: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x5300: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x5304: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x5308: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x530c: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x5310: str q27, [x3] *)
  w 0x3d80a07e; (* 0x5314: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x5318: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x531c: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x5320: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x5324: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x5328: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x532c: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x5330: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x5334: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x5338: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x533c: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x5340: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x5344: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x5348: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x534c: str q31, [x3, #9600] *)
  w 0x91004063; (* 0x5350: add x3, x3, #0x10 *)
  w 0xf1000484; (* 0x5354: subs x4, x4, #0x1 *)
  w 0x54ffc541; (* 0x5358: b.ne 4c00 <Lp521_jscalarmulbase_alt_cb_c4l_b_y> // b.any *)
  w 0xad400440; (* 0x535c: ldp q0, q1, [x2] *)
  w 0x4e082010; (* 0x5360: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x5364: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x5368: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e10; (* 0x536c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad420440; (* 0x5370: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x5374: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e10; (* 0x5378: orr v16.16b, v16.16b, v4.16b *)
  w 0xad430c42; (* 0x537c: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x5380: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e10; (* 0x5384: orr v16.16b, v16.16b, v4.16b *)
  w 0xad440440; (* 0x5388: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x538c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e10; (* 0x5390: orr v16.16b, v16.16b, v4.16b *)
  w 0xad450c42; (* 0x5394: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x5398: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e10; (* 0x539c: orr v16.16b, v16.16b, v4.16b *)
  w 0xad460440; (* 0x53a0: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x53a4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e10; (* 0x53a8: orr v16.16b, v16.16b, v4.16b *)
  w 0xad470c42; (* 0x53ac: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x53b0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e10; (* 0x53b4: orr v16.16b, v16.16b, v4.16b *)
  w 0x6e261e10; (* 0x53b8: eor v16.16b, v16.16b, v6.16b *)
  w 0xad480440; (* 0x53bc: ldp q0, q1, [x2, #256] *)
  w 0x4e082011; (* 0x53c0: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x53c4: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x53c8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e31; (* 0x53cc: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4a0440; (* 0x53d0: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x53d4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e31; (* 0x53d8: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4b0c42; (* 0x53dc: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x53e0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e31; (* 0x53e4: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4c0440; (* 0x53e8: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x53ec: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e31; (* 0x53f0: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4d0c42; (* 0x53f4: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x53f8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e31; (* 0x53fc: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4e0440; (* 0x5400: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x5404: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e31; (* 0x5408: orr v17.16b, v17.16b, v4.16b *)
  w 0xad4f0c42; (* 0x540c: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x5410: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e31; (* 0x5414: orr v17.16b, v17.16b, v4.16b *)
  w 0x6e251e31; (* 0x5418: eor v17.16b, v17.16b, v5.16b *)
  w 0xad500440; (* 0x541c: ldp q0, q1, [x2, #512] *)
  w 0x4e082012; (* 0x5420: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x5424: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x5428: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e52; (* 0x542c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad520440; (* 0x5430: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x5434: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e52; (* 0x5438: orr v18.16b, v18.16b, v4.16b *)
  w 0xad530c42; (* 0x543c: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x5440: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e52; (* 0x5444: orr v18.16b, v18.16b, v4.16b *)
  w 0xad540440; (* 0x5448: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x544c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e52; (* 0x5450: orr v18.16b, v18.16b, v4.16b *)
  w 0xad550c42; (* 0x5454: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x5458: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e52; (* 0x545c: orr v18.16b, v18.16b, v4.16b *)
  w 0xad560440; (* 0x5460: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x5464: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e52; (* 0x5468: orr v18.16b, v18.16b, v4.16b *)
  w 0xad570c42; (* 0x546c: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x5470: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e52; (* 0x5474: orr v18.16b, v18.16b, v4.16b *)
  w 0x6e251e52; (* 0x5478: eor v18.16b, v18.16b, v5.16b *)
  w 0xad580440; (* 0x547c: ldp q0, q1, [x2, #768] *)
  w 0x4e082013; (* 0x5480: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x5484: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x5488: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e73; (* 0x548c: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5a0440; (* 0x5490: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x5494: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e73; (* 0x5498: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5b0c42; (* 0x549c: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x54a0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e73; (* 0x54a4: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5c0440; (* 0x54a8: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x54ac: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e73; (* 0x54b0: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5d0c42; (* 0x54b4: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x54b8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e73; (* 0x54bc: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5e0440; (* 0x54c0: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x54c4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e73; (* 0x54c8: orr v19.16b, v19.16b, v4.16b *)
  w 0xad5f0c42; (* 0x54cc: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x54d0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e73; (* 0x54d4: orr v19.16b, v19.16b, v4.16b *)
  w 0x6e251e73; (* 0x54d8: eor v19.16b, v19.16b, v5.16b *)
  w 0x91100042; (* 0x54dc: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x54e0: ldp q0, q1, [x2] *)
  w 0x4e082014; (* 0x54e4: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x54e8: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x54ec: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41e94; (* 0x54f0: orr v20.16b, v20.16b, v4.16b *)
  w 0xad420440; (* 0x54f4: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x54f8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41e94; (* 0x54fc: orr v20.16b, v20.16b, v4.16b *)
  w 0xad430c42; (* 0x5500: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x5504: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41e94; (* 0x5508: orr v20.16b, v20.16b, v4.16b *)
  w 0xad440440; (* 0x550c: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x5510: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41e94; (* 0x5514: orr v20.16b, v20.16b, v4.16b *)
  w 0xad450c42; (* 0x5518: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x551c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41e94; (* 0x5520: orr v20.16b, v20.16b, v4.16b *)
  w 0xad460440; (* 0x5524: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x5528: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41e94; (* 0x552c: orr v20.16b, v20.16b, v4.16b *)
  w 0xad470c42; (* 0x5530: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x5534: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41e94; (* 0x5538: orr v20.16b, v20.16b, v4.16b *)
  w 0x6e251e94; (* 0x553c: eor v20.16b, v20.16b, v5.16b *)
  w 0xad480440; (* 0x5540: ldp q0, q1, [x2, #256] *)
  w 0x4e082015; (* 0x5544: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x5548: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x554c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41eb5; (* 0x5550: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4a0440; (* 0x5554: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x5558: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41eb5; (* 0x555c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4b0c42; (* 0x5560: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x5564: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41eb5; (* 0x5568: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4c0440; (* 0x556c: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x5570: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41eb5; (* 0x5574: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4d0c42; (* 0x5578: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x557c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41eb5; (* 0x5580: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4e0440; (* 0x5584: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x5588: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41eb5; (* 0x558c: orr v21.16b, v21.16b, v4.16b *)
  w 0xad4f0c42; (* 0x5590: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x5594: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41eb5; (* 0x5598: orr v21.16b, v21.16b, v4.16b *)
  w 0x6e251eb5; (* 0x559c: eor v21.16b, v21.16b, v5.16b *)
  w 0xad500440; (* 0x55a0: ldp q0, q1, [x2, #512] *)
  w 0x4e082016; (* 0x55a4: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x55a8: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x55ac: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ed6; (* 0x55b0: orr v22.16b, v22.16b, v4.16b *)
  w 0xad520440; (* 0x55b4: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x55b8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ed6; (* 0x55bc: orr v22.16b, v22.16b, v4.16b *)
  w 0xad530c42; (* 0x55c0: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x55c4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ed6; (* 0x55c8: orr v22.16b, v22.16b, v4.16b *)
  w 0xad540440; (* 0x55cc: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x55d0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ed6; (* 0x55d4: orr v22.16b, v22.16b, v4.16b *)
  w 0xad550c42; (* 0x55d8: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x55dc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ed6; (* 0x55e0: orr v22.16b, v22.16b, v4.16b *)
  w 0xad560440; (* 0x55e4: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x55e8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ed6; (* 0x55ec: orr v22.16b, v22.16b, v4.16b *)
  w 0xad570c42; (* 0x55f0: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x55f4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ed6; (* 0x55f8: orr v22.16b, v22.16b, v4.16b *)
  w 0x6e251ed6; (* 0x55fc: eor v22.16b, v22.16b, v5.16b *)
  w 0xad580440; (* 0x5600: ldp q0, q1, [x2, #768] *)
  w 0x4e082017; (* 0x5604: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x5608: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x560c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41ef7; (* 0x5610: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5a0440; (* 0x5614: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x5618: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41ef7; (* 0x561c: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5b0c42; (* 0x5620: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x5624: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41ef7; (* 0x5628: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5c0440; (* 0x562c: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x5630: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41ef7; (* 0x5634: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5d0c42; (* 0x5638: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x563c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41ef7; (* 0x5640: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5e0440; (* 0x5644: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x5648: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41ef7; (* 0x564c: orr v23.16b, v23.16b, v4.16b *)
  w 0xad5f0c42; (* 0x5650: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x5654: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41ef7; (* 0x5658: orr v23.16b, v23.16b, v4.16b *)
  w 0x6e271ef7; (* 0x565c: eor v23.16b, v23.16b, v7.16b *)
  w 0x91100042; (* 0x5660: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x5664: ldp q0, q1, [x2] *)
  w 0x4e082018; (* 0x5668: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x566c: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x5670: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f18; (* 0x5674: orr v24.16b, v24.16b, v4.16b *)
  w 0xad420440; (* 0x5678: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x567c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f18; (* 0x5680: orr v24.16b, v24.16b, v4.16b *)
  w 0xad430c42; (* 0x5684: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x5688: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f18; (* 0x568c: orr v24.16b, v24.16b, v4.16b *)
  w 0xad440440; (* 0x5690: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x5694: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f18; (* 0x5698: orr v24.16b, v24.16b, v4.16b *)
  w 0xad450c42; (* 0x569c: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x56a0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f18; (* 0x56a4: orr v24.16b, v24.16b, v4.16b *)
  w 0xad460440; (* 0x56a8: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x56ac: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f18; (* 0x56b0: orr v24.16b, v24.16b, v4.16b *)
  w 0xad470c42; (* 0x56b4: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x56b8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f18; (* 0x56bc: orr v24.16b, v24.16b, v4.16b *)
  w 0x6e261f18; (* 0x56c0: eor v24.16b, v24.16b, v6.16b *)
  w 0xad480440; (* 0x56c4: ldp q0, q1, [x2, #256] *)
  w 0x4e082019; (* 0x56c8: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x56cc: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x56d0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f39; (* 0x56d4: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4a0440; (* 0x56d8: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x56dc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f39; (* 0x56e0: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4b0c42; (* 0x56e4: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x56e8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f39; (* 0x56ec: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4c0440; (* 0x56f0: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x56f4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f39; (* 0x56f8: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4d0c42; (* 0x56fc: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x5700: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f39; (* 0x5704: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4e0440; (* 0x5708: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x570c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f39; (* 0x5710: orr v25.16b, v25.16b, v4.16b *)
  w 0xad4f0c42; (* 0x5714: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x5718: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f39; (* 0x571c: orr v25.16b, v25.16b, v4.16b *)
  w 0x6e251f39; (* 0x5720: eor v25.16b, v25.16b, v5.16b *)
  w 0xad500440; (* 0x5724: ldp q0, q1, [x2, #512] *)
  w 0x4e08201a; (* 0x5728: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x572c: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x5730: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f5a; (* 0x5734: orr v26.16b, v26.16b, v4.16b *)
  w 0xad520440; (* 0x5738: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x573c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f5a; (* 0x5740: orr v26.16b, v26.16b, v4.16b *)
  w 0xad530c42; (* 0x5744: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x5748: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f5a; (* 0x574c: orr v26.16b, v26.16b, v4.16b *)
  w 0xad540440; (* 0x5750: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x5754: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f5a; (* 0x5758: orr v26.16b, v26.16b, v4.16b *)
  w 0xad550c42; (* 0x575c: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x5760: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f5a; (* 0x5764: orr v26.16b, v26.16b, v4.16b *)
  w 0xad560440; (* 0x5768: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x576c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f5a; (* 0x5770: orr v26.16b, v26.16b, v4.16b *)
  w 0xad570c42; (* 0x5774: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x5778: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f5a; (* 0x577c: orr v26.16b, v26.16b, v4.16b *)
  w 0x6e251f5a; (* 0x5780: eor v26.16b, v26.16b, v5.16b *)
  w 0xad580440; (* 0x5784: ldp q0, q1, [x2, #768] *)
  w 0x4e08201b; (* 0x5788: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x578c: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x5790: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f7b; (* 0x5794: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5a0440; (* 0x5798: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x579c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f7b; (* 0x57a0: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5b0c42; (* 0x57a4: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x57a8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f7b; (* 0x57ac: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5c0440; (* 0x57b0: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x57b4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f7b; (* 0x57b8: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5d0c42; (* 0x57bc: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x57c0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f7b; (* 0x57c4: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5e0440; (* 0x57c8: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x57cc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f7b; (* 0x57d0: orr v27.16b, v27.16b, v4.16b *)
  w 0xad5f0c42; (* 0x57d4: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x57d8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f7b; (* 0x57dc: orr v27.16b, v27.16b, v4.16b *)
  w 0x6e251f7b; (* 0x57e0: eor v27.16b, v27.16b, v5.16b *)
  w 0x91100042; (* 0x57e4: add x2, x2, #0x400 *)
  w 0xad400440; (* 0x57e8: ldp q0, q1, [x2] *)
  w 0x4e08201c; (* 0x57ec: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad410c42; (* 0x57f0: ldp q2, q3, [x2, #32] *)
  w 0x4e092044; (* 0x57f4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41f9c; (* 0x57f8: orr v28.16b, v28.16b, v4.16b *)
  w 0xad420440; (* 0x57fc: ldp q0, q1, [x2, #64] *)
  w 0x4e0a2004; (* 0x5800: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41f9c; (* 0x5804: orr v28.16b, v28.16b, v4.16b *)
  w 0xad430c42; (* 0x5808: ldp q2, q3, [x2, #96] *)
  w 0x4e0b2044; (* 0x580c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41f9c; (* 0x5810: orr v28.16b, v28.16b, v4.16b *)
  w 0xad440440; (* 0x5814: ldp q0, q1, [x2, #128] *)
  w 0x4e0c2004; (* 0x5818: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41f9c; (* 0x581c: orr v28.16b, v28.16b, v4.16b *)
  w 0xad450c42; (* 0x5820: ldp q2, q3, [x2, #160] *)
  w 0x4e0d2044; (* 0x5824: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41f9c; (* 0x5828: orr v28.16b, v28.16b, v4.16b *)
  w 0xad460440; (* 0x582c: ldp q0, q1, [x2, #192] *)
  w 0x4e0e2004; (* 0x5830: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41f9c; (* 0x5834: orr v28.16b, v28.16b, v4.16b *)
  w 0xad470c42; (* 0x5838: ldp q2, q3, [x2, #224] *)
  w 0x4e0f2044; (* 0x583c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41f9c; (* 0x5840: orr v28.16b, v28.16b, v4.16b *)
  w 0x6e251f9c; (* 0x5844: eor v28.16b, v28.16b, v5.16b *)
  w 0xad480440; (* 0x5848: ldp q0, q1, [x2, #256] *)
  w 0x4e08201d; (* 0x584c: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad490c42; (* 0x5850: ldp q2, q3, [x2, #288] *)
  w 0x4e092044; (* 0x5854: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fbd; (* 0x5858: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4a0440; (* 0x585c: ldp q0, q1, [x2, #320] *)
  w 0x4e0a2004; (* 0x5860: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fbd; (* 0x5864: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4b0c42; (* 0x5868: ldp q2, q3, [x2, #352] *)
  w 0x4e0b2044; (* 0x586c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fbd; (* 0x5870: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4c0440; (* 0x5874: ldp q0, q1, [x2, #384] *)
  w 0x4e0c2004; (* 0x5878: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fbd; (* 0x587c: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4d0c42; (* 0x5880: ldp q2, q3, [x2, #416] *)
  w 0x4e0d2044; (* 0x5884: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fbd; (* 0x5888: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4e0440; (* 0x588c: ldp q0, q1, [x2, #448] *)
  w 0x4e0e2004; (* 0x5890: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fbd; (* 0x5894: orr v29.16b, v29.16b, v4.16b *)
  w 0xad4f0c42; (* 0x5898: ldp q2, q3, [x2, #480] *)
  w 0x4e0f2044; (* 0x589c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fbd; (* 0x58a0: orr v29.16b, v29.16b, v4.16b *)
  w 0x6e251fbd; (* 0x58a4: eor v29.16b, v29.16b, v5.16b *)
  w 0xad500440; (* 0x58a8: ldp q0, q1, [x2, #512] *)
  w 0x4e08201e; (* 0x58ac: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad510c42; (* 0x58b0: ldp q2, q3, [x2, #544] *)
  w 0x4e092044; (* 0x58b4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fde; (* 0x58b8: orr v30.16b, v30.16b, v4.16b *)
  w 0xad520440; (* 0x58bc: ldp q0, q1, [x2, #576] *)
  w 0x4e0a2004; (* 0x58c0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fde; (* 0x58c4: orr v30.16b, v30.16b, v4.16b *)
  w 0xad530c42; (* 0x58c8: ldp q2, q3, [x2, #608] *)
  w 0x4e0b2044; (* 0x58cc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fde; (* 0x58d0: orr v30.16b, v30.16b, v4.16b *)
  w 0xad540440; (* 0x58d4: ldp q0, q1, [x2, #640] *)
  w 0x4e0c2004; (* 0x58d8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fde; (* 0x58dc: orr v30.16b, v30.16b, v4.16b *)
  w 0xad550c42; (* 0x58e0: ldp q2, q3, [x2, #672] *)
  w 0x4e0d2044; (* 0x58e4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fde; (* 0x58e8: orr v30.16b, v30.16b, v4.16b *)
  w 0xad560440; (* 0x58ec: ldp q0, q1, [x2, #704] *)
  w 0x4e0e2004; (* 0x58f0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fde; (* 0x58f4: orr v30.16b, v30.16b, v4.16b *)
  w 0xad570c42; (* 0x58f8: ldp q2, q3, [x2, #736] *)
  w 0x4e0f2044; (* 0x58fc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fde; (* 0x5900: orr v30.16b, v30.16b, v4.16b *)
  w 0x6e251fde; (* 0x5904: eor v30.16b, v30.16b, v5.16b *)
  w 0xad580440; (* 0x5908: ldp q0, q1, [x2, #768] *)
  w 0x4e08201f; (* 0x590c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  w 0xad590c42; (* 0x5910: ldp q2, q3, [x2, #800] *)
  w 0x4e092044; (* 0x5914: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  w 0x4ea41fff; (* 0x5918: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5a0440; (* 0x591c: ldp q0, q1, [x2, #832] *)
  w 0x4e0a2004; (* 0x5920: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  w 0x4ea41fff; (* 0x5924: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5b0c42; (* 0x5928: ldp q2, q3, [x2, #864] *)
  w 0x4e0b2044; (* 0x592c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  w 0x4ea41fff; (* 0x5930: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5c0440; (* 0x5934: ldp q0, q1, [x2, #896] *)
  w 0x4e0c2004; (* 0x5938: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  w 0x4ea41fff; (* 0x593c: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5d0c42; (* 0x5940: ldp q2, q3, [x2, #928] *)
  w 0x4e0d2044; (* 0x5944: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  w 0x4ea41fff; (* 0x5948: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5e0440; (* 0x594c: ldp q0, q1, [x2, #960] *)
  w 0x4e0e2004; (* 0x5950: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  w 0x4ea41fff; (* 0x5954: orr v31.16b, v31.16b, v4.16b *)
  w 0xad5f0c42; (* 0x5958: ldp q2, q3, [x2, #992] *)
  w 0x4e0f2044; (* 0x595c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  w 0x4ea41fff; (* 0x5960: orr v31.16b, v31.16b, v4.16b *)
  w 0x4f00e5e4; (* 0x5964: movi v4.16b, #0xf *)
  w 0x4e251c84; (* 0x5968: and v4.16b, v4.16b, v5.16b *)
  w 0x6e241fff; (* 0x596c: eor v31.16b, v31.16b, v4.16b *)
  w 0x91100042; (* 0x5970: add x2, x2, #0x400 *)
  w 0x4e113a04; (* 0x5974: zip1 v4.16b, v16.16b, v17.16b *)
  w 0x4e117a11; (* 0x5978: zip2 v17.16b, v16.16b, v17.16b *)
  w 0x4e133a50; (* 0x597c: zip1 v16.16b, v18.16b, v19.16b *)
  w 0x4e137a53; (* 0x5980: zip2 v19.16b, v18.16b, v19.16b *)
  w 0x4e153a92; (* 0x5984: zip1 v18.16b, v20.16b, v21.16b *)
  w 0x4e157a95; (* 0x5988: zip2 v21.16b, v20.16b, v21.16b *)
  w 0x4e173ad4; (* 0x598c: zip1 v20.16b, v22.16b, v23.16b *)
  w 0x4e177ad7; (* 0x5990: zip2 v23.16b, v22.16b, v23.16b *)
  w 0x4e193b16; (* 0x5994: zip1 v22.16b, v24.16b, v25.16b *)
  w 0x4e197b19; (* 0x5998: zip2 v25.16b, v24.16b, v25.16b *)
  w 0x4e1b3b58; (* 0x599c: zip1 v24.16b, v26.16b, v27.16b *)
  w 0x4e1b7b5b; (* 0x59a0: zip2 v27.16b, v26.16b, v27.16b *)
  w 0x4e1d3b9a; (* 0x59a4: zip1 v26.16b, v28.16b, v29.16b *)
  w 0x4e1d7b9d; (* 0x59a8: zip2 v29.16b, v28.16b, v29.16b *)
  w 0x4e1f3bdc; (* 0x59ac: zip1 v28.16b, v30.16b, v31.16b *)
  w 0x4e1f7bdf; (* 0x59b0: zip2 v31.16b, v30.16b, v31.16b *)
  w 0x4e50389e; (* 0x59b4: zip1 v30.8h, v4.8h, v16.8h *)
  w 0x4e507890; (* 0x59b8: zip2 v16.8h, v4.8h, v16.8h *)
  w 0x4e543a44; (* 0x59bc: zip1 v4.8h, v18.8h, v20.8h *)
  w 0x4e547a54; (* 0x59c0: zip2 v20.8h, v18.8h, v20.8h *)
  w 0x4e583ad2; (* 0x59c4: zip1 v18.8h, v22.8h, v24.8h *)
  w 0x4e587ad8; (* 0x59c8: zip2 v24.8h, v22.8h, v24.8h *)
  w 0x4e5c3b56; (* 0x59cc: zip1 v22.8h, v26.8h, v28.8h *)
  w 0x4e5c7b5c; (* 0x59d0: zip2 v28.8h, v26.8h, v28.8h *)
  w 0x4e533a3a; (* 0x59d4: zip1 v26.8h, v17.8h, v19.8h *)
  w 0x4e537a33; (* 0x59d8: zip2 v19.8h, v17.8h, v19.8h *)
  w 0x4e573ab1; (* 0x59dc: zip1 v17.8h, v21.8h, v23.8h *)
  w 0x4e577ab7; (* 0x59e0: zip2 v23.8h, v21.8h, v23.8h *)
  w 0x4e5b3b35; (* 0x59e4: zip1 v21.8h, v25.8h, v27.8h *)
  w 0x4e5b7b3b; (* 0x59e8: zip2 v27.8h, v25.8h, v27.8h *)
  w 0x4e5f3bb9; (* 0x59ec: zip1 v25.8h, v29.8h, v31.8h *)
  w 0x4e5f7bbf; (* 0x59f0: zip2 v31.8h, v29.8h, v31.8h *)
  w 0x4e843bdd; (* 0x59f4: zip1 v29.4s, v30.4s, v4.4s *)
  w 0x4e847bc4; (* 0x59f8: zip2 v4.4s, v30.4s, v4.4s *)
  w 0x4e963a5e; (* 0x59fc: zip1 v30.4s, v18.4s, v22.4s *)
  w 0x4e967a56; (* 0x5a00: zip2 v22.4s, v18.4s, v22.4s *)
  w 0x4e943a12; (* 0x5a04: zip1 v18.4s, v16.4s, v20.4s *)
  w 0x4e947a14; (* 0x5a08: zip2 v20.4s, v16.4s, v20.4s *)
  w 0x4e9c3b10; (* 0x5a0c: zip1 v16.4s, v24.4s, v28.4s *)
  w 0x4e9c7b1c; (* 0x5a10: zip2 v28.4s, v24.4s, v28.4s *)
  w 0x4e913b58; (* 0x5a14: zip1 v24.4s, v26.4s, v17.4s *)
  w 0x4e917b51; (* 0x5a18: zip2 v17.4s, v26.4s, v17.4s *)
  w 0x4e993aba; (* 0x5a1c: zip1 v26.4s, v21.4s, v25.4s *)
  w 0x4e997ab9; (* 0x5a20: zip2 v25.4s, v21.4s, v25.4s *)
  w 0x4e973a75; (* 0x5a24: zip1 v21.4s, v19.4s, v23.4s *)
  w 0x4e977a77; (* 0x5a28: zip2 v23.4s, v19.4s, v23.4s *)
  w 0x4e9f3b73; (* 0x5a2c: zip1 v19.4s, v27.4s, v31.4s *)
  w 0x4e9f7b7f; (* 0x5a30: zip2 v31.4s, v27.4s, v31.4s *)
  w 0x4ede3bbb; (* 0x5a34: zip1 v27.2d, v29.2d, v30.2d *)
  w 0x4ede7bbe; (* 0x5a38: zip2 v30.2d, v29.2d, v30.2d *)
  w 0x4ed6389d; (* 0x5a3c: zip1 v29.2d, v4.2d, v22.2d *)
  w 0x4ed67896; (* 0x5a40: zip2 v22.2d, v4.2d, v22.2d *)
  w 0x4ed03a44; (* 0x5a44: zip1 v4.2d, v18.2d, v16.2d *)
  w 0x4ed07a50; (* 0x5a48: zip2 v16.2d, v18.2d, v16.2d *)
  w 0x4edc3a92; (* 0x5a4c: zip1 v18.2d, v20.2d, v28.2d *)
  w 0x4edc7a9c; (* 0x5a50: zip2 v28.2d, v20.2d, v28.2d *)
  w 0x4eda3b14; (* 0x5a54: zip1 v20.2d, v24.2d, v26.2d *)
  w 0x4eda7b1a; (* 0x5a58: zip2 v26.2d, v24.2d, v26.2d *)
  w 0x4ed93a38; (* 0x5a5c: zip1 v24.2d, v17.2d, v25.2d *)
  w 0x4ed97a39; (* 0x5a60: zip2 v25.2d, v17.2d, v25.2d *)
  w 0x4ed33ab1; (* 0x5a64: zip1 v17.2d, v21.2d, v19.2d *)
  w 0x4ed37ab3; (* 0x5a68: zip2 v19.2d, v21.2d, v19.2d *)
  w 0x4edf3af5; (* 0x5a6c: zip1 v21.2d, v23.2d, v31.2d *)
  w 0x4edf7aff; (* 0x5a70: zip2 v31.2d, v23.2d, v31.2d *)
  w 0x3d80007b; (* 0x5a74: str q27, [x3] *)
  w 0x3d80a07e; (* 0x5a78: str q30, [x3, #640] *)
  w 0x3d81407d; (* 0x5a7c: str q29, [x3, #1280] *)
  w 0x3d81e076; (* 0x5a80: str q22, [x3, #1920] *)
  w 0x3d828064; (* 0x5a84: str q4, [x3, #2560] *)
  w 0x3d832070; (* 0x5a88: str q16, [x3, #3200] *)
  w 0x3d83c072; (* 0x5a8c: str q18, [x3, #3840] *)
  w 0x3d84607c; (* 0x5a90: str q28, [x3, #4480] *)
  w 0x3d850074; (* 0x5a94: str q20, [x3, #5120] *)
  w 0x3d85a07a; (* 0x5a98: str q26, [x3, #5760] *)
  w 0x3d864078; (* 0x5a9c: str q24, [x3, #6400] *)
  w 0x3d86e079; (* 0x5aa0: str q25, [x3, #7040] *)
  w 0x3d878071; (* 0x5aa4: str q17, [x3, #7680] *)
  w 0x3d882073; (* 0x5aa8: str q19, [x3, #8320] *)
  w 0x3d88c075; (* 0x5aac: str q21, [x3, #8960] *)
  w 0x3d89607f; (* 0x5ab0: str q31, [x3, #9600] *)
  w 0x6d433fee; (* 0x5ab4: ldp d14, d15, [sp, #48] *)
  w 0x6d4237ec; (* 0x5ab8: ldp d12, d13, [sp, #32] *)
  w 0x6d412fea; (* 0x5abc: ldp d10, d11, [sp, #16] *)
  w 0x6cc427e8; (* 0x5ac0: ldp d8, d9, [sp], #64 *)
  w 0xd65f03c0 (* 0x5ac4: ret *)
]);;

let p521_jscalarmulbase_alt_table_data =
  last p521_jscalarmulbase_alt_const_data_list;;
let P521_JSCALARMULBASE_ALT_EXEC = ARM_MK_EXEC_RULE p521_jscalarmulbase_alt_mc;;

(* ========================================================================= *)
(* Main routine: general lemmas (copies of the R-form lemmas of the kP       *)
(* proof, own names; the conversion code of the main body is that of         *)
(* p521_jscalarmul_alt up to the load/store offsets).                        *)
(* ========================================================================= *)

(* The ten 64-bit words of an 80-byte R-form. *)

let CBM_RFORM_BYTES64 = prove
 (`!p a s. read (memory :> bytes(p,80)) s = a
           ==> read (memory :> bytes64 p) s = word(bigdigit a 0) /\
               read (memory :> bytes64 (word_add p (word 8))) s =
               word(bigdigit a 1) /\
               read (memory :> bytes64 (word_add p (word 16))) s =
               word(bigdigit a 2) /\
               read (memory :> bytes64 (word_add p (word 24))) s =
               word(bigdigit a 3) /\
               read (memory :> bytes64 (word_add p (word 32))) s =
               word(bigdigit a 4) /\
               read (memory :> bytes64 (word_add p (word 40))) s =
               word(bigdigit a 5) /\
               read (memory :> bytes64 (word_add p (word 48))) s =
               word(bigdigit a 6) /\
               read (memory :> bytes64 (word_add p (word 56))) s =
               word(bigdigit a 7) /\
               read (memory :> bytes64 (word_add p (word 64))) s =
               word(bigdigit a 8) /\
               read (memory :> bytes64 (word_add p (word 72))) s =
               word(bigdigit a 9)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_VAL; WORD_ADD_0]);;

(* A limb word w = 8 l split at bit s of l by lsl (61 - s) and lsr (s + 3). *)

let CBM_SHIFT_PAIR = prove
 (`!x s. x MOD 8 = 0 /\ x < 2 EXP 64 /\ 1 <= s /\ s <= 60
         ==> val(word_shl (word x:int64) (61 - s)) =
             2 EXP (64 - s) * ((x DIV 8) MOD 2 EXP s) /\
             val(word_ushr (word x:int64) (s + 3)) = (x DIV 8) DIV 2 EXP s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `l = x DIV 8` THEN
  SUBGOAL_THEN `x = 8 * l` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"] THEN
    UNDISCH_TAC `x MOD 8 = 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_SHL; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `2 EXP (61 - s) * 8 * l = 2 EXP (64 - s) * l` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ARITH_RULE `8 = 2 EXP 3`; GSYM EXP_ADD] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP 64 = 2 EXP (64 - s) * 2 EXP s` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[MOD_MULT2]];
    REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
    SIMP_TAC[DIV_MULT2; ARITH_EQ]]);;

let CBM_SHIFT_SUM = prove
 (`!x s. x MOD 8 = 0 /\ x < 2 EXP 64 /\ 1 <= s /\ s <= 60
         ==> &(val(word_shl (word x:int64) (61 - s))):real =
             &2 pow (64 - s) * &(x DIV 8) -
             &2 pow 64 * &(val(word_ushr (word x:int64) (s + 3)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `s:num`] CBM_SHIFT_PAIR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  MP_TAC(SPECL [`x DIV 8`; `2 EXP s`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP (64 - s) * 2 EXP s` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let cbm_shift_pairs = [2,6; 4,12; 6,18; 8,24; 1,30; 3,36; 5,42; 7,48];;

let CBM_SHIFTS_TAC (r:term) : tactic =
  MAP_EVERY (fun (k,s) ->
     MP_TAC(SPECL [mk_comb(mk_comb(`bigdigit`,r), mk_small_numeral k);
                   mk_small_numeral s] CBM_SHIFT_SUM) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[BIGDIGIT_BOUND] THEN CONV_TAC NUM_REDUCE_CONV;
       CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
       DISCH_THEN(fun th -> REWRITE_TAC[th])])
   cbm_shift_pairs;;

let CBM_USHR3 = prove
 (`!n i. val(word_ushr (word(bigdigit n i):int64) 3) = bigdigit n i DIV 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; BIGDIGIT_BOUND] THEN CONV_TAC NUM_REDUCE_CONV);;

let CBM_FORALL_1_7 = prove
 (`!P. (!k. 1 <= k /\ k <= 7 ==> P k) <=> (!k. k < 8 ==> 1 <= k ==> P k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_IMP] THEN EQ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CBM_CARRIED_EXPAND = prove
 (`!m. p521_hyb_carried m <=>
       bigdigit m 0 MOD 8 = 0 /\ bigdigit m 2 MOD 8 = 0 /\ bigdigit m 4 MOD 8 = 0 /\
       bigdigit m 6 MOD 8 = 0 /\ bigdigit m 8 MOD 8 = 0 /\ bigdigit m 1 MOD 8 = 0 /\
       bigdigit m 3 MOD 8 = 0 /\ bigdigit m 5 MOD 8 = 0 /\ bigdigit m 7 MOD 8 = 0 /\
       bigdigit m 0 DIV 8 < 2 EXP 58 + 128 /\
       bigdigit m 2 DIV 8 < 2 EXP 58 + 64 /\ bigdigit m 4 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 6 DIV 8 < 2 EXP 58 + 64 /\ bigdigit m 8 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 1 DIV 8 < 2 EXP 58 + 64 /\ bigdigit m 3 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 5 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 7 DIV 8 < 2 EXP 57 + 64`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_carried; p521_hyb_limb] THEN
  REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`] THEN
  REWRITE_TAC[CBM_FORALL_1_7] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CONJ_ACI]);;

let CBM_VAL_EXPAND = prove
 (`!m. p521_hyb_val m =
       bigdigit m 0 DIV 8 + 2 EXP 58 * bigdigit m 2 DIV 8 +
       2 EXP 116 * bigdigit m 4 DIV 8 + 2 EXP 174 * bigdigit m 6 DIV 8 +
       2 EXP 232 * bigdigit m 8 DIV 8 + 2 EXP 290 * bigdigit m 1 DIV 8 +
       2 EXP 348 * bigdigit m 3 DIV 8 + 2 EXP 406 * bigdigit m 5 DIV 8 +
       2 EXP 464 * bigdigit m 7 DIV 8`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_val; p521_hyb_limb; p521_hyb_rword] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CBM_WORD_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x /\
             word_and (word 18446744073709551615) x = x /\
             word_xor x (word 18446744073709551615) = word_not x`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* ========================================================================= *)
(* Main routine: lemmas for the recoding (the four TBL / CMTST / SLI         *)
(* blocks). Uses the chunk machinery of cb_lookup (p521_cbl_chunk t k =      *)
(* word(t DIV 2^(8 k)), P521_CBL_READ_CHUNK, P521_CBL_JOIN256).              *)
(* ========================================================================= *)

let CBM_JOIN512 = prove
 (`!t k. (word_join (p521_cbl_chunk t (k + 32):(256)word)
                    (p521_cbl_chunk t k:(256)word):(512)word) =
         p521_cbl_chunk t k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  REWRITE_TAC[ARITH_RULE `8 * (k + 32) = 8 * k + 256`; EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`t DIV 2 EXP (8 * k)`,`q:num`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_256; DIMINDEX_512; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_256; DIMINDEX_512] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 512 = 2 EXP 256 * 2 EXP 256`; MOD_MULT_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CBM_CHUNK512_BYTE = prove
 (`!t k v. v < 64
           ==> word_subword (p521_cbl_chunk t k:(512)word) (8 * v,8):byte =
               p521_cbl_chunk t (k + v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_SUBWORD_WORD o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_512] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB]);;

(* The CMTST test of one bit of a chunk byte. *)

let CBM_TST_CHUNK = prove
 (`!t k r. r < 8
           ==> (word_and (p521_cbl_chunk t k:byte) (word (2 EXP r)) = word 0 <=>
                ~ODD(t DIV 2 EXP (8 * k + r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_POW2; BIT_WORD_0;
              DIMINDEX_8] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD];
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = r` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[DIV_DIV; GSYM EXP_ADD]]);;

(* The same with the mask as a numeral 1, 2, 4, ..., 128. *)

let CBM_TST_CHUNK_NUMS =
  map (fun r -> CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                 (REWRITE_RULE[ARITH_RULE (mk_binop `(<):num->num->bool`
                                              (mk_small_numeral r) `8`)]
                   (SPEC (mk_small_numeral r)
                     (GEN `r:num` (SPEC_ALL CBM_TST_CHUNK)))))
      (0--7);;

(* The generic index function of x86 comb4 (own copy): the bits of a        *)
(* window, the top one the last.                                            *)

let p521_cbm_idxw = new_definition
 `p521_cbm_idxw (bs:bool list) =
    let t = LENGTH bs in
    let win = nsum (0..t-1) (\v. 2 EXP v * bitval(EL v bs)) in
    if EL (t - 1) bs then win MOD 2 EXP (t - 1)
    else (2 EXP (t - 1) - 1) - win MOD 2 EXP (t - 1)`;;

(* The index and top bit of column j, table m, from the bits of B (the      *)
(* tooth bits base m + 16 v + j, v = 0 .. teeth m - 1), as the code takes    *)
(* them (method of x86 comb4's C4_IDXR_TAC).                                 *)

let CBM_EXP_NORM_CONV =
  ONCE_DEPTH_CONV (fun t -> if is_binop `(EXP):num->num->num` t && lhand t = `2`
                       then RAND_CONV NUM_NORMALIZE_CONV t
                       else failwith "CBM_EXP_NORM_CONV");;

let cbm_idx_goal m base t =
  let bit v = Printf.sprintf "ODD(p521_comb_b n DIV 2 EXP (%d + j))" (base + 16 * v) in
  parse_term (Printf.sprintf
   "!n j. p521_cbm_idxw [%s] = p521_comb_idx n j %d /\\ (%s <=> p521_comb_top n j %d)"
   (String.concat "; " (map bit (0--(t-1)))) m (bit (t-1)) m);;

let CBM_IDX_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_cbm_idxw; p521_comb_idx; p521_comb_win; p521_comb_top;
              p521_comb_teeth; p521_comb_base; LENGTH] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC CBM_EXP_NORM_CONV THEN
  REWRITE_TAC[BITVAL_ODD];;

let CBM_IDX0 = prove(cbm_idx_goal 0 400 8, CBM_IDX_TAC);;
let CBM_IDX1 = prove(cbm_idx_goal 1 272 8, CBM_IDX_TAC);;
let CBM_IDX2 = prove(cbm_idx_goal 2 144 8, CBM_IDX_TAC);;
let CBM_IDX3 = prove(cbm_idx_goal 3 0 9, CBM_IDX_TAC);;

(* ========================================================================= *)
(* Main routine, segment MODN (pc + 0x28 .. pc + 0x128): the scalar mod      *)
(* n_521 in X6..X14. The 64 instructions are those of bignum_mod_n521_9      *)
(* (without its stores); the proof is that of BIGNUM_MOD_N521_9_CORRECT.      *)
(* ========================================================================= *)

let cbm_modn_goal =
 `!pc tables x n.
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) (p521_jscalarmulbase_alt_mc pc tables) /\
          read PC s = word(pc + 0x28) /\
          read X1 s = x /\
          bignum_from_memory (x,9) s = n)
     (\s. read PC s = word(pc + 0x128) /\
          bignum_of_wordlist
           [read X6 s; read X7 s; read X8 s; read X9 s; read X10 s;
            read X11 s; read X12 s; read X13 s; read X14 s] = n MOD n_521)
     (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9;
                 X10; X11; X12; X13; X14; X15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* The library proof is stated in the default (real) priority. *)

prioritize_real();;

let P521_CBM_MODN = prove
 (cbm_modn_goal,
  MAP_EVERY X_GEN_TAC [`pc:num`; `tables:num`; `x:int64`; `n:num`] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  BIGNUM_TERMRANGE_TAC `9` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 9)) s0` THEN

  (*** Initial quotient approximation ***)

  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (1--3) THEN
  SUBGOAL_THEN `n DIV 2 EXP 521 = val(n_8:int64) DIV 2 EXP 9` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q:int64 = word_add (word_ushr n_8 9) (word 1)` THEN
  SUBGOAL_THEN `val(n_8:int64) DIV 2 EXP 9 + 1 = val(q:int64)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR] THEN
    ASM_REWRITE_TAC[VAL_WORD_1; DIMINDEX_64] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPEC `n_8:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(q:int64) <= 2 EXP 55` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MP_TAC(SPEC `n_8:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Multiplication q * r_521 ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC
   [8; 13; 18; 23; 27; 29; 31; 33] (4--33) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[mullo_s8;sum_s27;sum_s29;sum_s31;sum_s33] =
    val(q:int64) * (2 EXP 521 - n_521)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 5)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH; ARITH];
      UNDISCH_TAC `val(q:int64) <= 2 EXP 55` THEN
      REWRITE_TAC[n_521] THEN ARITH_TAC;
      REWRITE_TAC[n_521; REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; DIMINDEX_64] THEN
      CONV_TAC MOD_DOWN_CONV THEN
      REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Initial reduction r = x - q * n_521, with 2^576 offset  ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC
   [35; 36; 38; 39; 41; 42; 44; 45; 47] (34--47) THEN
  SUBGOAL_THEN
   `&2 pow 576 * &(bitval carry_s47) +
    &(bignum_of_wordlist
       [sum_s35; sum_s36; sum_s38; sum_s39;
        sum_s41; sum_s42; sum_s44; sum_s45; sum_s47]):real =
    &2 pow 576 + (&n - &(val(q:int64)) * &n_521)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&(val(q:int64)) * &n_521:real =
      &2 pow 521 * &(val q) - &(val q * (2 EXP 521 - n_521))`
    SUBST1_TAC THENL
     [REWRITE_TAC[n_521; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (funpow 5 RAND_CONV) [SYM th])] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    SUBGOAL_THEN
     `&(val(word_or n_8 (word 18446744073709551104):int64)):real =
      (&2 pow 64 - &2 pow 9) + &(val n_8 MOD 2 EXP 9)`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[WORD_BITWISE_RULE
       `word_or a b = word_or b (word_and a (word_not b))`] THEN
      SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
       `word_and x (word_and y (word_not x)) = word 0`] THEN
      CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; EQ_ADD_LCANCEL] THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD];
      ALL_TAC] THEN
    EXPAND_TAC "n" THEN SUBST1_TAC(SYM(ASSUME
     `val(n_8:int64) DIV 2 EXP 9 + 1 = val(q:int64)`)) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD;
                n_521] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction (no stores here) ****)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC
   [50; 52; 54; 56; 59; 60; 61; 62; 63] (48--64) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  EXISTS_TAC `521` THEN
  EXISTS_TAC
   `if n < val(q:int64) * n_521
    then (&n - &(val q) * &n_521) + &n_521
    else &n - &(val q) * &n_521:real` THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[n_521] THEN ARITH_TAC;
    REWRITE_TAC[n_521] THEN ARITH_TAC;
    ALL_TAC;
    UNDISCH_THEN `val(n_8:int64) DIV 2 EXP 9 + 1 = val(q:int64)`
     (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `n DIV 2 EXP 521 = val(n_8:int64) DIV 2 EXP 9`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH
     `x - (q + &1) * n + n = x - q * n`] THEN
    SUBGOAL_THEN `n DIV 2 EXP 521 * n_521 <= n` MP_TAC THENL
     [REWRITE_TAC[n_521] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `n < 2 EXP (64 * 9)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; MOD_UNIQUE] THEN
    (CONJ_TAC THENL
      [REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[n_521] THEN ARITH_TAC;
       ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB] THEN
       REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INTEGER_RULE])] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `e:real = &2 pow 576 + x ==> x = e - &2 pow 576`)) THEN
  SUBGOAL_THEN `n < val(q:int64) * n_521 <=> ~carry_s47` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `576` THEN
    ASM_REWRITE_TAC[REAL_BITVAL_NOT; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ASM_REWRITE_TAC[COND_SWAP; bignum_of_wordlist] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
    REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES; n_521] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC]);;

prioritize_num();;

(* ========================================================================= *)
(* Main routine, segment FLIP (pc + 0x128 .. pc + 0x200): from x = n MOD     *)
(* n_521 in X6..X14, the flip mask X21 (all ones iff x is even), the odd     *)
(* K = p521_comb_kodd n, and B = K DIV 2 + 2^527 = p521_comb_b n stored as   *)
(* 80 bytes at X20 + 368.                                                    *)
(* ========================================================================= *)

(* B from K: the shift by one (extr) and the top bit 527 (orr #0x8000). *)

let CBM_HALF_B = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8:int64.
     bignum_of_wordlist [w0; w1; w2; w3; w4; w5; w6; w7; w8] < 2 EXP 521
     ==> bignum_of_wordlist
          [word_subword (word_join w1 w0:int128) (1,64);
           word_subword (word_join w2 w1:int128) (1,64);
           word_subword (word_join w3 w2:int128) (1,64);
           word_subword (word_join w4 w3:int128) (1,64);
           word_subword (word_join w5 w4:int128) (1,64);
           word_subword (word_join w6 w5:int128) (1,64);
           word_subword (word_join w7 w6:int128) (1,64);
           word_subword (word_join w8 w7:int128) (1,64);
           word_or (word_ushr w8 1) (word 32768); word 0] =
         bignum_of_wordlist [w0; w1; w2; w3; w4; w5; w6; w7; w8] DIV 2 +
         2 EXP 527`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(w8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 521 ==> x DIV 2 EXP 512 < 2 EXP 9`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr w8 1) (word 32768):int64) =
    val(word_ushr w8 1:int64) + 32768`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_0;
                  DIMINDEX_64] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[ARITH_RULE `32768 = 2 EXP 15`] THEN
      REWRITE_TAC[BIT_WORD_POW2; DIMINDEX_64] THEN
      ASM_CASES_TAC `i = 15` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BIT_VAL] THEN
      SUBGOAL_THEN `val(w8:int64) DIV 2 EXP 16 = 0` (fun th -> REWRITE_TAC[th; ODD]) THEN
      ASM_SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
      TRANS_TAC LTE_TRANS `2 EXP 9` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join w1 w0:int128) (1,64);
      word_subword (word_join w2 w1:int128) (1,64);
      word_subword (word_join w3 w2:int128) (1,64);
      word_subword (word_join w4 w3:int128) (1,64);
      word_subword (word_join w5 w4:int128) (1,64);
      word_subword (word_join w6 w5:int128) (1,64);
      word_subword (word_join w7 w6:int128) (1,64);
      word_subword (word_join w8 w7:int128) (1,64);
      word_ushr w8 1] =
    bignum_of_wordlist [w0; w1; w2; w3; w4; w5; w6; w7; w8] DIV 2`
  MP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(w0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  ARITH_TAC);;

let cbm_flip_goal =
 `!pc tables p n k0 k1 k2 k3 k4 k5 k6 k7 k8.
    bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] = n MOD n_521 /\
    nonoverlapping (word pc,0x5ac8) (word_add p (word 368),80)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) (p521_jscalarmulbase_alt_mc pc tables) /\
          read PC s = word(pc + 0x128) /\
          read X20 s = p /\
          read X6 s = k0 /\ read X7 s = k1 /\ read X8 s = k2 /\
          read X9 s = k3 /\ read X10 s = k4 /\ read X11 s = k5 /\
          read X12 s = k6 /\ read X13 s = k7 /\ read X14 s = k8)
     (\s. read PC s = word(pc + 0x200) /\
          read X20 s = p /\
          read X21 s = (if p521_comb_flip n then word 18446744073709551615
                        else word 0) /\
          read (memory :> bytes(word_add p (word 368),80)) s = p521_comb_b n)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add p (word 368),80)])`;;

let CBM_EVEN_LOW = prove
 (`!(k0:int64) t. val(word_and k0 (word 1)) = 0 <=>
                  EVEN(bignum_of_wordlist (CONS k0 t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH_EVEN] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; VAL_WORD_BITVAL; BIT_LSB; BITVAL_EQ_0] THEN
  REWRITE_TAC[NOT_ODD; ARITH_EQ]);;

let CBM_BYTES80 = prove
 (`!a s. read (memory :> bytes(a,80)) s = bignum_from_memory(a,10) s`,
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The subtraction n_521 - x (steps 1..28, the sbcs chain). *)

let CBM_NSUB_TAC =
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s5; sum_s10; sum_s15; sum_s20; sum_s22; sum_s24;
                        sum_s25; sum_s26; sum_s28] =
    n_521 - bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 9)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH; ARITH];
      REWRITE_TAC[n_521] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th ->
      if is_binop `(<):num->num->bool` (concl th) &&
         rand(concl th) = `n_521`
      then REWRITE_TAC[GSYM(MATCH_MP REAL_OF_NUM_SUB (MATCH_MP LT_IMP_LE th))]
      else NO_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; n_521] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    CONV_TAC(ONCE_DEPTH_CONV(WORD_VAL_CONV ORELSEC WORD_RED_CONV)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

let P521_CBM_FLIP = prove
 (cbm_flip_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] < n_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC; ALL_TAC] THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC
   [5;10;15;20;22;24;25;26;28] (1--28) THEN
  CBM_NSUB_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (29--54) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CBM_BYTES80] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SPECL [`k0:int64`; `[k1; k2; k3; k4; k5; k6; k7; k8]:int64 list`]
                    CBM_EVEN_LOW] THEN
  ASM_REWRITE_TAC[GSYM p521_comb_flip; COND_SWAP] THEN
  REWRITE_TAC[p521_comb_b; p521_comb_kodd; GSYM p521_comb_flip] THEN
  ASM_CASES_TAC `p521_comb_flip n` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`sum_s5:int64`; `sum_s10:int64`; `sum_s15:int64`;
                  `sum_s20:int64`; `sum_s22:int64`; `sum_s24:int64`;
                  `sum_s25:int64`; `sum_s26:int64`; `sum_s28:int64`] CBM_HALF_B);
    MP_TAC(SPECL [`k0:int64`; `k1:int64`; `k2:int64`; `k3:int64`; `k4:int64`;
                  `k5:int64`; `k6:int64`; `k7:int64`; `k8:int64`] CBM_HALF_B)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [UNDISCH_TAC `bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] < n_521` THEN
     ASM_REWRITE_TAC[n_521] THEN ARITH_TAC;
     DISCH_THEN SUBST1_TAC THEN REFL_TAC]));;

(* ========================================================================= *)
(* Main routine, RECODE: the lane simplification used while stepping (the    *)
(* TBL lanes are bytes of B, the CMTST lanes test single bits of B).          *)
(* ========================================================================= *)

let CBM_CHUNK_BYTE = prove
 (`!t k v. 8 * v + 8 <= dimindex(:N)
           ==> word_subword (p521_cbl_chunk t k:N word) (8 * v,8):byte =
               p521_cbl_chunk t (k + v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_SUBWORD_WORD o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB]);;

(* word_subword (p521_cbl_chunk t k:N word) (8 v,8):byte, numerals, to     *)
(* p521_cbl_chunk t (k + v).                                                 *)

let CBM_CHUNK_BYTE_CONV =
  let dimarith_conv = DEPTH_CONV(!word_SIZE_CONV ORELSEC NUM_RED_CONV) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_subword",_),
                (Comb(Comb(Const("p521_cbl_chunk",_),t),k) as ch)),
           Comb(Comb(Const(",",_),pos),len))
        when is_numeral pos && is_numeral len && is_numeral k &&
             dest_small_numeral len = 8 && type_of tm = `:byte` ->
        let p = dest_small_numeral pos in
        if p mod 8 <> 0 then failwith "CBM_CHUNK_BYTE_CONV" else
        let nn = hd(snd(dest_type(type_of ch))) in
        let th0 = SPECL [t; k; mk_small_numeral(p / 8)]
                    (INST_TYPE [nn,`:N`] CBM_CHUNK_BYTE) in
        let th1 = MP th0 (EQT_ELIM(dimarith_conv(lhand(concl th0)))) in
        let th2 = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THENC
                            RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th1 in
        if lhs(concl th2) = tm then th2 else failwith "CBM_CHUNK_BYTE_CONV"
    | _ -> failwith "CBM_CHUNK_BYTE_CONV";;

(* The CMTST bit test of a chunk byte (CBM_TST_CHUNK_NUMS), the exponent     *)
(* normalized.                                                               *)

let CBM_EXPARG_CONV =
  ONCE_DEPTH_CONV
   (fun t -> if is_binop `(EXP):num->num->num` t && lhand t = `2`
             then RAND_CONV NUM_REDUCE_CONV t
             else failwith "CBM_EXPARG_CONV");;

let CBM_TST_CONV =
  let rths = map (fun th -> GEN_ALL(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                                      (SPEC_ALL th))) CBM_TST_CHUNK_NUMS in
  let rconv = GEN_REWRITE_CONV I rths in
  fun tm ->
    match tm with
      Comb(Comb(Const("=",_),Comb(Comb(Const("word_and",_),
             Comb(Comb(Const("p521_cbl_chunk",_),_),k)),_)),_)
        when is_numeral k ->
        CONV_RULE(RAND_CONV CBM_EXPARG_CONV) (rconv tm)
    | _ -> failwith "CBM_TST_CONV";;

(* While stepping: only the lane extraction and the chunk bytes (the bit     *)
(* tests are left as they are; converted at the end, as the simulator would  *)
(* otherwise evaluate the powers 2 EXP e of the bit positions).              *)

let CBM_LANE_CONV =
  TOP_DEPTH_CONV(WORD_SIMPLE_SUBWORD_CONV ORELSEC CBM_CHUNK_BYTE_CONV);;

let CBM_LANE_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Const(nm,_)),_) ->
            String.length nm >= 2 && String.sub nm 0 1 = "Q"
        | _ -> false)
    then CONV_RULE(RAND_CONV CBM_LANE_CONV) th else th);;

(* ------------------------------------------------------------------------- *)
(* The lane values at the end. A stored index lane is a byte expression in   *)
(* the tooth bits ODD(p521_comb_b n DIV 2 EXP e) of its column; it is proved *)
(* equal (val) to p521_cbm_idxw of the bits by a generic lemma (all bit      *)
(* values), one per expression shape, instantiated per lane.                 *)
(* ------------------------------------------------------------------------- *)

(* At the end: a lane of a stored vector, pushed through the 128-bit       *)
(* bitwise operations, constants reduced, bit tests converted.             *)

let CBM_SUBWORD_NOT_CONV =
  let pth = PART_MATCH (lhand o rand) WORD_SUBWORD_NOT
  and dimarith_conv = DEPTH_CONV(!word_SIZE_CONV ORELSEC NUM_RED_CONV) in
  fun tm -> let th = pth tm in
            MP th (EQT_ELIM(dimarith_conv(lhand(concl th))));;

let CBM_LANE_FINAL_CONV =
  TOP_DEPTH_CONV
   (GEN_REWRITE_CONV I [WORD_SUBWORD_AND; WORD_SUBWORD_XOR; WORD_SUBWORD_OR] ORELSEC
    CBM_SUBWORD_NOT_CONV ORELSEC WORD_SIMPLE_SUBWORD_CONV ORELSEC
    CBM_CHUNK_BYTE_CONV ORELSEC CBM_TST_CONV ORELSEC WORD_RED_CONV) THENC
  REWRITE_CONV[NOT_CLAUSES];;

let cbm_atoms tm =
  let isat t =
    match t with
      Comb(Const("ODD",_),Comb(Comb(Const("DIV",_),_),
                               Comb(Comb(Const("EXP",_),_),e))) -> is_numeral e
    | _ -> false in
  let ex t = dest_numeral(rand(rand(rand t))) in
  sort (fun a b -> ex a </ ex b) (setify (find_terms isat tm));;

let cbm_bvars k = map (fun i -> mk_var("b"^string_of_int i,`:bool`)) (0--(k-1));;

(* The generic lemma |- !b0 .. b(k-1). val G = p521_cbm_idxw [b0; ...]. *)

let CBM_LANE_GENERIC_PROVE g bs =
  let tm = list_mk_forall
    (bs, mk_eq(mk_comb(`val:byte->num`,g),
               mk_comb(`p521_cbm_idxw`,mk_list(bs,`:bool`)))) in
  prove(tm,
    REWRITE_TAC[p521_cbm_idxw; LENGTH] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC bs THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV);;

let cbm_generic_cache = ref ([]:(term * thm) list);;

(* |- val L = p521_cbm_idxw [atoms of L], via the cache. *)

let CBM_LANE_IDXW_RULE l =
  let ats = cbm_atoms l in
  let bs = cbm_bvars (length ats) in
  let g = subst (zip bs ats) l in
  let gth =
    try assoc g !cbm_generic_cache with Failure _ ->
      let th = CBM_LANE_GENERIC_PROVE g bs in
      (cbm_generic_cache := (g,th) :: !cbm_generic_cache; th) in
  SPECL ats gth;;

let CBM_IDX_THMS = [CBM_IDX0; CBM_IDX1; CBM_IDX2; CBM_IDX3];;

let cbm_idx_spec m j =
  CONV_RULE CBM_EXPARG_CONV
   (SPECL [`n:num`; mk_small_numeral j] (el m CBM_IDX_THMS));;

(* Goal val L = p521_comb_idx n j m (j, m numerals). *)

let CBM_IDX_LANE_TAC : tactic = fun (asl,w) ->
  let l = rand(lhs w) in
  let jt,mt = (fun t -> rand(rator t),rand t) (rhs w) in
  let m = dest_small_numeral mt and j = dest_small_numeral jt in
  let lth = CBM_LANE_IDXW_RULE l in
  ACCEPT_TAC (TRANS lth (CONJUNCT1(cbm_idx_spec m j))) (asl,w);;

let CBM_MASK_LANE0 = prove
 (`!b. word_xor (word 0) (word_neg(word(bitval b))):byte =
       (if b then word 255 else word 0)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CBM_MASK_LANE1 = prove
 (`!b. word_xor (word 255) (word_neg(word(bitval b))):byte =
       (if ~b then word 255 else word 0)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* Goal word_xor (word k) T = (if p521_comb_neg n j m then ...) *)

let CBM_MASK_LANE_TAC : tactic = fun (asl,w) ->
  let c = rand(rator(rator(rand w))) in
  let jt,mt = rand(rator c),rand c in
  let m = dest_small_numeral mt and j = dest_small_numeral jt in
  (REWRITE_TAC[p521_comb_neg] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN
   REWRITE_TAC[GSYM(CONJUNCT2(cbm_idx_spec m j))] THEN
   REWRITE_TAC[CBM_MASK_LANE0; CBM_MASK_LANE1]) (asl,w);;

(* ========================================================================= *)
(* Main routine, segment RECODE (pc + 0x200 .. pc + 0x47c): from B =         *)
(* p521_comb_b n (80 bytes at p + 368) and the three 16-byte constants of    *)
(* the table header, the index bytes iv_m (at p + 240 + 16 m) and the mask   *)
(* bytes mv_m (at p + 304 + 16 m) of the four tables m = 0..3: lane c of     *)
(* iv_m is p521_comb_idx n (15 - c) m, lane c of mv_m is 255 or 0 by         *)
(* p521_comb_neg n (15 - c) m. Also x22 = tables (the adrp + add).           *)
(* ========================================================================= *)

let cbm_recode_lanes =
  let lane_idx m c =
    Printf.sprintf "val(word_subword iv%d (%d,8):byte) = p521_comb_idx n %d %d"
      m (8 * c) (15 - c) m
  and lane_msk m c =
    Printf.sprintf
      "word_subword mv%d (%d,8):byte = (if p521_comb_neg n %d %d then word 255 else word 0)"
      m (8 * c) (15 - c) m in
  flat (map (fun m -> map (lane_idx m) (0--15) @ map (lane_msk m) (0--15)) (0--3));;

let cbm_recode_reads =
  map (fun m -> Printf.sprintf
         "read (memory :> bytes128 (word_add p (word %d))) s = iv%d" (240 + 16 * m) m)
      (0--3) @
  map (fun m -> Printf.sprintf
         "read (memory :> bytes128 (word_add p (word %d))) s = mv%d" (304 + 16 * m) m)
      (0--3);;

let cbm_recode_goal = parse_term ("
 !pc tables p n.
    adrp_within_bounds (word tables) (word(pc + 0x210)) /\\
    nonoverlapping (word pc,0x5ac8) (word_add p (word 240),128)
    ==> ensures arm
     (\\s. aligned_bytes_loaded s (word pc) (p521_jscalarmulbase_alt_mc pc tables) /\\
          read PC s = word(pc + 0x200) /\\
          read X20 s = p /\\
          read (memory :> bytes(word_add p (word 368),80)) s = p521_comb_b n /\\
          read (memory :> bytes128(word_add (word tables) (word 480))) s =
            word 1339694357956450625037223892267057280 /\\
          read (memory :> bytes128(word_add (word tables) (word 496))) s =
            word 72340172838076673 /\\
          read (memory :> bytes128(word_add (word tables) (word 512))) s =
            word 340282366920938463463374607431768211200)
     (\\s. read PC s = word(pc + 0x47c) /\\
          read X20 s = p /\\ read X22 s = word tables /\\
          ?iv0 iv1 iv2 iv3 mv0 mv1 mv2 mv3.
            " ^ String.concat " /\\\n            " (cbm_recode_reads @ cbm_recode_lanes) ^ ")
     (MAYCHANGE [PC; X9; X10; X22] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21;
                 Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
      MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add p (word 240),128)])");;

(* The 16-byte reads of B (P521_CBL_READ_CHUNK) for the q loads. *)

let CBM_CHUNKS_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = `p521_comb_b n` then
      MAP_EVERY (fun k ->
        let bth = ARITH_RULE(mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k) `16`) `80`) in
        ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                    (MATCH_MP P521_CBL_READ_CHUNK (CONJ th bth))))
      [0;16;32;48;64]
    else NO_TAC);;

(* Each lane conjunct, after the stored values are substituted. *)

let CBM_RECODE_LANE_TAC : tactic = fun (asl,w as gl) ->
  if is_eq w && is_comb(lhs w) &&
     (match lhs w with Comb(Const("val",_),_) -> true | _ -> false)
  then (CONV_TAC(LAND_CONV(RAND_CONV CBM_LANE_FINAL_CONV)) THEN
        CBM_IDX_LANE_TAC) gl
  else (CONV_TAC(LAND_CONV CBM_LANE_FINAL_CONV) THEN CBM_MASK_LANE_TAC) gl;;

let P521_CBM_RECODE = prove
 (cbm_recode_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  CBM_CHUNKS_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (1--6) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  MAP_EVERY (fun i -> ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC [i] THEN
                      CBM_LANE_TAC) (7--159) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun k -> EXISTS_TAC (subst [mk_small_numeral k,`k:num`]
      `read (memory :> bytes128 (word_add p (word k))) s159`))
   [240; 256; 272; 288; 304; 320; 336; 352] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CBM_RECODE_LANE_TAC);;

(* ========================================================================= *)
(* Main routine, segments TOSAT_X / TOSAT_N / TOSAT_Z: the three output      *)
(* R-forms (at X20, X20 + 80, X20 + 160) to 9-word normal form mod p_521 (at *)
(* X19, X19 + 72, X19 + 144); y is halved and negated by the flip mask X21   *)
(* (the method of the kP proof, own copies).                                 *)
(* ========================================================================= *)

(* Steps 1--30: the packing into 9 words, = p521_hyb_val r exactly. *)

let CBM_PACK_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    MATCH_MP CBM_RFORM_BYTES64) THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC
   [15;17;19;21;23;25;27;29;30] (1--30) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23; sum_s25;
                        sum_s27; sum_s29; sum_s30] = p521_hyb_val r`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBM_CARRIED_EXPAND] o
                check (fun th -> concl th = `p521_hyb_carried r`)) THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 9)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH; ARITH];
      REWRITE_TAC[CBM_VAL_EXPAND] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; CBM_VAL_EXPAND; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CBM_SHIFTS_TAC `r:num` THEN REWRITE_TAC[CBM_USHR3] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

(* Steps 31--51: the reduction mod p_521 of the 9 words. Leaves h and l    *)
(* abbreviated, with h < p_521, l <= p_521, p521_hyb_val r = 2^521 h + l.   *)

let CBM_REDUCE_TAC =
  SUBGOAL_THEN
   `val(word_ushr (sum_s30:int64) 9) < 2 EXP 55 /\
    2 EXP 512 * val(word_and (sum_s30:int64) (word 511)) +
    bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23;
                        sum_s25; sum_s27; sum_s29] < 2 EXP 521 /\
    p521_hyb_val r =
    2 EXP 521 * val(word_ushr (sum_s30:int64) 9) +
    (2 EXP 512 * val(word_and (sum_s30:int64) (word 511)) +
     bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23;
                         sum_s25; sum_s27; sum_s29])`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = `p521_hyb_val r`)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1); BIGNUM_OF_WORDLIST_SING] THEN
    REWRITE_TAC[VAL_WORD_USHR; ARITH_RULE `511 = 2 EXP 9 - 1`;
                VAL_WORD_AND_MASK_WORD] THEN
    MP_TAC(SPEC `sum_s30:int64` VAL_BOUND_64) THEN
    MP_TAC(SPECL [`[sum_s15; sum_s17; sum_s19; sum_s21; sum_s23; sum_s25;
                   sum_s27; sum_s29]:int64 list`; `8`] BIGNUM_OF_WORDLIST_BOUND) THEN
    REWRITE_TAC[LENGTH; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (34--42) (31--42) THEN
  SUBGOAL_THEN
   `&(val (word_or (sum_s30:int64) (word 18446744073709551104))):real =
    (&2 pow 64 - &2 pow 9) + &(val(word_and sum_s30 (word 511):int64))`
  SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s42 <=>
    p_521 <= val(word_ushr (sum_s30:int64) 9) +
             (2 EXP 512 * val(word_and (sum_s30:int64) (word 511)) +
              bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23;
                                  sum_s25; sum_s27; sum_s29])`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `576` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_521] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h = val(word_ushr (sum_s30:int64) 9)` THEN
  ABBREV_TAC `l = 2 EXP 512 * val(word_and (sum_s30:int64) (word 511)) +
                  bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23;
                                      sum_s25; sum_s27; sum_s29]` THEN
  SUBGOAL_THEN `h < p_521 /\ l <= p_521` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `h < 2 EXP 55` THEN UNDISCH_TAC `l < 2 EXP 521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (43--51) (43--51);;

(* The value of the 9 reduced words (sum_s43 .. sum_s50, word_and sum_s51  *)
(* 511) is p521_hyb_val r MOD p_521; pops the accumulators.                 *)

let CBM_REDUCED_TAC =
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s43; sum_s44; sum_s45; sum_s46; sum_s47; sum_s48; sum_s49; sum_s50;
      word_and sum_s51 (word 511)] = p521_hyb_val r MOD p_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(2 EXP 521 * h + l) MOD p_521 = (h + l) MOD p_521`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
       `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
      REWRITE_TAC[CONG; p_521] THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`521`;
      `if h + l < p_521 then &h + &l:real else (&h + &l) - &p_521`] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[GSYM NOT_LT] THEN ABBREV_TAC `bb <=> h + l < p_521` THEN
      MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_521] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
      REWRITE_TAC[REAL_OF_NUM_MOD] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ASM_SIMP_TAC[MOD_CASES; ARITH_RULE
       `h < p /\ l <= p ==> h + l < 2 * p`] THEN
      SIMP_TAC[REAL_OF_NUM_CLAUSES; REAL_OF_NUM_SUB; COND_SWAP; GSYM NOT_LE] THEN
      MESON_TAC[]];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

(* The x and z blocks (pc + 0x49c, pc + 0x6e0): input R-form at INP, output *)
(* at OUTP (strings).                                                       *)

let cbm_tosat_goal a b inp outp = parse_term (
 "!pc tables p res r.
   p521_hyb_carried r /\\
   nonoverlapping (word pc,0x5ac8) (" ^ outp ^ ",72)
   ==> ensures arm
        (\\s. aligned_bytes_loaded s (word pc)
               (p521_jscalarmulbase_alt_mc pc tables) /\\
             read PC s = word(pc + " ^ a ^ ") /\\
             read X20 s = p /\\ read X19 s = res /\\
             read (memory :> bytes(" ^ inp ^ ",80)) s = r)
        (\\s. read PC s = word(pc + " ^ b ^ ") /\\
             read X20 s = p /\\ read X19 s = res /\\
             read (memory :> bytes(" ^ outp ^ ",72)) s = p521_hyb_val r MOD p_521)
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17; X22] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(" ^ outp ^ ",72)])");;

let CBM_TOSAT_TAC =
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CBM_PACK_TAC THEN CBM_REDUCE_TAC THEN
  CBM_REDUCED_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (52--57) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let P521_CBM_TOSAT_X = prove
 (cbm_tosat_goal "0x49c" "0x580" "p" "res", CBM_TOSAT_TAC);;

let P521_CBM_TOSAT_Z = prove
 (cbm_tosat_goal "0x6e0" "0x7c4" "word_add p (word 160)" "word_add res (word 144)",
  CBM_TOSAT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final result: from the cb_main output (p521_cb_res) and the three    *)
(* reductions (X, Z mod p; N mod p halved and conditionally negated) to     *)
(* represents_p521 of the group power.                                      *)
(* ------------------------------------------------------------------------- *)

(* The y coordinate written by the N block: the half H of N (rotated right *)
(* by one bit), negated unless the flip flag is set.                        *)

let p521_cbm_yfin = new_definition
 `p521_cbm_yfin f N =
    let H = N DIV 2 + N MOD 2 * 2 EXP 520 in
    if f then H else if H = 0 then 0 else p_521 - H`;;

let P521_CBM_HALF_ROT = prove
 (`!N. N < p_521
       ==> p521_comb_half (&N) = &(N DIV 2 + N MOD 2 * 2 EXP 520)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&N:int` P521_COMB_HALF_CONG) THEN
  SPEC_TAC(`p521_comb_half (&N)`,`a:int`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `N DIV 2 + N MOD 2 * 2 EXP 520 < p_521 /\
                2 * (N DIV 2 + N MOD 2 * 2 EXP 520) = N + N MOD 2 * p_521`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `2`] DIVISION) THEN
    MP_TAC(SPECL [`N:num`; `2`] MOD_LT_EQ) THEN
    UNDISCH_TAC `N < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `H = N DIV 2 + N MOD 2 * 2 EXP 520` THEN
  ABBREV_TAC `k = N MOD 2` THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_521:int` THEN CONJ_TAC THENL
   [UNDISCH_TAC `&0:int <= a` THEN UNDISCH_TAC `a:int < &p_521` THEN
    UNDISCH_TAC `H < p_521` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
  REWRITE_TAC[P521_COMB_TWO_NZ] THEN
  UNDISCH_TAC `(&2 * (a:int) == &N) (mod &p_521)` THEN
  UNDISCH_TAC `2 * H = N + k * p_521` THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SPEC_TAC(`&H:int`,`hh:int`) THEN SPEC_TAC(`&N:int`,`nn:int`) THEN
  SPEC_TAC(`&k:int`,`kk:int`) THEN SPEC_TAC(`&p_521:int`,`pp:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P521_CBM_FINAL = prove
 (`!n x nn z.
     p521_cb_res n = (p521_cb_fe x,p521_cb_fe nn,p521_cb_fe z)
     ==> represents_p521 (group_pow p521_group G_521 n)
          (p521_hyb_val x MOD p_521,
           p521_cbm_yfin (p521_comb_flip n) (p521_hyb_val nn MOD p_521),
           p521_hyb_val z MOD p_521)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?xS nS fS l0 l1. p521_comb_st n 14 = (xS,nS,fS,l0,l1)`
   STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(p521_comb_st n 14)`; `FST(SND(p521_comb_st n 14))`;
      `FST(SND(SND(p521_comb_st n 14)))`;
      `FST(SND(SND(SND(p521_comb_st n 14))))`;
      `SND(SND(SND(SND(p521_comb_st n 14))))`] THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p521_cb_res] THEN
  CONV_TAC(LAND_CONV(LAND_CONV(TOP_DEPTH_CONV let_CONV))) THEN
  REWRITE_TAC[p521_cb_fe; INT_OF_NUM_REM] THEN
  MAP_EVERY ABBREV_TAC
   [`X = p521_hyb_val x MOD p_521`; `N = p521_hyb_val nn MOD p_521`;
    `Z = p521_hyb_val z MOD p_521`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `N < p_521` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[MOD_LT_EQ; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` P521_CBM_HALF_ROT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`;
                `X:num`; `N:num`; `Z:num`; `N DIV 2 + N MOD 2 * 2 EXP 520`]
               P521_COMB_RESULT_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[represents_p521; p521_cbm_yfin] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT]);;

(* ========================================================================= *)
(* Main routine, segment TOSAT_N (pc + 0x580 .. pc + 0x6e0): the N R-form at *)
(* X20 + 80 to N = its value mod p_521, then H = N DIV 2 + N MOD 2 * 2^520   *)
(* (the halving rotation: extr / lsr / bfi) and the conditional negation     *)
(* (p_521 - H unless H = 0 or the flip mask X21 is set), stored at X19 + 72. *)
(* The value is p521_cbm_yfin f N.                                           *)
(* ========================================================================= *)

let CBM_BYTES72 = prove
 (`!a s. read (memory :> bytes(a,72)) s = bignum_from_memory(a,9) s`,
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV);;

let CBM_BIGNUM_MOD2 = prove
 (`!(h:int64) t. bignum_of_wordlist (CONS h t) MOD 2 = val h MOD 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  SUBGOAL_THEN `val(h:int64) + 2 EXP 64 * bignum_of_wordlist t =
                (2 EXP 63 * bignum_of_wordlist t) * 2 + val h` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(a * b) * 2 = (2 * a) * b`; GSYM(CONJUNCT2 EXP)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let CBM_SHL8_SMALL = prove
 (`!x. x < 2 ==> (2 EXP 8 * x) MOD 2 EXP 64 = 256 * x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`] THEN
  MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `x < 2` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The halving rotation of a 9-word N < 2^521 whose top word is masked by   *)
(* 511 (as after the reduction): the top word is word_insert (lsr) (8,1).    *)

let CBM_ROT9 = prove
 (`!n0 n1 n2 n3 n4 n5 n6 n7 m:int64.
     bignum_of_wordlist
      [word_subword (word_join n1 n0:int128) (1,64);
       word_subword (word_join n2 n1:int128) (1,64);
       word_subword (word_join n3 n2:int128) (1,64);
       word_subword (word_join n4 n3:int128) (1,64);
       word_subword (word_join n5 n4:int128) (1,64);
       word_subword (word_join n6 n5:int128) (1,64);
       word_subword (word_join n7 n6:int128) (1,64);
       word_subword (word_join (word_and m (word 511)) n7:int128) (1,64);
       word_insert (word_ushr (word_and m (word 511)) 1) (8,1) n0] =
     bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; word_and m (word 511)]
     DIV 2 +
     (bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; word_and m (word 511)]
      MOD 2) * 2 EXP 520`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `word_insert (word_ushr (word_and m (word 511)) 1) (8,1) (n0:int64):int64 =
    word_or (word_ushr (word_and m (word 511)) 1)
            (word_shl (word_and n0 (word 1)) 8)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr (word_and m (word 511)) 1)
                (word_shl (word_and n0 (word 1)) 8):int64) =
    val(word_ushr (word_and m (word 511)) 1:int64) + 256 * val (n0:int64) MOD 2`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
    ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD_SHL; WORD_AND_1_BITVAL; VAL_WORD_BITVAL; DIMINDEX_64] THEN
    REWRITE_TAC[BIT_LSB; BITVAL_ODD] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CBM_SHL8_SMALL THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join n1 n0:int128) (1,64);
      word_subword (word_join n2 n1:int128) (1,64);
      word_subword (word_join n3 n2:int128) (1,64);
      word_subword (word_join n4 n3:int128) (1,64);
      word_subword (word_join n5 n4:int128) (1,64);
      word_subword (word_join n6 n5:int128) (1,64);
      word_subword (word_join n7 n6:int128) (1,64);
      word_subword (word_join (word_and m (word 511)) n7:int128) (1,64);
      word_ushr (word_and m (word 511)) 1] =
    bignum_of_wordlist [n0; n1; n2; n3; n4; n5; n6; n7; word_and m (word 511)]
    DIV 2`
  MP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(n0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[CBM_BIGNUM_MOD2] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* The zero test of the halved value (the orr tree of the code). *)

let CBM_OR9_EQ0 = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 h8:int64.
     word_or (word_or (word_or (word_or h0 h1) (word_or h2 h3)) h8)
             (word_or (word_or h4 h5) (word_or h6 h7)) = word 0 <=>
     bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] = 0`,
  REWRITE_TAC[WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL; CONJ_ACI]);;

let CBM_XOR511 = prove
 (`!x:int64. val x < 512 ==> val(word_xor x (word 511)) + val x = 511`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_xor x (word 511):int64 = word_and (word_not x) (word 511)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_NOT;
                DIMINDEX_64] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; GSYM WORD_OF_BITS_MASK;
                BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_64] THEN
    ASM_CASES_TAC `i < 9` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_VAL] THEN
    SUBGOAL_THEN `val(x:int64) DIV 2 EXP i = 0` (fun th -> REWRITE_TAC[th; ODD]) THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    TRANS_TAC LTE_TRANS `512` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `2 EXP 9` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
  REWRITE_TAC[VAL_WORD_NOT; DIMINDEX_64] THEN
  UNDISCH_TAC `val(x:int64) < 512` THEN SPEC_TAC(`val(x:int64)`,`k:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `18446744073709551615 - k = 512 * 36028797018963967 + (511 - k)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `k < 512 ==> 511 - k < 512`] THEN
  ASM_ARITH_TAC);;

(* The conditional negation, mask word c, top word masked by 511. *)

let CBM_XOR_MASK9 = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 h8:int64 c.
     bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] < 2 EXP 521
     ==> bignum_of_wordlist
          [word_xor h0 (if c then word 18446744073709551615 else word 0);
           word_xor h1 (if c then word 18446744073709551615 else word 0);
           word_xor h2 (if c then word 18446744073709551615 else word 0);
           word_xor h3 (if c then word 18446744073709551615 else word 0);
           word_xor h4 (if c then word 18446744073709551615 else word 0);
           word_xor h5 (if c then word 18446744073709551615 else word 0);
           word_xor h6 (if c then word 18446744073709551615 else word 0);
           word_xor h7 (if c then word 18446744073709551615 else word 0);
           word_xor h8 (word_and (if c then word 18446744073709551615
                                  else word 0) (word 511))] =
         if c then 2 EXP 521 - 1 -
                   bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8]
         else bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(h8:int64) < 512` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 521 ==> x DIV 2 EXP 512 < 2 EXP 9`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_XOR_0] THEN
  REWRITE_TAC[WORD_BLAST
   `word_xor (x:int64) (word 18446744073709551615) = word_not x`] THEN
  MP_TAC(SPEC `h8:int64` CBM_XOR511) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a + b = c /\ b <= c ==> a = c - b`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] < 2 EXP 521` THEN
    ARITH_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_NOT; DIMINDEX_64] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64))
   [`h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`; `h5:int64`;
    `h6:int64`; `h7:int64`] THEN
  UNDISCH_TAC `val(word_xor h8 (word 511):int64) + val(h8:int64) = 511` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The N block: input R-form at p + 80 (carried), output at res + 72. *)

let cbm_tosatn_goal =
 `!pc tables p res r f.
    p521_hyb_carried r /\
    nonoverlapping (word pc,0x5ac8) (word_add res (word 72),72)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p521_jscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x580) /\
              read X20 s = p /\ read X19 s = res /\
              read X21 s = (if f then word 18446744073709551615 else word 0) /\
              read (memory :> bytes(word_add p (word 80),80)) s = r)
         (\s. read PC s = word(pc + 0x6e0) /\
              read X20 s = p /\ read X19 s = res /\
              read (memory :> bytes(word_add res (word 72),72)) s =
              p521_cbm_yfin f (p521_hyb_val r MOD p_521))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16; X17; X22] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(word_add res (word 72),72)])`;;

let CBM_MASK_EQ = prove
 (`!b f. word_and (if b then word 0 else word 18446744073709551615)
                  (word_not (if f then word 18446744073709551615 else word 0)):int64 =
         if ~b /\ ~f then word 18446744073709551615 else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`b:bool`; `f:bool`] THEN
  REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let CBM_HALF_LT = prove
 (`!N. N < p_521 ==> N DIV 2 + N MOD 2 * 2 EXP 520 < 2 EXP 521`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `2`] DIVISION) THEN
  MP_TAC(SPECL [`N:num`; `2`] MOD_LT_EQ) THEN
  UNDISCH_TAC `N < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC);;

let P521_CBM_TOSAT_N = prove
 (cbm_tosatn_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CBM_PACK_TAC THEN CBM_REDUCE_TAC THEN
  CBM_REDUCED_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `p521_hyb_val r = 2 EXP 521 * h + l`)) THEN
  ABBREV_TAC `N = p521_hyb_val r MOD p_521` THEN
  SUBGOAL_THEN `N < p_521` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[MOD_LT_EQ; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (52--88) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CBM_BYTES72] THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; CBM_OR9_EQ0; CBM_MASK_EQ] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) CBM_XOR_MASK9 (lhand w))) THEN
  REWRITE_TAC[CBM_ROT9] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CBM_HALF_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_cbm_yfin] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `f:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `N DIV 2 + N MOD 2 * 2 EXP 520 = 0` THEN
  ASM_REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* Main routine: the looked-up entries. The lookup's outputs (p521_cbl_x /   *)
(* p521_cbl_y of the actual planes at the recoded index and mask bytes) are  *)
(* carried R-forms of the comb table entries p521_comb_ent_x / _y.           *)
(* ========================================================================= *)

let P521_CBM_COMB_TAB_EQ = prove
 (`p521_cbl_comb_tab = p521_comb_tab`,
  REWRITE_TAC[p521_cbl_comb_tab; p521_comb_tab]);;

let P521_CBM_IDX_LT_CBL_N = prove
 (`!n j m. m < 4 ==> p521_comb_idx n j m < p521_cbl_n m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `m:num`] P521_COMB_IDX_BOUND) THEN
  REWRITE_TAC[p521_comb_teeth; p521_cbl_n] THEN
  ASM_CASES_TAC `m = 3` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_CBM_TAB_EL = prove
 (`!n j m. m < 4
           ==> FST(EL (128 * m + p521_comb_idx n j m) p521_comb_tab) < p_521 /\
               SND(EL (128 * m + p521_comb_idx n j m) p521_comb_tab) < p_521 /\
               ~(SND(EL (128 * m + p521_comb_idx n j m) p521_comb_tab) = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `128 * m + p521_comb_idx n j m` P521_COMB_TAB_EL_REDUCED) THEN
  ASM_SIMP_TAC[P521_COMB_IDX_LT]);;

let P521_CBM_ENTRY_X = prove
 (`!n j m. m < 4
           ==> p521_hyb_carried
                (p521_cbl_x (num_of_bytelist p521_cbl_rodata) m
                   (p521_comb_idx n j m)) /\
               p521_cb_fe
                (p521_cbl_x (num_of_bytelist p521_cbl_rodata) m
                   (p521_comb_idx n j m)) =
               &(p521_comb_ent_x n j m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `p521_comb_idx n j m`] P521_CBL_RODATA_HYB) THEN
  ASM_SIMP_TAC[P521_CBM_IDX_LT_CBL_N] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p521_cb_fe; p521_comb_ent_x; P521_CBM_COMB_TAB_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_SIMP_TAC[P521_CBM_TAB_EL]);;

let P521_CBM_ENTRY_Y = prove
 (`!n j m. m < 4
           ==> p521_hyb_carried
                (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m
                   (p521_comb_idx n j m)
                   (if p521_comb_neg n j m then word 255 else word 0)) /\
               p521_cb_fe
                (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m
                   (p521_comb_idx n j m)
                   (if p521_comb_neg n j m then word 255 else word 0)) =
               &(p521_comb_ent_y n j m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `p521_comb_idx n j m`] P521_CBL_RODATA_HYB) THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `m:num`] P521_CBM_TAB_EL) THEN
  ASM_SIMP_TAC[P521_CBM_IDX_LT_CBL_N] THEN
  REWRITE_TAC[P521_CBM_COMB_TAB_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cb_fe; p521_comb_ent_y] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p_521]) THEN REWRITE_TAC[p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* One looked-up entry pair (72-byte lookup facts at a and b, lane facts of *)
(* the index and mask bytes) as read by cb_main (80-byte R-forms).          *)

let P521_CBM_ENTRY80 = prove
 (`!s a b n j m (iv:byte) (mv:byte).
     m < 4 /\
     read (memory :> bytes(a,72)) s =
       p521_cbl_x (num_of_bytelist p521_cbl_rodata) m (val iv) /\
     read (memory :> bytes(b,72)) s =
       p521_cbl_y (num_of_bytelist p521_cbl_rodata) m (val iv) mv /\
     val iv = p521_comb_idx n j m /\
     mv = (if p521_comb_neg n j m then word 255 else word 0)
     ==> p521_hyb_carried (read (memory :> bytes(a,80)) s) /\
         p521_hyb_carried (read (memory :> bytes(b,80)) s) /\
         p521_cb_fe (read (memory :> bytes(a,80)) s) =
         &(p521_comb_ent_x n j m) /\
         p521_cb_fe (read (memory :> bytes(b,80)) s) =
         &(p521_comb_ent_y n j m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cb_fe; P521_CBL_READ80] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `m:num`] P521_CBM_ENTRY_X) THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `m:num`] P521_CBM_ENTRY_Y) THEN
  ASM_REWRITE_TAC[p521_cb_fe] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Main routine: the facts about the precomputed table (the rodata symbol    *)
(* p521_jscalarmulbase_alt_table_data, 92736 bytes): the header (480 bytes,  *)
(* p521_cbm_hdr), the three 16-byte recode constants at 480, 496, 512, and   *)
(* the 92160 plane bytes at 576 (p521_cbl_rodata, the cb_lookup table).     *)
(* ========================================================================= *)

let P521_CBM_TABLE_LENGTH = prove
 (`LENGTH p521_jscalarmulbase_alt_table_data = 92736`,
  REWRITE_TAC[p521_jscalarmulbase_alt_table_data] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let P521_CBM_TABLE_PLANES = prove
 (`SUB_LIST(576,92160) p521_jscalarmulbase_alt_table_data = p521_cbl_rodata`,
  REWRITE_TAC[p521_jscalarmulbase_alt_table_data] THEN
  CONV_TAC(LAND_CONV SUB_LIST_CONV) THEN REWRITE_TAC[p521_cbl_rodata]);;

let CBM_NUM_OF_BYTELIST_CONV =
  let pth = prove
   (`num_of_bytelist [] = 0 /\
     num_of_bytelist (CONS (h:byte) t) = val h + 256 * num_of_bytelist t`,
    REWRITE_TAC[num_of_bytelist]) in
  let c0 = CONJUNCT1 pth and c1 = CONJUNCT2 pth in
  let rec conv tm =
    (GEN_REWRITE_CONV I [c0] ORELSEC
     (GEN_REWRITE_CONV I [c1] THENC
      BINOP_CONV (WORD_VAL_CONV ORELSEC RAND_CONV conv) THENC
      NUM_REDUCE_CONV)) tm in
  conv;;

(* The bytes of the table at offset k (any k + l <= 92736). *)

let CBM_READ_SUBBYTES = prove
 (`!s a d k l.
     bytes_loaded s a d /\ k + l <= LENGTH d
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         num_of_bytelist (SUB_LIST(k,l) d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`k:num`; `l:num`] o MATCH_MP BYTES_LOADED_SUB_LIST) THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `MIN l (LENGTH(d:byte list) - k) = l` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let cbm_table_sub k l =
  let th0 = SPECL [`s:armstate`; `word tables:int64`;
                   `p521_jscalarmulbase_alt_table_data`;
                   mk_small_numeral k; mk_small_numeral l] CBM_READ_SUBBYTES in
  let th1 = REWRITE_RULE[P521_CBM_TABLE_LENGTH] th0 in
  CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) th1;;

let CBM_BYTES128_OF_BYTES16 = prove
 (`!a s v. read (memory :> bytes(a,16)) s = v
           ==> read (memory :> bytes128 a) s = word v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `16`; `v:num`; `s:armstate`; `0`]
               P521_CBL_READ_CHUNK) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; p521_cbl_chunk; ARITH; MULT_CLAUSES; EXP; DIV_1]);;

let CBM_SMALL_SUBLIST_CONV tm =
  match tm with
    Comb(Const("num_of_bytelist",_),Comb(Comb(Const("SUB_LIST",_),_),_)) ->
      (RAND_CONV(RAND_CONV(REWR_CONV p521_jscalarmulbase_alt_table_data) THENC
                 SUB_LIST_CONV) THENC
       CBM_NUM_OF_BYTELIST_CONV) tm
  | _ -> failwith "CBM_SMALL_SUBLIST_CONV";;

let P521_CBM_TABLE_FACTS = prove
 (`!s tables.
     bytes_loaded s (word tables) p521_jscalarmulbase_alt_table_data
     ==> read (memory :> bytes(word tables,480)) s = p521_cbm_hdr /\
         read (memory :> bytes128(word_add (word tables) (word 480))) s =
           word 1339694357956450625037223892267057280 /\
         read (memory :> bytes128(word_add (word tables) (word 496))) s =
           word 72340172838076673 /\
         read (memory :> bytes128(word_add (word tables) (word 512))) s =
           word 340282366920938463463374607431768211200 /\
         read (memory :> bytes(word_add (word tables) (word 576),92160)) s =
           num_of_bytelist p521_cbl_rodata`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(cbm_table_sub 0 480) THEN MP_TAC(cbm_table_sub 480 16) THEN
  MP_TAC(cbm_table_sub 496 16) THEN MP_TAC(cbm_table_sub 512 16) THEN
  MP_TAC(cbm_table_sub 576 92160) THEN
  ASM_REWRITE_TAC[P521_CBM_TABLE_PLANES; WORD_ADD_0] THEN
  CONV_TAC(ONCE_DEPTH_CONV CBM_SMALL_SUBLIST_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[p521_cbm_hdr] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC CBM_BYTES128_OF_BYTES16 THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Main routine: the entry hypothesis of cb_main (cbm_entries_hyp with ex c  *)
(* m, ey c m the 80-byte reads at out + 640 c + 160 m (+ 80)) from the 128   *)
(* output facts of cb_lookup and the 128 lane facts of RECODE.               *)
(* ========================================================================= *)

let cbm_ivmv_vars =
  [`iv0:int128`; `iv1:int128`; `iv2:int128`; `iv3:int128`;
   `mv0:int128`; `mv1:int128`; `mv2:int128`; `mv3:int128`];;

(* The output facts of the lookup, t = the planes of the table. *)

let cbm_lookup_facts =
  let th = SPECL ([`out:int64`; `ctl:int64`; `tab:int64`;
                   `num_of_bytelist p521_cbl_rodata`] @ cbm_ivmv_vars @
                  [`pc:num`; `stackpointer:int64`; `returnaddress:int64`])
                 P521_HYB_CB_LOOKUP_CORRECT_COARSE in
  let q = rand(rator(rand(concl th))) in
  let sv,qb = dest_abs q in
  map (vsubst [`s:armstate`,sv]) (tl(conjuncts qb));;

(* The lane facts of RECODE (state-free). *)

let cbm_lane_facts =
  let _,ib = strip_forall cbm_recode_goal in
  let q = rand(rator(rand ib)) in
  let sv,qb = dest_abs q in
  let _,eb = strip_exists(last(conjuncts qb)) in
  filter (fun t -> not(free_in sv t)) (conjuncts eb);;

let cbm_entries_concl =
 `!c m. c < 16 /\ m < 4
        ==> p521_hyb_carried
             (read (memory :> bytes(word_add out (word(640 * c + 160 * m)),80)) s) /\
            p521_hyb_carried
             (read (memory :> bytes(word_add out (word(640 * c + 160 * m + 80)),80)) s) /\
            p521_cb_fe
             (read (memory :> bytes(word_add out (word(640 * c + 160 * m)),80)) s) =
            &(p521_comb_ent_x n (15 - c) m) /\
            p521_cb_fe
             (read (memory :> bytes(word_add out (word(640 * c + 160 * m + 80)),80)) s) =
            &(p521_comb_ent_y n (15 - c) m)`;;

let cbm_entries_goal =
  list_mk_forall([`s:armstate`; `out:int64`; `n:num`] @ cbm_ivmv_vars,
    mk_imp(list_mk_conj(cbm_lookup_facts @ cbm_lane_facts), cbm_entries_concl));;

(* The instance of P521_CBM_ENTRY80 for memory column c, table m. *)

let cbm_entry_inst c m =
  let k = 640 * c + 160 * m in
  let addr k = if k = 0 then `out:int64` else
    mk_comb(mk_comb(`word_add:int64->int64->int64`,`out:int64`),
            mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let sub v = subst [v,`v:int128`; mk_small_numeral(8 * c),`k:num`]
                    `word_subword (v:int128) (k,8):byte` in
  let th = SPECL [`s:armstate`; addr k; addr (k + 80); `n:num`;
                  mk_small_numeral(15 - c); mk_small_numeral m;
                  sub (el m cbm_ivmv_vars); sub (el (m + 4) cbm_ivmv_vars)]
                 P521_CBM_ENTRY80 in
  let ante = lhand(concl th) in
  let cs = conjuncts ante in
  let ths = ARITH_RULE(hd cs) :: map ASSUME (tl cs) in
  MP th (end_itlist CONJ ths);;

let P521_CBM_ENTRIES = prove
 (cbm_entries_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let cm = flat (map (fun c -> map (fun m -> c,m) (0--3)) (0--15)) in
    let ths = map (fun (c,m) -> cbm_entry_inst c m) cm in
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
    REWRITE_TAC ths));;

(* ========================================================================= *)
(* Main routine: the dynamic frame. After the 48 bytes of saves, SP :=       *)
(* (SP0 - 48 - 10752) AND NOT 63 = spm, so SP0 - 10848 <= spm <= SP0 - 10800 *)
(* and the core frame [spm - 10752, spm + 10688) lies in [SP0 - 21600,       *)
(* SP0 - 112), below the saves [SP0 - 48, SP0).                              *)
(* ========================================================================= *)

let cbm_spm_tm =
 `word_and (word_sub (word_sub (word_sub stackpointer (word 48)) (word 8192))
   (word 2560)) (word 18446744073709551552):int64`;;

let P521_CBM_ALIGNED16_MASK = prove
 (`!x:int64. aligned 16 x <=> word_and x (word 15) = word 0`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_64; GSYM VAL_EQ_0] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 4 - 1`); VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let P521_CBM_SPM_BITS = prove
 (`!stackpointer:int64.
     word_and stackpointer (word 15) = word 0
     ==> word_and (word_and (word_sub (word_sub (word_sub stackpointer (word 48))
                   (word 8192)) (word 2560)) (word 18446744073709551552))
                  (word 63) = word 0 /\
         word_ule (word_sub (word_sub (word_and (word_sub (word_sub
                   (word_sub stackpointer (word 48)) (word 8192)) (word 2560))
                   (word 18446744073709551552)) (word 10752))
                   (word_sub stackpointer (word 21600)))
                  (word 48)`,
  GEN_TAC THEN CONV_TAC BITBLAST_RULE);;

let P521_CBM_SPM = prove
 (`!stackpointer:int64.
     aligned 16 stackpointer
     ==> aligned 64 (word_and (word_sub (word_sub (word_sub stackpointer
                      (word 48)) (word 8192)) (word 2560))
                      (word 18446744073709551552)) /\
         contained (word_sub (word_and (word_sub (word_sub (word_sub
                    stackpointer (word 48)) (word 8192)) (word 2560))
                    (word 18446744073709551552)) (word 10752),21440)
                   (word_sub stackpointer (word 21600),21488)`,
  GEN_TAC THEN REWRITE_TAC[P521_CBM_ALIGNED16_MASK; P521_CBM_ALIGNED_MASK] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_CBM_SPM_BITS) THEN
  SPEC_TAC(`word_and (word_sub (word_sub (word_sub stackpointer (word 48))
             (word 8192)) (word 2560)) (word 18446744073709551552):int64`,
           `spm:int64`) THEN
  SPEC_TAC(`word_sub stackpointer (word 21600):int64`, `b:int64`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub spm (word 10752):int64 =
                word_add b (word_sub (word_sub spm (word 10752)) b)`
  SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[contained; VAL_WORD_ADD; CONTAINED_MODULO_LMOD] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN
  UNDISCH_TAC `word_ule (word_sub (word_sub spm (word 10752)) b) (word 48:int64)` THEN
  REWRITE_TAC[WORD_ULE; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ========================================================================= *)
(* The core of p521_jscalarmulbase_alt: from pc + 0x28 (after the saves and *)
(* the stack alignment; SP = stackpointer aligned 64, X20 = stackpointer +   *)
(* 10240) to pc + 0x7c4 (mov sp, x29). Segments MODN, FLIP, RECODE, the call *)
(* of cb_lookup, the call of cb_main and the three TOSAT blocks.             *)
(* ========================================================================= *)

let cbm_main_core_goal =
 `!res scalar n tables pc stackpointer.
    aligned 64 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x210)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 10752),21440))
        [(word pc,0x5ac8); (word tables,92736); (res,216); (scalar,72)] /\
    nonoverlapping (res,216) (word pc,0x5ac8)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p521_jscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x28) /\
              bytes_loaded s (word tables) p521_jscalarmulbase_alt_table_data /\
              read SP s = stackpointer /\
              read X1 s = scalar /\ read X19 s = res /\
              read X20 s = word_add stackpointer (word 10240) /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read PC s = word(pc + 0x7c4) /\
              represents_p521 (group_pow p521_group G_521 n)
                (bignum_triple_from_memory(res,9) s))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X21; X22; X30] ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 10752),21440)])`;;

let cbm_main_norm_rule =
  PURE_REWRITE_RULE[SOME_FLAGS] o
  CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV);;

(* A big step with a segment theorem of the main code; its hypotheses from *)
(* the assumptions or by NONOVERLAPPING_TAC.                               *)

let CBM_MAIN_BIG_TAC (th:thm) (il:term list) (n:int) : tactic =
  let th' = cbm_main_norm_rule (SPECL il th) in
  (if is_imp(concl th') then
     MP_TAC th' THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
       ALL_TAC]
   else MP_TAC th') THEN
  ARM_BIGSTEP_TAC P521_JSCALARMULBASE_ALT_EXEC ("s" ^ string_of_int n);;

let cbm_main_p = `word_add stackpointer (word 10240):int64`;;

let CBM_MAIN_LOOKUP_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_alt_mc,
    P521_JSCALARMULBASE_ALT_EXEC,0x2a80,
    p521_hyb_cb_lookup_mc,P521_HYB_CB_LOOKUP_CORRECT_COARSE)
   ([`read X0 s`; `read X1 s`; `read X2 s`;
     `num_of_bytelist p521_cbl_rodata`] @ cbm_ivmv_vars @
    [`pc + 0x2a80`; `read SP s`; `read X30 s`]);;

let CBM_MAIN_CBMAIN_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_alt_mc,
    P521_JSCALARMULBASE_ALT_EXEC,0x800,
    p521_cbm_mc,P521_CBM_CORRECT)
   [`read X0 s`; `read X1 s`; `read X2 s`; `n:num`;
    `\c m. read (memory :> bytes(word_add (read X1 s)
                  (word(640 * c + 160 * m)),80)) s`;
    `\c m. read (memory :> bytes(word_add (read X1 s)
                  (word(640 * c + 160 * m + 80)),80)) s`;
    `pc + 0x800`; `read SP s`; `read X30 s`];;

(* The frame: the stack regions of the segments rewritten relative to the  *)
(* frame base stackpointer - 10752, so that the subsumption sees them inside *)
(* bytes(stackpointer - 10752,21440).                                       *)

let cbm_main_stack_canon_conv t =
  match t with
    Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),l)) ->
      let sp = `stackpointer:int64` in
      let base = `word_sub stackpointer (word 10752):int64` in
      let k =
        if a = sp then num 10752 else
        match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),kn))
            when b = sp -> dest_numeral kn +/ num 10752
        | Comb(Comb(Const("word_sub",_),b),Comb(Const("word",_),kn))
            when b = sp && dest_numeral kn </ num 10752 ->
              num 10752 -/ dest_numeral kn
        | _ -> failwith "cbm_main_stack_canon_conv" in
      let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`,base),
                       mk_comb(`word:num->int64`,mk_numeral k)) in
      RAND_CONV(LAND_CONV(K(WORD_RULE(mk_eq(a,a'))))) t
  | _ -> failwith "cbm_main_stack_canon_conv";;

let CBM_MAIN_FRAME_TAC =
  FIRST_X_ASSUM(fun th ->
    if maychange_term(concl th) then
      ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV cbm_main_stack_canon_conv) th)
    else failwith "CBM_MAIN_FRAME_TAC") THEN
  MONOTONE_MAYCHANGE_TAC;;

let cbm_main_flip_il =
  [`pc:num`; `tables:num`; cbm_main_p; `n:num`] @
  map (fun i -> mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
                                mk_const("X"^string_of_int i,[])), `s1:armstate`))
      (6--14);;

let P521_JSCALARMULBASE_ALT_CORRECT = prove
 (cbm_main_core_goal,
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_64_16) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_CBM_TABLE_FACTS) THEN
  CBM_MAIN_BIG_TAC P521_CBM_MODN
   [`pc:num`; `tables:num`; `scalar:int64`; `n:num`] 1 THEN
  CBM_MAIN_BIG_TAC P521_CBM_FLIP cbm_main_flip_il 2 THEN
  CBM_MAIN_BIG_TAC P521_CBM_RECODE
   [`pc:num`; `tables:num`; cbm_main_p; `n:num`] 3 THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (4--7) THEN
  CBM_MAIN_LOOKUP_TAC 8 THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (9--12) THEN
  MP_TAC(SPECL ([`s12:armstate`; `stackpointer:int64`; `n:num`] @ cbm_ivmv_vars)
                P521_CBM_ENTRIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CBM_MAIN_CBMAIN_TAC 13 THEN
  CBM_MAIN_BIG_TAC P521_CBM_TOSAT_X
   [`pc:num`; `tables:num`; cbm_main_p; `res:int64`; `x:num`] 14 THEN
  CBM_MAIN_BIG_TAC P521_CBM_TOSAT_N
   [`pc:num`; `tables:num`; cbm_main_p; `res:int64`; `nn:num`;
    `p521_comb_flip n`] 15 THEN
  CBM_MAIN_BIG_TAC P521_CBM_TOSAT_Z
   [`pc:num`; `tables:num`; cbm_main_p; `res:int64`; `z:num`] 16 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP P521_CBM_FINAL);
    CBM_MAIN_FRAME_TAC]);;

(* ========================================================================= *)
(* p521_jscalarmulbase_alt as a subroutine: the saves (48 bytes at SP0 -     *)
(* 48), the dynamic 64-aligned frame spm (P521_CBM_SPM), the core, the       *)
(* restores. Stack bound 21600 bytes (spm - 10752 >= SP0 - 21600).           *)
(* ========================================================================= *)

let CBM_MAIN_BYTES_LOADED_DATA = prove
 (`!s tab. bytes_loaded s tab p521_jscalarmulbase_alt_table_data <=>
           read (memory :> bytes(tab,92736)) s =
           num_of_bytelist p521_jscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; P521_CBM_TABLE_LENGTH]);;

let CBM_MAIN_NONOV_CONTAINED = prove
 (`!(a:int64) l b m c k.
     nonoverlapping (b,m) (a,l) /\ contained (c,k) (b,m)
     ==> nonoverlapping (c,k) (a,l)`,
  MESON_TAC[P521_CBM_NONOV_CONTAINED; NONOVERLAPPING_SYM]);;

let CBM_MAIN_ENSURES_MONO = prove
 (`!(step:A->A->bool) P Q Q' C C'.
     ensures step P Q C
     ==> (!s. Q s ==> Q' s) /\ C subsumed C' ==> ensures step P Q' C'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
  MAP_EVERY EXISTS_TAC [`C:A->A->bool`; `Q:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[subsumed]);;

(* The core with the frame in terms of the entry SP, the table as a read  *)
(* and the result as three reads.                                         *)

let cbm_main_core2_goal =
 `!res scalar n tables pc stackpointer spm.
    aligned 64 spm /\
    contained (word_sub spm (word 10752),21440)
              (word_sub stackpointer (word 21600),21488) /\
    adrp_within_bounds (word tables) (word(pc + 0x210)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 21600),21600))
        [(word pc,0x5ac8); (word tables,92736); (res,216); (scalar,72)] /\
    nonoverlapping (res,216) (word pc,0x5ac8)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p521_jscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x28) /\
              read (memory :> bytes(word tables,92736)) s =
                num_of_bytelist p521_jscalarmulbase_alt_table_data /\
              read SP s = spm /\
              read X1 s = scalar /\ read X19 s = res /\
              read X20 s = word_add spm (word 10240) /\
              bignum_from_memory (scalar,9) s = n)
         (\s. read PC s = word(pc + 0x7c4) /\
              ?x y z. read (memory :> bytes(res,72)) s = x /\
                      read (memory :> bytes(word_add res (word 72),72)) s = y /\
                      read (memory :> bytes(word_add res (word 144),72)) s = z /\
                      represents_p521 (group_pow p521_group G_521 n) (x,y,z))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X21; X22; X30] ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 21600),21488)])`;;

let P521_CBM_MAIN_CORE2 = prove
 (cbm_main_core2_goal,
  REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (word_sub spm (word 10752):int64,21440)
              (word_sub stackpointer (word 21600),21600)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `contained (word_sub spm (word 10752):int64,21440)
                (word_sub stackpointer (word 21600),21488)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[CBM_MAIN_BYTES_LOADED_DATA]
   (SPECL [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
           `spm:int64`] P521_JSCALARMULBASE_ALT_CORRECT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CBM_MAIN_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word 21600):int64`; `21600`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP CBM_MAIN_ENSURES_MONO) THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`read (memory :> bytes(res,72)) s`;
      `read (memory :> bytes(word_add res (word 72),72)) s`;
      `read (memory :> bytes(word_add res (word 144),72)) s`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    RULE_ASSUM_TAC(REWRITE_RULE[contained]) THEN ASM_REWRITE_TAC[]]);;

(* The save stores, at stackpointer - 48 + k, rewritten relative to the   *)
(* frame base stackpointer - 21600.                                       *)

let cbm_main_save_canon_conv t =
  match t with
    Comb(Const("bytes64",_),a) ->
      let b48 = `word_sub stackpointer (word 48):int64` in
      let k =
        (match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),kn))
            when b = b48 -> dest_numeral kn
        | _ -> if a = b48 then num 0 else failwith "cbm_main_save_canon_conv") in
      let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                               `word_sub stackpointer (word 21600):int64`),
                       mk_comb(`word:num->int64`, mk_numeral (k +/ num 21552))) in
      RAND_CONV (K (WORD_RULE (mk_eq(a,a')))) t
  | _ -> failwith "cbm_main_save_canon_conv";;

let CBM_MAIN_SAVE_FRAME_TAC =
  FIRST_X_ASSUM(fun th ->
    if maychange_term(concl th) then
      ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV cbm_main_save_canon_conv) th)
    else failwith "CBM_MAIN_SAVE_FRAME_TAC") THEN
  MONOTONE_MAYCHANGE_TAC;;

let P521_JSCALARMULBASE_ALT_SUBROUTINE_CORRECT = prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x210)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 21600),21600))
            [(word pc,0x5ac8); (word tables,92736); (res,216); (scalar,72)] /\
        nonoverlapping (res,216) (word pc,0x5ac8)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmulbase_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p521_jscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,9) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p521 (group_pow p521_group G_521 n)
                       (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
            [memory :> bytes(res,216);
             memory :> bytes(word_sub stackpointer (word 21600),21600)])`,
  REWRITE_TAC[CBM_MAIN_BYTES_LOADED_DATA; ALL; NONOVERLAPPING_CLAUSES;
              C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X29`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_CBM_SPM) THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (1--10) THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
                      MODIFIABLE_UPPER_SIMD_REGS]
   (SPECL [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
           `stackpointer:int64`; cbm_spm_tm] P521_CBM_MAIN_CORE2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES]; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMULBASE_ALT_EXEC "s11" THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (12--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; CBM_MAIN_SAVE_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant time and memory safety.                                          *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The bl sites of the cb_main region code, as (region offset, callee
   region offset). *)
let cbs_region_calls = [
  (0x1450, 0x1040);
  (0x1458, 0x1280);
  (0x146c, 0x1040);
  (0x1474, 0x1280);
  (0x1488, 0x1040);
  (0x149c, 0x1040);
  (0x14d8, 0x540);
  (0x14e8, 0xa80);
  (0x14f8, 0xa80);
  (0x1508, 0xa80);
  (0x1518, 0xa80);
  (0x1528, 0x540);
  (0x1538, 0x540);
  (0x1574, 0x0);
  (0x15b0, 0x0);
  (0x15c4, 0x1180);
  (0x15d4, 0xa80);
  (0x15e8, 0x1180);
  (0x15fc, 0x1040);
  (0x160c, 0xa80);
  (0x161c, 0x540);
  (0x162c, 0x540);
  (0x163c, 0xa80);
  (0x165c, 0x0);
  (0x167c, 0x0);
  (0x168c, 0x540);
  (0x16a0, 0x1040);
  (0x16b0, 0x540);
  (0x16c4, 0x1180);
  (0x16cc, 0x1280);
  (0x16dc, 0xa80);
  (0x16f0, 0x1180);
  (0x16f8, 0x1280);
  (0x1708, 0x540);
  (0x1718, 0xa80);
  (0x1754, 0x0);
  (0x1764, 0xa80);
  (0x1778, 0x1180);
  (0x1788, 0x540);
  (0x1798, 0xa80);
  (0x17a8, 0xa80);
  (0x17dc, 0x0);
  (0x17ec, 0xa80);
  (0x1800, 0x1040);
  (0x1810, 0xa80);
  (0x1818, 0x1280);
  (0x1828, 0xa80);
  (0x183c, 0x1040);
  (0x184c, 0x540);
  (0x1860, 0x1040);
  (0x1870, 0x540);
  (0x1884, 0x1040);
  (0x18c4, 0x0);
  (0x1900, 0x0);
  (0x1914, 0x1180);
  (0x1928, 0x1040);
  (0x1930, 0x1280);
  (0x1940, 0xa80);
  (0x1954, 0x1180);
  (0x1968, 0x1040);
  (0x1978, 0xa80);
  (0x1988, 0x540);
  (0x1998, 0x540);
  (0x19a8, 0xa80);
  (0x19c8, 0x0);
  (0x19e8, 0x0);
  (0x19fc, 0x1040);
  (0x1a04, 0x1280);
  (0x1a14, 0x540);
  (0x1a28, 0x1040);
  (0x1a38, 0xa80);
  (0x1a4c, 0x1180);
  (0x1a54, 0x1280);
  (0x1a64, 0xa80);
  (0x1a74, 0x540);
  (0x1a84, 0x540);
  (0x1ac0, 0x0);
  (0x1afc, 0x0);
  (0x1b10, 0x1180);
  (0x1b20, 0xa80);
  (0x1b34, 0x1180);
  (0x1b48, 0x1040);
  (0x1b50, 0x1280);
  (0x1b60, 0x540);
  (0x1b70, 0x540);
  (0x1b80, 0x540);
  (0x1b90, 0xa80);
  (0x1bb0, 0x0);
  (0x1bd0, 0x0);
  (0x1be0, 0x540);
  (0x1bf4, 0x1040);
  (0x1c04, 0x540);
  (0x1c18, 0x1180);
  (0x1c20, 0x1280);
  (0x1c30, 0xa80);
  (0x1c44, 0x1180);
  (0x1c4c, 0x1280);
  (0x1c5c, 0x540);
  (0x1c6c, 0xa80);
  (0x1ca8, 0x0);
  (0x1cb8, 0xa80);
  (0x1ccc, 0x1180);
  (0x1cdc, 0x540);
  (0x1cec, 0xa80);
  (0x1cfc, 0xa80);
  (0x1d34, 0x0);
  (0x1d44, 0xa80);
  (0x1d54, 0xa80);
  (0x1d64, 0xa80);
  (0x1d74, 0x540);
  (0x1d84, 0x540);
  (0x1dc0, 0x0);
  (0x1dfc, 0x0);
  (0x1e10, 0x1180);
  (0x1e24, 0x1040);
  (0x1e2c, 0x1280);
  (0x1e3c, 0xa80);
  (0x1e50, 0x1180);
  (0x1e64, 0x1040);
  (0x1e74, 0x540);
  (0x1e84, 0x540);
  (0x1e94, 0x540);
  (0x1ea4, 0xa80);
  (0x1ec4, 0x0);
  (0x1ee4, 0x0);
  (0x1ef8, 0x1040);
  (0x1f00, 0x1280);
  (0x1f10, 0x540);
  (0x1f24, 0x1040);
  (0x1f34, 0xa80);
  (0x1f48, 0x1180);
  (0x1f50, 0x1280);
  (0x1f60, 0xa80);
  (0x1f70, 0x540);
  (0x1f80, 0x540);
  (0x1fbc, 0x0);
  (0x1ff8, 0x0);
  (0x200c, 0x1180);
  (0x201c, 0xa80);
  (0x2030, 0x1180);
  (0x2044, 0x1040);
  (0x204c, 0x1280);
  (0x205c, 0x540);
  (0x206c, 0x540);
  (0x207c, 0x540);
  (0x208c, 0x540);
  (0x20ac, 0x0);
  (0x20c0, 0x1180);
  (0x20c8, 0x1280);
  (0x20e8, 0x0);
  (0x20f8, 0x540);
  (0x210c, 0x1040);
  (0x2114, 0x1280);
  (0x2124, 0xa80);
  (0x2160, 0x0);
  (0x2170, 0x540);
  (0x2184, 0x1180);
  (0x2194, 0x540);
  (0x21a8, 0x1180);
  (0x21c8, 0x0)
];;

(* ========================================================================= *)
(* SAFE proofs of cb_main: the segment driver. A segment is simulated from   *)
(* its start to its end PC: plain steps, and each bl by the SAFE theorem of  *)
(* the callee (assumed with ASSUME_CALLEE_SAFETY_TAILED_TAC under its        *)
(* label), via ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true. The calls are     *)
(* located by the table cbs_region_calls above.                              *)
(* ========================================================================= *)

(* the callees: region offset -> (mc, label of the assumed SAFE theorem,    *)
(* kind); kind 0 = leaf (pa pb pz rn ro), 1 = lin_bf (pa pb pu pv),       *)
(* 2 = lin1 (pr pa pb pz), 3 = lform (p)                                   *)
let cbs_callees =
  [0x0, (p521_hyb_cb_leaf_m_mc, "H_LEAF_M", 0);
   0x540, (p521_hyb_cb_leaf_m0_mc, "H_LEAF_M0", 0);
   0xa80, (p521_hyb_cb_leaf_mL_mc, "H_LEAF_ML", 0);
   0x1040, (p521_hyb_cb_lin_bf_mc, "H_LIN_BF", 1);
   0x1180, (p521_hyb_cb_lin1_mc, "H_LIN1", 2);
   0x1280, (p521_hyb_cb_lform_mc, "H_LFORM", 3)];;

(* assume the callee theorems (before META_EXISTS_TAC of the caller) *)
let CBS_ASSUME_CALLEES_TAC : tactic =
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LEAF_M_SUBR_SAFE "H_LEAF_M" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LEAF_M0_SUBR_SAFE "H_LEAF_M0" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LEAF_ML_SUBR_SAFE "H_LEAF_ML" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LIN_BF_SAFE "H_LIN_BF" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LIN1_SAFE "H_LIN1" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LFORM_SUBR_SAFE "H_LFORM";;

let cbs_n = ref 0;;
let cbs_allowed = ref ([]:term list);;

let cbs_state n = mk_var("s" ^ string_of_int n, `:armstate`);;

(* the value of a register component at state s, from the assumptions *)
let cbs_reg_val (c:term) asl (s:term) =
  let t = list_mk_icomb "read" [c; s] in
  rhs(concl(snd(find (fun (_,th) -> let k = concl th in
                        is_eq k && lhs k = t) asl)));;

(* the PC offset k of `read PC s = word (pc + k)` (k = 0 for `word pc`) *)
let cbs_pc_off asl (s:term) =
  let v = cbs_reg_val `PC` asl s in
  match v with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k)) ->
      dest_small_numeral k
  | _ -> failwith ("cbs_pc_off: " ^ string_of_term v);;

let cbs_pc_tm k =
  if k = 0 then `pc:num` else mk_binary "+" (`pc:num`, mk_small_numeral k);;

(* rn, ro of a leaf call from X2 = word_add sp2 (word 368) or (word 1392) *)
let cbs_rooms asl (s:term) =
  let x2 = cbs_reg_val `X2` asl s in
  if x2 = `word_add sp2 (word 368):int64` then
    `sp2:int64`, `word_add sp2 (word 1024):int64`
  else if x2 = `word_add sp2 (word 1392):int64` then
    `word_add sp2 (word 1024):int64`, `sp2:int64`
  else failwith ("cbs_rooms: X2 = " ^ string_of_term x2);;

let cbs_ilist kind asl (s:term) =
  let r c = list_mk_icomb "read" [c; `s:armstate`] in
  match kind with
    0 -> let rn, ro = cbs_rooms asl s in
         [r `X0`; r `X1`; r `X4`; rn; ro]
  | 1 -> [r `X0`; r `X1`; r `X4`; r `X5`]
  | 2 -> [r `X3`; r `X0`; r `X1`; r `X4`]
  | 3 -> [r `X5`]
  | _ -> failwith "cbs_ilist";;

(* one call at the current state s(n-1): the bl (state n), then the callee *)
(* as one big step (state n+1); the arguments are read at state n          *)
let CBS_CALL_TAC (tgt:int) : tactic = fun gl ->
  let mc, lab, kind = assoc tgt cbs_callees in
  let n = !cbs_n + 1 in
  (ARM_STEPS_TAC P521_CBM_EXEC [n] THEN
   (fun (asl,w as g) ->
     let s = cbs_state n in
     let il = [`e:(uarch_event)list`] @ cbs_ilist kind asl s @
              [cbs_pc_tm tgt; `read X30 s`] in
     REMOVE_THEN lab (fun th ->
       ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
         (p521_cbm_mc, P521_CBM_EXEC, tgt, mc, th) il (n + 1) THENL
        [EXISTS_E2_TAC cbs_allowed; LABEL_TAC lab th]) g) THEN
   (fun g -> cbs_n := n + 1; ALL_TAC g)) gl;;

let CBS_STEP_TAC : tactic = fun gl ->
  let n = !cbs_n + 1 in
  (ARM_STEPS_TAC P521_CBM_EXEC [n] THEN
   (fun g -> cbs_n := n; ALL_TAC g)) gl;;

(* simulate from the current PC up to the region offset stop *)
let rec CBS_RUN_TAC (stop:int) : tactic = fun (asl,w as gl) ->
  let s = cbs_state !cbs_n in
  let k = cbs_pc_off asl s in
  if k = stop then ALL_TAC gl
  else
    let tac = (match filter (fun (a,_) -> a = k) cbs_region_calls with
                 [_,t] -> CBS_CALL_TAC t
               | _ -> CBS_STEP_TAC) in
    (tac THEN CBS_RUN_TAC stop) gl;;

(* ========================================================================= *)
(* SAFE proofs of cb_main: the segment statements (constant time + memory    *)
(* safety, in the usual form: exists f_events. forall e ... ). Each segment  *)
(* has the frame of its correctness theorem, the address facts of its        *)
(* correctness statement (SP, the pointer registers, the stored output       *)
(* pointer) and no data facts. f_events takes the address variables.         *)
(* ========================================================================= *)

let cbs_regs_all =
  "MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;\n" ^
  "           X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;\n" ^
  "           X28; X30] ,,\n" ^
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14;\n" ^
  "           Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;\n" ^
  "           Q28; Q29; Q30; Q31] ,,\n" ^
  "MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]";;

(* PRO: region 0x137c -> 0x14b0 *)
let cbs_pro_goal = parse_term ("
 ?f_events.
  !e pc sp2 outp ep tb.
   nonoverlapping (word pc,8832) (sp2,8576)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x14b0) /\\
         read X27 s = word_add ep (word 1280) /\\
         read (memory :> bytes64(word_add sp2 (word 800))) s = outp /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 ep tb /\\
               memaccess_inbounds e2 [ep,1280; tb,480; sp2,8576] [sp2,8576]))
    (" ^ cbs_regs_all ^ " ,,
     MAYCHANGE [memory :> bytes(sp2,8576)])");;

(* BEGIN: region 0x14b0 -> the loop head 0x17c0 *)
let cbs_begin_goal = parse_term ("
 ?f_events.
  !e pc sp2 bp0.
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x14b0) /\\ read SP s = sp2 /\\
         read X27 s = bp0 /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x17c0) /\\
         read X2 s = word_add sp2 (word 368) /\\ read X24 s = bp0 /\\
         read X25 s = word_add sp2 (word 7360) /\\ read X26 s = word 14 /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word 6144) /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 /\\
               memaccess_inbounds e2 [sp2,8576] [sp2,8576]))
    (" ^ cbm_regs_mc ^ " ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ "])");;

(* BODY (parity p): the loop head 0x17c0 -> the b.ne at 0x1d18 *)
let cbs_body_goal p =
  let cur = if p = 0 then 7360 else 6144 and oth = if p = 0 then 6144 else 7360 in
  let x2 k = if k = 0 then "word_add sp2 (word 368)" else "word_add sp2 (word 1392)" in
  parse_term ("
 ?f_events.
  !e pc sp2 bp (n:int64).
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x17c0) /\\ read SP s = sp2 /\\
         read X2 s = " ^ x2 p ^ " /\\ read X24 s = bp /\\
         read X25 s = word_add sp2 (word " ^ string_of_int cur ^ ") /\\
         read X26 s = n /\\ read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word " ^ string_of_int oth ^ ") /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x1d18) /\\
         read X2 s = " ^ x2 (1 - p) ^ " /\\
         read X24 s = word_add bp (word 640) /\\
         read X25 s = word_add sp2 (word " ^ string_of_int oth ^ ") /\\
         read X26 s = word_sub n (word 1) /\\
         read ZF s = (val (word_sub n (word 1)) = 0) /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word " ^ string_of_int cur ^ ") /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 bp /\\
               memaccess_inbounds e2 [bp,640; sp2,8576] [sp2,8576]))
    (" ^ cbm_regs_mc ^ " ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ ";
                memory :> bytes(word_add sp2 (word " ^ string_of_int oth ^ "),1216);
                memory :> bytes(word_add sp2 (word 808),8)])");;

(* LAST: region 0x1d1c (fall-through of the loop) -> 0x2228 (mov sp, x29) *)
let cbs_last_goal = parse_term ("
 ?f_events.
  !e pc sp2 outp.
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (word pc,8832) (outp,240)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x1d1c) /\\ read SP s = sp2 /\\
         read X2 s = word_add sp2 (word 368) /\\
         read X25 s = word_add sp2 (word 7360) /\\
         read X27 s = word_add sp2 (word 8192) /\\
         read X28 s = word_add sp2 (word 6144) /\\
         read (memory :> bytes64(word_add sp2 (word 800))) s = outp /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x2228) /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 outp /\\
               memaccess_inbounds e2 [sp2,8576] [sp2,8576; outp,240]))
    (" ^ cbm_regs_mc ^ " ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [" ^ cbm_slots_mc ^ ";
                memory :> bytes(outp,240)])");;

(* ========================================================================= *)
(* SAFE proofs of cb_main: the segment theorems.                             *)
(* ========================================================================= *)

let CBS_SEG_TAC (allowed:term list) (stop:int) : tactic =
  CBS_ASSUME_CALLEES_TAC THEN META_EXISTS_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_16)) THEN
  ENSURES_INIT_TAC "s0" THEN
  (fun g -> cbs_n := 0; cbs_allowed := allowed; ALL_TAC g) THEN
  CBS_RUN_TAC stop THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P521_CBS_PRO = prove
 (cbs_pro_goal,
  CBS_SEG_TAC [`pc:num`; `sp2:int64`; `ep:int64`; `tb:int64`] 0x14b0);;

let P521_CBS_BEGIN = prove
 (cbs_begin_goal, CBS_SEG_TAC [`pc:num`; `sp2:int64`] 0x17c0);;

let P521_CBS_BODY0 = prove
 (cbs_body_goal 0, CBS_SEG_TAC [`pc:num`; `sp2:int64`; `bp:int64`] 0x1d18);;

let P521_CBS_BODY1 = prove
 (cbs_body_goal 1, CBS_SEG_TAC [`pc:num`; `sp2:int64`; `bp:int64`] 0x1d18);;

let P521_CBS_LAST = prove
 (cbs_last_goal, CBS_SEG_TAC [`pc:num`; `sp2:int64`; `outp:int64`] 0x2228);;

(* ========================================================================= *)
(* SAFE: a variant of DISCHARGE_SAFETY_PROPERTY_TAC for long compositions.  *)
(* The stock DISCHARGE_MEMACCESS_INBOUNDS_TAC is tried first; if it cannot   *)
(* parse the nesting of the trace, the memaccess_inbounds goal is split by   *)
(* MEMACCESS_INBOUNDS_APPEND and each piece is either concrete (stock        *)
(* concrete tactic) or a callee trace f_events_calleeK args, for which the   *)
(* assumptions e2_k = f_events_calleeK args and memaccess_inbounds e2_k ..   *)
(* give it with MEMACCESS_INBOUNDS_CONTAINED and CONTAINED_TAC.              *)
(* ========================================================================= *)

let cbs_is_memaccess t =
  try fst(dest_const(fst(strip_comb t))) = "memaccess_inbounds"
  with Failure _ -> false;;

let CBS_MEMACCESS_PIECE_TAC : tactic = fun (asl,w) ->
  let tr = rand(rator(rator w)) in
  let eqth = snd(find (fun (_,th) -> let c = concl th in
                   is_eq c && is_var(lhs c) && rhs c = tr) asl) in
  let ev = lhs(concl eqth) in
  let mth = snd(find (fun (_,th) -> let c = concl th in
                   cbs_is_memaccess c && rand(rator(rator c)) = ev) asl) in
  (MP_TAC (PURE_REWRITE_RULE[eqth] mth) THEN
   MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
   REWRITE_TAC[ALL; EX; contained] THEN REPEAT CONJ_TAC THEN
   REPEAT ((DISJ1_TAC THEN CONTAINED_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_TAC) THEN NO_TAC) (asl,w);;

let CBS_MEMACCESS_TAC : tactic =
  (DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
   FIRST [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC;
          CBS_MEMACCESS_PIECE_TAC]);;

let CBS_DISCHARGE_TAC : tactic =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
  W(fun (asl,w) ->
    (if is_conj w then CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC]
     else ALL_TAC) THEN
    CBS_MEMACCESS_TAC);;

(* the end of a composed SAFE proof: the final state, the frame (with      *)
(* SOME_FLAGS expanded, as the accumulated MAYCHANGE has the flags) and the *)
(* safety property                                                          *)
let CBS_FINAL_TAC : tactic =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL
       [CBS_DISCHARGE_TAC; REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC]
    else CBS_DISCHARGE_TAC);;

(* ========================================================================= *)
(* SAFE proofs of cb_main: the core (region 0x137c -> 0x2228), composed of   *)
(* the segment SAFE theorems PRO, BEGIN, 14 x (BODY0/BODY1, b.ne), LAST as   *)
(* big steps, as the correctness core. The segment theorems are assumed like *)
(* callees (ASSUME_CALLEE_SAFETY_TAILED_TAC), so the event trace of the core *)
(* is found by unification.                                                  *)
(* ========================================================================= *)

(* a big step with a segment SAFE theorem of the same code, assumed under   *)
(* label lab; il = [e; the forall variables of the segment]; e_tail is      *)
(* left to a metavariable, found by EXISTS_E2_TAC on the events             *)
(* precondition                                                            *)
let CBS_GBIG_TAC exec (lab:string) (il:term list) (n:int) : tactic =
  REMOVE_THEN lab (fun th ->
    MP_TAC (REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                         MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
                         MODIFIABLE_UPPER_SIMD_REGS]
             (cbm_norm_seg_rule (SPECL il th))) THEN
    ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN META_EXISTS_TAC THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ARM_BIGSTEP_TAC exec ("s" ^ string_of_int n) THENL
     [REPEAT CONJ_TAC THEN
      FIRST [EXISTS_E2_TAC cbs_allowed; CONV_TAC WORD_RULE];
      LABEL_TAC lab th]);;

let CBS_BIG_TAC = CBS_GBIG_TAC P521_CBM_EXEC;;

let cbs_core_goal = parse_term ("
 ?f_events.
  !e pc sp2 outp ep tb.
   aligned 2048 sp2 /\\ nonoverlapping (word pc,8832) (sp2,8576) /\\
   nonoverlapping (ep,10240) (sp2,8576) /\\
   nonoverlapping (outp,240) (sp2,8576) /\\
   nonoverlapping (tb,480) (sp2,8576) /\\
   nonoverlapping (word pc,8832) (outp,240)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x2228) /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 outp ep tb /\\
               memaccess_inbounds e2 [ep,10240; tb,480; outp,240; sp2,8576]
                                     [outp,240; sp2,8576]))
    (" ^ cbs_regs_all ^ " ,,
     MAYCHANGE [memory :> bytes(sp2,8576); memory :> bytes(outp,240)])");;

let cbs_e_tm = `e:(uarch_event)list`;;

let CBS_CORE_TAC : tactic =
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_PRO "H_PRO" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_BEGIN "H_BEGIN" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_BODY0 "H_BODY0" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_BODY1 "H_BODY1" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_LAST "H_LAST" THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  (fun g -> cbs_allowed := [`pc:num`; `sp2:int64`; `outp:int64`;
                            `ep:int64`; `tb:int64`];
            ALL_TAC g) THEN
  CBS_BIG_TAC "H_PRO" [cbs_e_tm; `pc:num`; `sp2:int64`; `outp:int64`;
                       `ep:int64`; `tb:int64`] 1 THEN
  CBS_BIG_TAC "H_BEGIN" [cbs_e_tm; `pc:num`; `sp2:int64`;
                         cbm_addr_tm `ep:int64` 1280] 2 THEN
  MAP_EVERY (fun i ->
    CBS_BIG_TAC (if (i - 1) mod 2 = 0 then "H_BODY0" else "H_BODY1")
     [cbs_e_tm; `pc:num`; `sp2:int64`; cbm_addr_tm `ep:int64` (640 * (i + 1));
      mk_comb(`word:num->int64`, mk_small_numeral (15 - i))] (2 * i + 1) THEN
    ARM_STEPS_TAC P521_CBM_EXEC [2 * i + 2]) (1--14) THEN
  CBS_BIG_TAC "H_LAST" [cbs_e_tm; `pc:num`; `sp2:int64`; `outp:int64`] 31 THEN
  CBS_FINAL_TAC;;
let P521_CBS_CORE = prove(cbs_core_goal, CBS_CORE_TAC);;

(* ========================================================================= *)
(* SAFE proofs of cb_main: the core with the stack region in terms of a      *)
(* frame base b (CORE2), and cb_main as an ABI subroutine (P521_CBS_ABI), as *)
(* in the correctness proof. The ABI theorem has the usual form of a         *)
(* subroutine safety theorem: f_events takes the frame base word_sub         *)
(* stackpointer (word 10752), and the proof offsets stackpointer by 10752    *)
(* (WORD_FORALL_OFFSET_TAC), so that all stack addresses are word_add        *)
(* stackpointer (word k).                                                    *)
(* ========================================================================= *)

let P521_CBS_ENSURES_MONO = prove
 (`!(step:A->A->bool) P Q Q' C C'.
     ensures step P Q C
     ==> (!s. Q s ==> Q' s) /\ C subsumed C' ==> ensures step P Q' C'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
  MAP_EVERY EXISTS_TAC [`C:A->A->bool`; `Q:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[subsumed]);;

(* weaken memaccess_inbounds e2 rr wr ==> memaccess_inbounds e2 rr' wr'    *)
(* where each region is reflexively or by an assumption contained in one   *)
(* of the new regions                                                       *)
let CBS_MEMACCESS_WEAKEN_TAC : tactic =
  MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
  REWRITE_TAC[ALL; EX] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];;

(* the postcondition part of a monotonicity step: PC /\ ?e2. ev /\ f /\ mem *)
let CBS_POST_WEAKEN_TAC : tactic =
  GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  CBS_MEMACCESS_WEAKEN_TAC;;

let CBS_FRAME_SUBSUMED_TAC : tactic =
  REWRITE_TAC[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[contained]) THEN ASM_REWRITE_TAC[];;

let cbs_core2_goal = parse_term ("
 ?f_events.
  !e pc b sp2 outp ep tb.
   aligned 2048 sp2 /\\ contained (sp2,8576) (b,10592) /\\
   nonoverlapping (word pc,8832) (b,10752) /\\
   nonoverlapping (ep,10240) (b,10752) /\\
   nonoverlapping (outp,240) (b,10752) /\\
   nonoverlapping (tb,480) (b,10752) /\\
   nonoverlapping (word pc,8832) (outp,240)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x137c) /\\ read SP s = sp2 /\\
         read X0 s = outp /\\ read X1 s = ep /\\ read X2 s = tb /\\
         read events s = e)
    (\\s. read PC s = word (pc + 0x2228) /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events pc sp2 outp ep tb /\\
               memaccess_inbounds e2 [ep,10240; tb,480; outp,240; b,10752]
                                     [outp,240; b,10752]))
    (" ^ cbs_regs_all ^ " ,,
     MAYCHANGE [memory :> bytes(b,10592); memory :> bytes(outp,240)])");;

let P521_CBS_CORE2 = prove
 (cbs_core2_goal,
  MP_TAC P521_CBS_CORE THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:num->int64->int64->int64->int64->(uarch_event)list` THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (sp2:int64,8576) (b,10752)` ASSUME_TAC THENL
   [UNDISCH_TAC `contained (sp2:int64,8576) (b,10592)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`e:(uarch_event)list`; `pc:num`; `sp2:int64`;
                                `outp:int64`; `ep:int64`; `tb:int64`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P521_CBM_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `10752`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP P521_CBS_ENSURES_MONO) THEN
  CONJ_TAC THENL [CBS_POST_WEAKEN_TAC; CBS_FRAME_SUBSUMED_TAC]);;

let cbs_abi_goal = parse_term ("
 ?f_events.
  !e outp ep tb pc stackpointer returnaddress.
   aligned 64 stackpointer /\\
   nonoverlapping (word pc,8832) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (ep,10240) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (outp,240) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (tb,480) (word_sub stackpointer (word 10752),10752) /\\
   nonoverlapping (word pc,8832) (outp,240)
   ==> ensures arm
    (\\s. aligned_bytes_loaded s (word pc) p521_cbm_mc /\\
         read PC s = word (pc + 0x1340) /\\ read SP s = stackpointer /\\
         read X30 s = returnaddress /\\ C_ARGUMENTS [outp; ep; tb] s /\\
         read events s = e)
    (\\s. read PC s = returnaddress /\\
         (?e2. read events s = APPEND e2 e /\\
               e2 = f_events outp ep tb pc (word_sub stackpointer (word 10752))
                      returnaddress /\\
               memaccess_inbounds e2
                [ep,10240; tb,480; outp,240;
                 word_sub stackpointer (word 10752),10752]
                [outp,240; word_sub stackpointer (word 10752),10752]))
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(outp,240);
                memory :> bytes(word_sub stackpointer (word 10752),10752)])");;

(* the core big step at s15: sp2 is the SP of the state (the aligned SP,   *)
(* normalized by the simulator to word_and (word_add stackpointer (word    *)
(* 2016)) mask after the offset of stackpointer)                            *)
let CBS_ABI_CORE_TAC : tactic = fun (asl,w as gl) ->
  let sp15 = cbs_reg_val `SP` asl `s15:armstate` in
  (CBS_BIG_TAC "H_CORE" [cbs_e_tm; `pc:num`; `stackpointer:int64`; sp15;
                         `outp:int64`; `ep:int64`; `tb:int64`] 16) gl;;

let P521_CBS_ABI = prove
 (cbs_abi_goal,
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_CORE2 "H_CORE" THEN META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:(uarch_event)list`; `outp:int64`; `ep:int64`;
                       `tb:int64`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 10752 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`; `D8`; `D9`; `D10`; `D11`; `D12`; `D13`; `D14`; `D15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_64_16) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REDEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV) o
    MATCH_MP P521_CBM_SP2) THEN
  ARM_STEPS_TAC P521_CBM_EXEC (1--15) THEN
  (fun g -> cbs_allowed := [`outp:int64`; `ep:int64`; `tb:int64`; `pc:num`;
                            `stackpointer:int64`; `returnaddress:int64`];
            ALL_TAC g) THEN
  CBS_ABI_CORE_TAC THEN
  ARM_STEPS_TAC P521_CBM_EXEC (17--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[P521_CBM_DQD] THEN
  CBS_DISCHARGE_TAC);;

(* ========================================================================= *)
(* SAFE proof of the core of p521_jscalarmulbase_alt (pc + 0x28 -> 0x7c4):   *)
(* straight-line code (MODN, FLIP, RECODE, the TOSAT blocks) with the two    *)
(* calls (cb_lookup at 0x488, cb_main at 0x498). The core has SP = b + 10752 *)
(* for the frame base b (the usual form: all stack addresses are word_add b  *)
(* (word k)). The data values are not needed: after each plain step the      *)
(* value facts that depend on data (a read in the value) are discarded, so   *)
(* the symbolic values never grow; the address facts (SP, X19 = res, X20,    *)
(* X22 = tables, X29) and the event trace are kept.                          *)
(* ========================================================================= *)

let cbs_is_read t =
  match t with Comb(Comb(Const("read",_),_),_) -> true | _ -> false;;

let cbs_is_events_read t =
  match t with Comb(Comb(Const("read",_),Const("events",_)),_) -> true
             | _ -> false;;

(* discard read c s = v (c not events) when v contains a read *)
let CBS_FORGET_TAC : tactic =
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    is_eq c && cbs_is_read (lhs c) && not (cbs_is_events_read (lhs c)) &&
    can (find_term cbs_is_read) (rhs c));;

(* the callees of the main code: bl offset -> (callee offset, mc, label)   *)
let cbs_main_mc = `p521_jscalarmulbase_alt_mc pc tables`;;

let CBS_MAIN_LOOKUP_TAC (n:int) : tactic =
  REMOVE_THEN "H_LOOKUP" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
     (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_alt_mc,
      P521_JSCALARMULBASE_ALT_EXEC, 0x2a80, p521_hyb_cb_lookup_mc, th)
     [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
      `read SP s`; `pc + 0x2a80`; `read X30 s`] n THENL
     [EXISTS_E2_TAC cbs_allowed; LABEL_TAC "H_LOOKUP" th]);;

let CBS_MAIN_CBMAIN_TAC (n:int) : tactic =
  REMOVE_THEN "H_CBMAIN" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
     (SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_alt_mc,
      P521_JSCALARMULBASE_ALT_EXEC, 0x800, p521_cbm_mc, th)
     [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
      `pc + 0x800`; `read SP s`; `read X30 s`] n THENL
     [EXISTS_E2_TAC cbs_allowed; LABEL_TAC "H_CBMAIN" th]);;

let cbs_main_calls = [0x488, CBS_MAIN_LOOKUP_TAC; 0x498, CBS_MAIN_CBMAIN_TAC];;

let CBS_MAIN_STEP_TAC : tactic = fun gl ->
  let n = !cbs_n + 1 in
  (ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC [n] THEN
   (fun (asl,w as g) ->
      cbs_n := n;
      (if cbs_pc_off asl (cbs_state n) = 0x218 then
         FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD)
       else ALL_TAC) g) THEN
   CBS_FORGET_TAC) gl;;

let CBS_MAIN_CALL_TAC (tac:int->tactic) : tactic = fun gl ->
  let n = !cbs_n + 1 in
  (ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC [n] THEN tac (n + 1) THEN
   (fun g -> cbs_n := n + 1; ALL_TAC g) THEN
   CBS_FORGET_TAC) gl;;

let rec CBS_MAIN_RUN_TAC (stop:int) : tactic = fun (asl,w as gl) ->
  let k = cbs_pc_off asl (cbs_state !cbs_n) in
  if k = stop then ALL_TAC gl
  else
    let tac = (match filter (fun (a,_) -> a = k) cbs_main_calls with
                 [_,t] -> CBS_MAIN_CALL_TAC t
               | _ -> CBS_MAIN_STEP_TAC) in
    (tac THEN CBS_MAIN_RUN_TAC stop) gl;;

let cbs_main_core_goal =
 `?f_events.
   !e res scalar tables pc stackpointer.
    aligned 64 (word_add stackpointer (word 10752)) /\
    adrp_within_bounds (word tables) (word(pc + 0x210)) /\
    ALL (nonoverlapping (stackpointer,21440))
        [(word pc,0x5ac8); (word tables,92736); (res,216); (scalar,72)] /\
    nonoverlapping (res,216) (word pc,0x5ac8)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p521_jscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x28) /\
              read SP s = word_add stackpointer (word 10752) /\
              read X1 s = scalar /\ read X19 s = res /\
              read X20 s = word_add stackpointer (word 20992) /\
              read events s = e)
         (\s. read PC s = word(pc + 0x7c4) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events scalar res tables pc stackpointer /\
                    memaccess_inbounds e2
                     [scalar,72; res,216; stackpointer,21440; word tables,92736]
                     [res,216; stackpointer,21440]))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X21; X22; X30] ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :> bytes(stackpointer,21440)])`;;

let CBS_MAIN_CORE_TAC : tactic =
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_HYB_CB_LOOKUP_SAFE_COARSE "H_LOOKUP" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_ABI "H_CBMAIN" THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_CBM_ALIGNED_64_16) THEN
  (fun g -> cbs_n := 0;
            cbs_allowed := [`scalar:int64`; `res:int64`; `tables:num`;
                            `pc:num`; `stackpointer:int64`];
            ALL_TAC g) THEN
  CBS_MAIN_RUN_TAC 0x7c4 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
let P521_CBS_MAIN_CORE = prove(cbs_main_core_goal, CBS_MAIN_CORE_TAC);;

(* ========================================================================= *)
(* SAFE: the main core with the frame in terms of a base b (CORE2, as in the *)
(* correctness proof) and the final theorem                                  *)
(* P521_JSCALARMULBASE_ALT_SUBROUTINE_SAFE. The wrapper offsets stackpointer *)
(* by 21600 (WORD_FORALL_OFFSET_TAC), so that f_events gets the frame base   *)
(* and the saves are word_add sp (word k).                                   *)
(* ========================================================================= *)

let cbs_main_core2_goal =
 `?f_events.
   !e res scalar tables pc b spm.
    aligned 64 spm /\
    contained (word_sub spm (word 10752),21440) (b,21488) /\
    adrp_within_bounds (word tables) (word(pc + 0x210)) /\
    ALL (nonoverlapping (b,21600))
        [(word pc,0x5ac8); (word tables,92736); (res,216); (scalar,72)] /\
    nonoverlapping (res,216) (word pc,0x5ac8)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p521_jscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x28) /\
              read SP s = spm /\
              read X1 s = scalar /\ read X19 s = res /\
              read X20 s = word_add spm (word 10240) /\
              read events s = e)
         (\s. read PC s = word(pc + 0x7c4) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events scalar res tables pc spm /\
                    memaccess_inbounds e2
                     [scalar,72; res,216; b,21600; word tables,92736]
                     [res,216; b,21600]))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X21; X22; X30] ,,
          MAYCHANGE [memory :> bytes(res,216);
                     memory :> bytes(b,21488)])`;;

let CBS_SPM_NORM = map WORD_RULE
 [`word_add (word_sub x (word 10752)) (word 10752):int64 = x`;
  `word_add (word_sub x (word 10752)) (word 20992):int64 = word_add x (word 10240)`];;

let P521_CBS_MAIN_CORE2 = prove
 (cbs_main_core2_goal,
  MP_TAC P521_CBS_MAIN_CORE THEN
  DISCH_THEN(X_CHOOSE_TAC
   `f:int64->int64->num->num->int64->(uarch_event)list`) THEN
  EXISTS_TAC
   `\(scalar:int64) (res:int64) (tables:num) (pc:num) (spm:int64).
      (f:int64->int64->num->num->int64->(uarch_event)list)
        scalar res tables pc (word_sub spm (word 10752))` THEN
  BETA_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (word_sub spm (word 10752):int64,21440) (b,21600)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `contained (word_sub spm (word 10752):int64,21440) (b,21488)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE CBS_SPM_NORM o
    SPECL [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `tables:num`;
           `pc:num`; `word_sub spm (word 10752):int64`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CBM_MAIN_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `21600`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP P521_CBS_ENSURES_MONO) THEN
  CONJ_TAC THENL [CBS_POST_WEAKEN_TAC; CBS_FRAME_SUBSUMED_TAC]);;

(* the core big step at s10: spm is the SP of the state (the aligned SP,   *)
(* normalized by the simulator to word_and (word_add stackpointer (word    *)
(* 10800)) mask after the offset of stackpointer)                           *)
let CBS_SUBR_CORE_TAC : tactic = fun (asl,w as gl) ->
  let sp10 = cbs_reg_val `SP` asl `s10:armstate` in
  (CBS_GBIG_TAC P521_JSCALARMULBASE_ALT_EXEC "H_CORE"
    [cbs_e_tm; `res:int64`; `scalar:int64`; `tables:num`; `pc:num`;
     `stackpointer:int64`; sp10] 11) gl;;

(* The statement is the one that mk_safety_spec generates from the           *)
(* signature and the correctness theorem, with the table as a read-only      *)
(* object, checked by ASSERT_CONCL_TAC.                                      *)

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`92736`]
    ~keep_maychanges:true
    (assoc "p521_jscalarmulbase_alt" subroutine_signatures)
    P521_JSCALARMULBASE_ALT_SUBROUTINE_CORRECT
    P521_JSCALARMULBASE_ALT_EXEC;;

let P521_JSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x210)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 21600),21600))
               [(word pc,0x5ac8); (word tables,92736); (res,216);
                (scalar,72)] /\
           nonoverlapping (res,216) (word pc,0x5ac8)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p521_jscalarmulbase_alt_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p521_jscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 21600))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,72; res,216;
                           word_sub stackpointer (word 21600),21600;
                           word tables,92736]
                          [res,216; word_sub stackpointer (word 21600),21600]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,216);
                  memory :> bytes(word_sub stackpointer (word 21600),21600)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_CBS_MAIN_CORE2 "H_CORE" THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:(uarch_event)list`; `res:int64`; `scalar:int64`;
                       `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 21600 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[CBM_MAIN_BYTES_LOADED_DATA; ALL; NONOVERLAPPING_CLAUSES;
              C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X29`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REDEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV) o
    MATCH_MP P521_CBM_SPM) THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (1--10) THEN
  (fun g -> cbs_allowed := [`scalar:int64`; `res:int64`; `tables:num`;
                            `pc:num`; `stackpointer:int64`;
                            `returnaddress:int64`];
            ALL_TAC g) THEN
  CBS_SUBR_CORE_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_ALT_EXEC (12--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CBS_DISCHARGE_TAC);;
