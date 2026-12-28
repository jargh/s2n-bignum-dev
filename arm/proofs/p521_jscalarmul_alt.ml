(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Constant-time scalar multiplication for NIST P-521 (Jacobian coordinates, *)
(* radix 2^58 internally, integer products on the general-purpose registers  *)
(* and sums and carries on NEON).                                            *)
(*                                                                           *)
(* The code is a main body with local routines: the kp leaves kp_leaf_rr and *)
(* kp_leaf_ss (field multiplications, each finishing the pending product of  *)
(* the previous call), the lins (linear combinations) and kp_lookup (the     *)
(* constant-time table lookup), proved in arm/proofs/utils/p521_hybrid_kp.ml *)
(* and arm/proofs/utils/p521_hybrid_common.ml. The main body is proved in    *)
(* segments (the scalar mod n_521 and its recoding into 87 signed digits,    *)
(* the input conversion, the table of the 32 odd multiples, the window loop  *)
(* of five doublings and a doubling with an addition, the final conversion), *)
(* each by stepping through its straight-line code with the local calls      *)
(* simulated by the routine theorems, the field values tracked as            *)
(* congruences and matched against the let-chains of the mathematics; the    *)
(* group-level result is P521_KP_RESULT.                                     *)
(*                                                                           *)
(* P521_JSCALARMUL_ALT_SUBROUTINE_SAFE (constant time and memory safety)     *)
(* follows the same segments: each segment and each local routine has a      *)
(* SAFE-style theorem whose event trace is made a constant by                *)
(* new_specification (the constants p521_kp_ev_<name>), the main body is     *)
(* composed from them, and the statement of the subroutine theorem is        *)
(* checked against the one that mk_safety_spec generates from the            *)
(* correctness theorem.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/utils/p521_radix58.ml";;
needs "arm/proofs/utils/p521_hybrid_kp.ml";;

(* ========================================================================= *)
(* The machine code of arm/p521/p521_jscalarmul_alt.o.                       *)
(* ========================================================================= *)

let p521_jscalarmul_alt_mc = define_assert_from_elf
  "p521_jscalarmul_alt_mc" "arm/p521/p521_jscalarmul_alt.o"
[
  0x140005f0;       (* 0x0000: b 17c0 <Lp521_jscalarmul_alt_main> *)
  0xd503201f;       (* 0x0004: nop *)
  0xd503201f;       (* 0x0008: nop *)
  0xd503201f;       (* 0x000c: nop *)
  0xd503201f;       (* 0x0010: nop *)
  0xd503201f;       (* 0x0014: nop *)
  0xd503201f;       (* 0x0018: nop *)
  0xd503201f;       (* 0x001c: nop *)
  0xd503201f;       (* 0x0020: nop *)
  0xd503201f;       (* 0x0024: nop *)
  0xd503201f;       (* 0x0028: nop *)
  0xd503201f;       (* 0x002c: nop *)
  0xd503201f;       (* 0x0030: nop *)
  0xd503201f;       (* 0x0034: nop *)
  0xd503201f;       (* 0x0038: nop *)
  0xd503201f;       (* 0x003c: nop *)
  0xd2760043;       (* 0x0040: eor x3, x2, #0x400 *)
  0xa9401825;       (* 0x0044: ldp x5, x6, [x1] *)
  0xad749865;       (* 0x0048: ldp q5, q6, [x3, #-368] *)
  0xa9412027;       (* 0x004c: ldp x7, x8, [x1, #16] *)
  0xa9422829;       (* 0x0050: ldp x9, x10, [x1, #32] *)
  0xad75a067;       (* 0x0054: ldp q7, q8, [x3, #-336] *)
  0xa943302b;       (* 0x0058: ldp x11, x12, [x1, #48] *)
  0xf9402021;       (* 0x005c: ldr x1, [x1, #64] *)
  0xad76a869;       (* 0x0060: ldp q9, q10, [x3, #-304] *)
  0xa940380d;       (* 0x0064: ldp x13, x14, [x0] *)
  0xa941400f;       (* 0x0068: ldp x15, x16, [x0, #16] *)
  0xad77b06b;       (* 0x006c: ldp q11, q12, [x3, #-272] *)
  0xa9424c11;       (* 0x0070: ldp x17, x19, [x0, #32] *)
  0x3cd1006d;       (* 0x0074: ldur q13, [x3, #-240] *)
  0xa9435414;       (* 0x0078: ldp x20, x21, [x0, #48] *)
  0xf9402000;       (* 0x007c: ldr x0, [x0, #64] *)
  0x6f7a04a5;       (* 0x0080: ushr v5.2d, v5.2d, #6 *)
  0x9b057db6;       (* 0x0084: mul x22, x13, x5 *)
  0x9bc57db7;       (* 0x0088: umulh x23, x13, x5 *)
  0x4ee684a5;       (* 0x008c: add v5.2d, v5.2d, v6.2d *)
  0x9b067dd8;       (* 0x0090: mul x24, x14, x6 *)
  0x9bc67dd9;       (* 0x0094: umulh x25, x14, x6 *)
  0x6f7a04e7;       (* 0x0098: ushr v7.2d, v7.2d, #6 *)
  0xa9296056;       (* 0x009c: stp x22, x24, [x2, #-368] *)
  0xa92a6457;       (* 0x00a0: stp x23, x25, [x2, #-352] *)
  0x4ee884e7;       (* 0x00a4: add v7.2d, v7.2d, v8.2d *)
  0x9b077df6;       (* 0x00a8: mul x22, x15, x7 *)
  0x9bc77df7;       (* 0x00ac: umulh x23, x15, x7 *)
  0x6f7a0529;       (* 0x00b0: ushr v9.2d, v9.2d, #6 *)
  0x9b087e18;       (* 0x00b4: mul x24, x16, x8 *)
  0x9bc87e19;       (* 0x00b8: umulh x25, x16, x8 *)
  0x4eea8529;       (* 0x00bc: add v9.2d, v9.2d, v10.2d *)
  0xa92b6056;       (* 0x00c0: stp x22, x24, [x2, #-336] *)
  0x6f7a056b;       (* 0x00c4: ushr v11.2d, v11.2d, #6 *)
  0xa92c6457;       (* 0x00c8: stp x23, x25, [x2, #-320] *)
  0x9b097e36;       (* 0x00cc: mul x22, x17, x9 *)
  0x4eec856b;       (* 0x00d0: add v11.2d, v11.2d, v12.2d *)
  0x9bc97e37;       (* 0x00d4: umulh x23, x17, x9 *)
  0x9b0a7e78;       (* 0x00d8: mul x24, x19, x10 *)
  0x6ef745ae;       (* 0x00dc: ushl v14.2d, v13.2d, v23.2d *)
  0x9bca7e79;       (* 0x00e0: umulh x25, x19, x10 *)
  0xa92d6056;       (* 0x00e4: stp x22, x24, [x2, #-304] *)
  0x4ef9bdce;       (* 0x00e8: addp v14.2d, v14.2d, v25.2d *)
  0xa92e6457;       (* 0x00ec: stp x23, x25, [x2, #-288] *)
  0x9b0b7e96;       (* 0x00f0: mul x22, x20, x11 *)
  0x4ed979ad;       (* 0x00f4: zip2 v13.2d, v13.2d, v25.2d *)
  0x9bcb7e97;       (* 0x00f8: umulh x23, x20, x11 *)
  0x9b0c7eb8;       (* 0x00fc: mul x24, x21, x12 *)
  0x4eee856b;       (* 0x0100: add v11.2d, v11.2d, v14.2d *)
  0x9bcc7eb9;       (* 0x0104: umulh x25, x21, x12 *)
  0xa92f6056;       (* 0x0108: stp x22, x24, [x2, #-272] *)
  0x4eeb852f;       (* 0x010c: add v15.2d, v9.2d, v11.2d *)
  0xa9306457;       (* 0x0110: stp x23, x25, [x2, #-256] *)
  0x4ee984e7;       (* 0x0114: add v7.2d, v7.2d, v9.2d *)
  0x9b017c16;       (* 0x0118: mul x22, x0, x1 *)
  0x9bc17c17;       (* 0x011c: umulh x23, x0, x1 *)
  0x4eeb84e7;       (* 0x0120: add v7.2d, v7.2d, v11.2d *)
  0xa9315c56;       (* 0x0124: stp x22, x23, [x2, #-240] *)
  0xcb0001d6;       (* 0x0128: sub x22, x14, x0 *)
  0x4ee784a5;       (* 0x012c: add v5.2d, v5.2d, v7.2d *)
  0xcb0100d7;       (* 0x0130: sub x23, x6, x1 *)
  0xd37ffaf7;       (* 0x0134: lsl x23, x23, #1 *)
  0x4ee5bca9;       (* 0x0138: addp v9.2d, v5.2d, v5.2d *)
  0x9b177ed8;       (* 0x013c: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x0140: smulh x22, x22, x23 *)
  0x6e1940a5;       (* 0x0144: ext v5.16b, v5.16b, v25.16b, #8 *)
  0xcb140237;       (* 0x0148: sub x23, x17, x20 *)
  0xcb0b0139;       (* 0x014c: sub x25, x9, x11 *)
  0x4ee58525;       (* 0x0150: add v5.2d, v9.2d, v5.2d *)
  0x9b197efa;       (* 0x0154: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x0158: smulh x23, x23, x25 *)
  0x4efb84a5;       (* 0x015c: add v5.2d, v5.2d, v27.2d *)
  0xa9326858;       (* 0x0160: stp x24, x26, [x2, #-224] *)
  0xa9335c56;       (* 0x0164: stp x22, x23, [x2, #-208] *)
  0x4ee784a7;       (* 0x0168: add v7.2d, v5.2d, v7.2d *)
  0xcb1501f6;       (* 0x016c: sub x22, x15, x21 *)
  0x4ee684e6;       (* 0x0170: add v6.2d, v7.2d, v6.2d *)
  0xcb0c00f7;       (* 0x0174: sub x23, x7, x12 *)
  0xd37ffaf7;       (* 0x0178: lsl x23, x23, #1 *)
  0x4eef84a7;       (* 0x017c: add v7.2d, v5.2d, v15.2d *)
  0x9b177ed8;       (* 0x0180: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x0184: smulh x22, x22, x23 *)
  0x4ee884e7;       (* 0x0188: add v7.2d, v7.2d, v8.2d *)
  0xcb0001f7;       (* 0x018c: sub x23, x15, x0 *)
  0xcb0100f9;       (* 0x0190: sub x25, x7, x1 *)
  0x4eeb84a8;       (* 0x0194: add v8.2d, v5.2d, v11.2d *)
  0x9b197efa;       (* 0x0198: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x019c: smulh x23, x23, x25 *)
  0x4eea8508;       (* 0x01a0: add v8.2d, v8.2d, v10.2d *)
  0xa9346858;       (* 0x01a4: stp x24, x26, [x2, #-192] *)
  0xa9355c56;       (* 0x01a8: stp x22, x23, [x2, #-176] *)
  0x4eee84a9;       (* 0x01ac: add v9.2d, v5.2d, v14.2d *)
  0xcb140216;       (* 0x01b0: sub x22, x16, x20 *)
  0xcb0b0117;       (* 0x01b4: sub x23, x8, x11 *)
  0x4eec8529;       (* 0x01b8: add v9.2d, v9.2d, v12.2d *)
  0xd37ffaf7;       (* 0x01bc: lsl x23, x23, #1 *)
  0x4efa8529;       (* 0x01c0: add v9.2d, v9.2d, v26.2d *)
  0x9b177ed8;       (* 0x01c4: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x01c8: smulh x22, x22, x23 *)
  0x4ed938a5;       (* 0x01cc: zip1 v5.2d, v5.2d, v25.2d *)
  0xcb150217;       (* 0x01d0: sub x23, x16, x21 *)
  0xcb0c0119;       (* 0x01d4: sub x25, x8, x12 *)
  0x4eed84a5;       (* 0x01d8: add v5.2d, v5.2d, v13.2d *)
  0xd37ffb39;       (* 0x01dc: lsl x25, x25, #1 *)
  0x9b197efa;       (* 0x01e0: mul x26, x23, x25 *)
  0x4f7d1406;       (* 0x01e4: ssra v6.2d, v0.2d, #3 *)
  0x9b597ef7;       (* 0x01e8: smulh x23, x23, x25 *)
  0xa9366858;       (* 0x01ec: stp x24, x26, [x2, #-160] *)
  0x4f7d1427;       (* 0x01f0: ssra v7.2d, v1.2d, #3 *)
  0xa9375c56;       (* 0x01f4: stp x22, x23, [x2, #-144] *)
  0xcb130236;       (* 0x01f8: sub x22, x17, x19 *)
  0x4f7d1448;       (* 0x01fc: ssra v8.2d, v2.2d, #3 *)
  0xcb0a0137;       (* 0x0200: sub x23, x9, x10 *)
  0xd37ffaf7;       (* 0x0204: lsl x23, x23, #1 *)
  0x4f7d1469;       (* 0x0208: ssra v9.2d, v3.2d, #3 *)
  0x9b177ed8;       (* 0x020c: mul x24, x22, x23 *)
  0x4f7d1485;       (* 0x0210: ssra v5.2d, v4.2d, #3 *)
  0x9b577ed6;       (* 0x0214: smulh x22, x22, x23 *)
  0xcb0e01b7;       (* 0x0218: sub x23, x13, x14 *)
  0xad492c6a;       (* 0x021c: ldp q10, q11, [x3, #288] *)
  0xcb0600b9;       (* 0x0220: sub x25, x5, x6 *)
  0x9b197efa;       (* 0x0224: mul x26, x23, x25 *)
  0xad4a346c;       (* 0x0228: ldp q12, q13, [x3, #320] *)
  0x9b597ef7;       (* 0x022c: smulh x23, x23, x25 *)
  0xa9386858;       (* 0x0230: stp x24, x26, [x2, #-128] *)
  0x6f7a054a;       (* 0x0234: ushr v10.2d, v10.2d, #6 *)
  0xa9395c56;       (* 0x0238: stp x22, x23, [x2, #-112] *)
  0xcb0f01b6;       (* 0x023c: sub x22, x13, x15 *)
  0x6f7a158a;       (* 0x0240: usra v10.2d, v12.2d, #6 *)
  0xcb0700b7;       (* 0x0244: sub x23, x5, x7 *)
  0x9b177ed8;       (* 0x0248: mul x24, x22, x23 *)
  0x4eed856b;       (* 0x024c: add v11.2d, v11.2d, v13.2d *)
  0x9b577ed6;       (* 0x0250: smulh x22, x22, x23 *)
  0xcb150277;       (* 0x0254: sub x23, x19, x21 *)
  0x4eebbd4a;       (* 0x0258: addp v10.2d, v10.2d, v11.2d *)
  0xcb0c0159;       (* 0x025c: sub x25, x10, x12 *)
  0xd37ffb39;       (* 0x0260: lsl x25, x25, #1 *)
  0xad79306b;       (* 0x0264: ldp q11, q12, [x3, #-224] *)
  0x9b197efa;       (* 0x0268: mul x26, x23, x25 *)
  0x6f7a056b;       (* 0x026c: ushr v11.2d, v11.2d, #6 *)
  0x9b597ef7;       (* 0x0270: smulh x23, x23, x25 *)
  0xa93a6858;       (* 0x0274: stp x24, x26, [x2, #-96] *)
  0xad7a386d;       (* 0x0278: ldp q13, q14, [x3, #-192] *)
  0xa93b5c56;       (* 0x027c: stp x22, x23, [x2, #-80] *)
  0xcb000216;       (* 0x0280: sub x22, x16, x0 *)
  0x6f7a15ab;       (* 0x0284: usra v11.2d, v13.2d, #6 *)
  0xcb010117;       (* 0x0288: sub x23, x8, x1 *)
  0xd37ffaf7;       (* 0x028c: lsl x23, x23, #1 *)
  0x6eeb84c6;       (* 0x0290: sub v6.2d, v6.2d, v11.2d *)
  0x9b177ed8;       (* 0x0294: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x0298: smulh x22, x22, x23 *)
  0xad7b346b;       (* 0x029c: ldp q11, q13, [x3, #-160] *)
  0xcb000237;       (* 0x02a0: sub x23, x17, x0 *)
  0xcb010139;       (* 0x02a4: sub x25, x9, x1 *)
  0x6f7a056b;       (* 0x02a8: ushr v11.2d, v11.2d, #6 *)
  0x9b197efa;       (* 0x02ac: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x02b0: smulh x23, x23, x25 *)
  0xad7c406f;       (* 0x02b4: ldp q15, q16, [x3, #-128] *)
  0xa93c6858;       (* 0x02b8: stp x24, x26, [x2, #-64] *)
  0x6f7a15eb;       (* 0x02bc: usra v11.2d, v15.2d, #6 *)
  0xa93d5c56;       (* 0x02c0: stp x22, x23, [x2, #-48] *)
  0xcb150236;       (* 0x02c4: sub x22, x17, x21 *)
  0x6eeb84c6;       (* 0x02c8: sub v6.2d, v6.2d, v11.2d *)
  0xcb0c0137;       (* 0x02cc: sub x23, x9, x12 *)
  0xd37ffaf7;       (* 0x02d0: lsl x23, x23, #1 *)
  0xad7d3c6b;       (* 0x02d4: ldp q11, q15, [x3, #-96] *)
  0x9b177ed8;       (* 0x02d8: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x02dc: smulh x22, x22, x23 *)
  0x6f7a156c;       (* 0x02e0: usra v12.2d, v11.2d, #6 *)
  0xcb1001b7;       (* 0x02e4: sub x23, x13, x16 *)
  0xcb0800b9;       (* 0x02e8: sub x25, x5, x8 *)
  0xad7e446b;       (* 0x02ec: ldp q11, q17, [x3, #-64] *)
  0x9b197efa;       (* 0x02f0: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x02f4: smulh x23, x23, x25 *)
  0x6f7a156e;       (* 0x02f8: usra v14.2d, v11.2d, #6 *)
  0xa93e6858;       (* 0x02fc: stp x24, x26, [x2, #-32] *)
  0xa93f5c56;       (* 0x0300: stp x22, x23, [x2, #-16] *)
  0x4eee858b;       (* 0x0304: add v11.2d, v12.2d, v14.2d *)
  0xcb140276;       (* 0x0308: sub x22, x19, x20 *)
  0xcb0b0157;       (* 0x030c: sub x23, x10, x11 *)
  0x6eeb84e7;       (* 0x0310: sub v7.2d, v7.2d, v11.2d *)
  0xd37ffaf7;       (* 0x0314: lsl x23, x23, #1 *)
  0xad7f306b;       (* 0x0318: ldp q11, q12, [x3, #-32] *)
  0x9b177ed8;       (* 0x031c: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x0320: smulh x22, x22, x23 *)
  0x6f7a156d;       (* 0x0324: usra v13.2d, v11.2d, #6 *)
  0xcb0f01d7;       (* 0x0328: sub x23, x14, x15 *)
  0xcb0700d9;       (* 0x032c: sub x25, x6, x7 *)
  0xad40386b;       (* 0x0330: ldp q11, q14, [x3] *)
  0x9b197efa;       (* 0x0334: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x0338: smulh x23, x23, x25 *)
  0x6f7a1570;       (* 0x033c: usra v16.2d, v11.2d, #6 *)
  0xa9006858;       (* 0x0340: stp x24, x26, [x2] *)
  0xa9015c56;       (* 0x0344: stp x22, x23, [x2, #16] *)
  0x4ef085ab;       (* 0x0348: add v11.2d, v13.2d, v16.2d *)
  0xcb1001d6;       (* 0x034c: sub x22, x14, x16 *)
  0xcb0800d7;       (* 0x0350: sub x23, x6, x8 *)
  0x6eeb84e7;       (* 0x0354: sub v7.2d, v7.2d, v11.2d *)
  0xd37ffaf7;       (* 0x0358: lsl x23, x23, #1 *)
  0x9b177ed8;       (* 0x035c: mul x24, x22, x23 *)
  0xad41346b;       (* 0x0360: ldp q11, q13, [x3, #32] *)
  0x9b577ed6;       (* 0x0364: smulh x22, x22, x23 *)
  0x6f7a156f;       (* 0x0368: usra v15.2d, v11.2d, #6 *)
  0xcb000297;       (* 0x036c: sub x23, x20, x0 *)
  0xcb010179;       (* 0x0370: sub x25, x11, x1 *)
  0xad42406b;       (* 0x0374: ldp q11, q16, [x3, #64] *)
  0x9b197efa;       (* 0x0378: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x037c: smulh x23, x23, x25 *)
  0x6f7a1571;       (* 0x0380: usra v17.2d, v11.2d, #6 *)
  0xa9026858;       (* 0x0384: stp x24, x26, [x2, #32] *)
  0xa9035c56;       (* 0x0388: stp x22, x23, [x2, #48] *)
  0x4ef185eb;       (* 0x038c: add v11.2d, v15.2d, v17.2d *)
  0xcb1101b6;       (* 0x0390: sub x22, x13, x17 *)
  0xcb0900b7;       (* 0x0394: sub x23, x5, x9 *)
  0x6eeb8508;       (* 0x0398: sub v8.2d, v8.2d, v11.2d *)
  0x9b177ed8;       (* 0x039c: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x03a0: smulh x22, x22, x23 *)
  0xad433c6b;       (* 0x03a4: ldp q11, q15, [x3, #96] *)
  0xcb1301b7;       (* 0x03a8: sub x23, x13, x19 *)
  0xcb0a00b9;       (* 0x03ac: sub x25, x5, x10 *)
  0x6f7a156c;       (* 0x03b0: usra v12.2d, v11.2d, #6 *)
  0x9b197efa;       (* 0x03b4: mul x26, x23, x25 *)
  0xad44446b;       (* 0x03b8: ldp q11, q17, [x3, #128] *)
  0x9b597ef7;       (* 0x03bc: smulh x23, x23, x25 *)
  0xa9046858;       (* 0x03c0: stp x24, x26, [x2, #64] *)
  0x6f7a156e;       (* 0x03c4: usra v14.2d, v11.2d, #6 *)
  0xa9055c56;       (* 0x03c8: stp x22, x23, [x2, #80] *)
  0xcb000276;       (* 0x03cc: sub x22, x19, x0 *)
  0x4eee858b;       (* 0x03d0: add v11.2d, v12.2d, v14.2d *)
  0xcb010157;       (* 0x03d4: sub x23, x10, x1 *)
  0xd37ffaf7;       (* 0x03d8: lsl x23, x23, #1 *)
  0x6eeb8508;       (* 0x03dc: sub v8.2d, v8.2d, v11.2d *)
  0x9b177ed8;       (* 0x03e0: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x03e4: smulh x22, x22, x23 *)
  0xad45306b;       (* 0x03e8: ldp q11, q12, [x3, #160] *)
  0xcb1101d7;       (* 0x03ec: sub x23, x14, x17 *)
  0xcb0900d9;       (* 0x03f0: sub x25, x6, x9 *)
  0x6f7a156d;       (* 0x03f4: usra v13.2d, v11.2d, #6 *)
  0x9b197efa;       (* 0x03f8: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x03fc: smulh x23, x23, x25 *)
  0xad46386b;       (* 0x0400: ldp q11, q14, [x3, #192] *)
  0xa9066858;       (* 0x0404: stp x24, x26, [x2, #96] *)
  0xa9075c56;       (* 0x0408: stp x22, x23, [x2, #112] *)
  0x6f7a1570;       (* 0x040c: usra v16.2d, v11.2d, #6 *)
  0xcb150296;       (* 0x0410: sub x22, x20, x21 *)
  0x4eee858b;       (* 0x0414: add v11.2d, v12.2d, v14.2d *)
  0xcb0c0177;       (* 0x0418: sub x23, x11, x12 *)
  0xd37ffaf7;       (* 0x041c: lsl x23, x23, #1 *)
  0x4ef085ac;       (* 0x0420: add v12.2d, v13.2d, v16.2d *)
  0x9b177ed8;       (* 0x0424: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x0428: smulh x22, x22, x23 *)
  0x6eec8529;       (* 0x042c: sub v9.2d, v9.2d, v12.2d *)
  0xcb1001f7;       (* 0x0430: sub x23, x15, x16 *)
  0xcb0800f9;       (* 0x0434: sub x25, x7, x8 *)
  0xad47346c;       (* 0x0438: ldp q12, q13, [x3, #224] *)
  0x9b197efa;       (* 0x043c: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x0440: smulh x23, x23, x25 *)
  0x6f7a158f;       (* 0x0444: usra v15.2d, v12.2d, #6 *)
  0xa9086858;       (* 0x0448: stp x24, x26, [x2, #128] *)
  0xa9095c56;       (* 0x044c: stp x22, x23, [x2, #144] *)
  0x4eed856b;       (* 0x0450: add v11.2d, v11.2d, v13.2d *)
  0xcb1401b6;       (* 0x0454: sub x22, x13, x20 *)
  0xcb0b00b7;       (* 0x0458: sub x23, x5, x11 *)
  0xad48346c;       (* 0x045c: ldp q12, q13, [x3, #256] *)
  0x9b177ed8;       (* 0x0460: mul x24, x22, x23 *)
  0x6f7a1591;       (* 0x0464: usra v17.2d, v12.2d, #6 *)
  0x9b577ed6;       (* 0x0468: smulh x22, x22, x23 *)
  0xcb1501b7;       (* 0x046c: sub x23, x13, x21 *)
  0x4eed856b;       (* 0x0470: add v11.2d, v11.2d, v13.2d *)
  0xcb0c00b9;       (* 0x0474: sub x25, x5, x12 *)
  0x9b197efa;       (* 0x0478: mul x26, x23, x25 *)
  0x4ef185ec;       (* 0x047c: add v12.2d, v15.2d, v17.2d *)
  0x9b597ef7;       (* 0x0480: smulh x23, x23, x25 *)
  0xa90a6858;       (* 0x0484: stp x24, x26, [x2, #160] *)
  0x6eec8529;       (* 0x0488: sub v9.2d, v9.2d, v12.2d *)
  0xa90b5c56;       (* 0x048c: stp x22, x23, [x2, #176] *)
  0xcb0002b6;       (* 0x0490: sub x22, x21, x0 *)
  0x4eca796c;       (* 0x0494: zip2 v12.2d, v11.2d, v10.2d *)
  0xcb010197;       (* 0x0498: sub x23, x12, x1 *)
  0xd37ffaf7;       (* 0x049c: lsl x23, x23, #1 *)
  0x6ef8458c;       (* 0x04a0: ushl v12.2d, v12.2d, v24.2d *)
  0x9b177ed8;       (* 0x04a4: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x04a8: smulh x22, x22, x23 *)
  0x6eec84c6;       (* 0x04ac: sub v6.2d, v6.2d, v12.2d *)
  0xcb1401d7;       (* 0x04b0: sub x23, x14, x20 *)
  0x4eea856a;       (* 0x04b4: add v10.2d, v11.2d, v10.2d *)
  0xcb0b00d9;       (* 0x04b8: sub x25, x6, x11 *)
  0x9b197efa;       (* 0x04bc: mul x26, x23, x25 *)
  0x6eea84a5;       (* 0x04c0: sub v5.2d, v5.2d, v10.2d *)
  0x9b597ef7;       (* 0x04c4: smulh x23, x23, x25 *)
  0xa90c6858;       (* 0x04c8: stp x24, x26, [x2, #192] *)
  0x4e3f1cca;       (* 0x04cc: and v10.16b, v6.16b, v31.16b *)
  0xa90d5c56;       (* 0x04d0: stp x22, x23, [x2, #208] *)
  0xcb1301d6;       (* 0x04d4: sub x22, x14, x19 *)
  0x4e3f1ceb;       (* 0x04d8: and v11.16b, v7.16b, v31.16b *)
  0xcb0a00d7;       (* 0x04dc: sub x23, x6, x10 *)
  0xd37ffaf7;       (* 0x04e0: lsl x23, x23, #1 *)
  0x4e3f1d0c;       (* 0x04e4: and v12.16b, v8.16b, v31.16b *)
  0x9b177ed8;       (* 0x04e8: mul x24, x22, x23 *)
  0x9b577ed6;       (* 0x04ec: smulh x22, x22, x23 *)
  0x4e3e1d2d;       (* 0x04f0: and v13.16b, v9.16b, v30.16b *)
  0xcb1301f7;       (* 0x04f4: sub x23, x15, x19 *)
  0xcb0a00f9;       (* 0x04f8: sub x25, x7, x10 *)
  0x4e3d1cae;       (* 0x04fc: and v14.16b, v5.16b, v29.16b *)
  0x9b197efa;       (* 0x0500: mul x26, x23, x25 *)
  0x9b597ef7;       (* 0x0504: smulh x23, x23, x25 *)
  0x6f4604c6;       (* 0x0508: ushr v6.2d, v6.2d, #58 *)
  0xa90e6858;       (* 0x050c: stp x24, x26, [x2, #224] *)
  0x6f4604e7;       (* 0x0510: ushr v7.2d, v7.2d, #58 *)
  0xa90f5c56;       (* 0x0514: stp x22, x23, [x2, #240] *)
  0xcb1101f6;       (* 0x0518: sub x22, x15, x17 *)
  0x6f460508;       (* 0x051c: ushr v8.2d, v8.2d, #58 *)
  0xcb0900f7;       (* 0x0520: sub x23, x7, x9 *)
  0x9b177ed8;       (* 0x0524: mul x24, x22, x23 *)
  0x6efc4529;       (* 0x0528: ushl v9.2d, v9.2d, v28.2d *)
  0x9b577ed6;       (* 0x052c: smulh x22, x22, x23 *)
  0xcb110211;       (* 0x0530: sub x17, x16, x17 *)
  0x6f4604a5;       (* 0x0534: ushr v5.2d, v5.2d, #58 *)
  0xcb090109;       (* 0x0538: sub x9, x8, x9 *)
  0x9b097e37;       (* 0x053c: mul x23, x17, x9 *)
  0x6e054125;       (* 0x0540: ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b497e29;       (* 0x0544: smulh x9, x17, x9 *)
  0xa9105c58;       (* 0x0548: stp x24, x23, [x2, #256] *)
  0x4ee58545;       (* 0x054c: add v5.2d, v10.2d, v5.2d *)
  0xa9112456;       (* 0x0550: stp x22, x9, [x2, #272] *)
  0xcb0001a0;       (* 0x0554: sub x0, x13, x0 *)
  0x4ee68566;       (* 0x0558: add v6.2d, v11.2d, v6.2d *)
  0xcb0100a1;       (* 0x055c: sub x1, x5, x1 *)
  0x4ee78587;       (* 0x0560: add v7.2d, v12.2d, v7.2d *)
  0x9b017c05;       (* 0x0564: mul x5, x0, x1 *)
  0x9b417c00;       (* 0x0568: smulh x0, x0, x1 *)
  0x4ee885a8;       (* 0x056c: add v8.2d, v13.2d, v8.2d *)
  0xcb1501c1;       (* 0x0570: sub x1, x14, x21 *)
  0xcb0c00c6;       (* 0x0574: sub x6, x6, x12 *)
  0x4ee985c9;       (* 0x0578: add v9.2d, v14.2d, v9.2d *)
  0xd37ff8c6;       (* 0x057c: lsl x6, x6, #1 *)
  0x9b067c29;       (* 0x0580: mul x9, x1, x6 *)
  0x4f4354a5;       (* 0x0584: shl v5.2d, v5.2d, #3 *)
  0x9b467c21;       (* 0x0588: smulh x1, x1, x6 *)
  0xa9122445;       (* 0x058c: stp x5, x9, [x2, #288] *)
  0x4f4354c6;       (* 0x0590: shl v6.2d, v6.2d, #3 *)
  0xa9130440;       (* 0x0594: stp x0, x1, [x2, #304] *)
  0xcb130200;       (* 0x0598: sub x0, x16, x19 *)
  0x4f4354e7;       (* 0x059c: shl v7.2d, v7.2d, #3 *)
  0xcb0a0101;       (* 0x05a0: sub x1, x8, x10 *)
  0xd37ff821;       (* 0x05a4: lsl x1, x1, #1 *)
  0x4f435508;       (* 0x05a8: shl v8.2d, v8.2d, #3 *)
  0x9b017c05;       (* 0x05ac: mul x5, x0, x1 *)
  0x4f435529;       (* 0x05b0: shl v9.2d, v9.2d, #3 *)
  0x9b417c00;       (* 0x05b4: smulh x0, x0, x1 *)
  0xcb1401e1;       (* 0x05b8: sub x1, x15, x20 *)
  0xad001885;       (* 0x05bc: stp q5, q6, [x4] *)
  0xcb0b00e6;       (* 0x05c0: sub x6, x7, x11 *)
  0x9b067c27;       (* 0x05c4: mul x7, x1, x6 *)
  0xad012087;       (* 0x05c8: stp q7, q8, [x4, #32] *)
  0x9b467c21;       (* 0x05cc: smulh x1, x1, x6 *)
  0xa9141c45;       (* 0x05d0: stp x5, x7, [x2, #320] *)
  0x3d801089;       (* 0x05d4: str q9, [x4, #64] *)
  0xa9150440;       (* 0x05d8: stp x0, x1, [x2, #336] *)
  0x540004a1;       (* 0x05dc: b.ne 670 <Lp521_jscalarmul_alt_kp_n1_1> // b.any *)
  0xad402f6a;       (* 0x05e0: ldp q10, q11, [x27] *)
  0xad41376c;       (* 0x05e4: ldp q12, q13, [x27, #32] *)
  0x3dc0136e;       (* 0x05e8: ldr q14, [x27, #64] *)
  0x4f4154a5;       (* 0x05ec: shl v5.2d, v5.2d, #1 *)
  0x4eea84a5;       (* 0x05f0: add v5.2d, v5.2d, v10.2d *)
  0x4f4154c6;       (* 0x05f4: shl v6.2d, v6.2d, #1 *)
  0x4eeb84c6;       (* 0x05f8: add v6.2d, v6.2d, v11.2d *)
  0x4f4154e7;       (* 0x05fc: shl v7.2d, v7.2d, #1 *)
  0x4eec84e7;       (* 0x0600: add v7.2d, v7.2d, v12.2d *)
  0x4f415508;       (* 0x0604: shl v8.2d, v8.2d, #1 *)
  0x4eed8508;       (* 0x0608: add v8.2d, v8.2d, v13.2d *)
  0x4f415529;       (* 0x060c: shl v9.2d, v9.2d, #1 *)
  0x4eee8529;       (* 0x0610: add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;       (* 0x0614: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0618: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x061c: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x0620: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x0624: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x0628: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x062c: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x0630: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x0634: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x0638: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x063c: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x0640: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x0644: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x0648: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x064c: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x0650: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x0654: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x0658: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x065c: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x0660: add v5.2d, v12.2d, v5.2d *)
  0xad02b485;       (* 0x0664: stp q5, q13, [x4, #80] *)
  0xad03ac8e;       (* 0x0668: stp q14, q11, [x4, #112] *)
  0x3d802487;       (* 0x066c: str q7, [x4, #144] *)
  0xd2760042;       (* 0x0670: eor x2, x2, #0x400 *)
  0xd65f03c0;       (* 0x0674: ret *)
  0xd503201f;       (* 0x0678: nop *)
  0xd503201f;       (* 0x067c: nop *)
  0xd2760043;       (* 0x0680: eor x3, x2, #0x400 *)
  0xad749865;       (* 0x0684: ldp q5, q6, [x3, #-368] *)
  0xad75a067;       (* 0x0688: ldp q7, q8, [x3, #-336] *)
  0xad76a869;       (* 0x068c: ldp q9, q10, [x3, #-304] *)
  0xad77b06b;       (* 0x0690: ldp q11, q12, [x3, #-272] *)
  0x3cd1006d;       (* 0x0694: ldur q13, [x3, #-240] *)
  0x6f7a04a5;       (* 0x0698: ushr v5.2d, v5.2d, #6 *)
  0x4ee684a5;       (* 0x069c: add v5.2d, v5.2d, v6.2d *)
  0x6f7a04e7;       (* 0x06a0: ushr v7.2d, v7.2d, #6 *)
  0x4ee884e7;       (* 0x06a4: add v7.2d, v7.2d, v8.2d *)
  0x6f7a0529;       (* 0x06a8: ushr v9.2d, v9.2d, #6 *)
  0x4eea8529;       (* 0x06ac: add v9.2d, v9.2d, v10.2d *)
  0x6f7a056b;       (* 0x06b0: ushr v11.2d, v11.2d, #6 *)
  0x4eec856b;       (* 0x06b4: add v11.2d, v11.2d, v12.2d *)
  0xa9401825;       (* 0x06b8: ldp x5, x6, [x1] *)
  0xa9412027;       (* 0x06bc: ldp x7, x8, [x1, #16] *)
  0x6ef745ae;       (* 0x06c0: ushl v14.2d, v13.2d, v23.2d *)
  0xa9422829;       (* 0x06c4: ldp x9, x10, [x1, #32] *)
  0x4ef9bdce;       (* 0x06c8: addp v14.2d, v14.2d, v25.2d *)
  0xa943302b;       (* 0x06cc: ldp x11, x12, [x1, #48] *)
  0xf9402021;       (* 0x06d0: ldr x1, [x1, #64] *)
  0x4ed979ad;       (* 0x06d4: zip2 v13.2d, v13.2d, v25.2d *)
  0x9b057cad;       (* 0x06d8: mul x13, x5, x5 *)
  0x4eee856b;       (* 0x06dc: add v11.2d, v11.2d, v14.2d *)
  0x9bc57cae;       (* 0x06e0: umulh x14, x5, x5 *)
  0x9b067ccf;       (* 0x06e4: mul x15, x6, x6 *)
  0x4eeb852f;       (* 0x06e8: add v15.2d, v9.2d, v11.2d *)
  0x9bc67cd0;       (* 0x06ec: umulh x16, x6, x6 *)
  0x4ee984e7;       (* 0x06f0: add v7.2d, v7.2d, v9.2d *)
  0xa9293c4d;       (* 0x06f4: stp x13, x15, [x2, #-368] *)
  0xa92a404e;       (* 0x06f8: stp x14, x16, [x2, #-352] *)
  0x4eeb84e7;       (* 0x06fc: add v7.2d, v7.2d, v11.2d *)
  0x9b077ced;       (* 0x0700: mul x13, x7, x7 *)
  0x4ee784a5;       (* 0x0704: add v5.2d, v5.2d, v7.2d *)
  0x9bc77cee;       (* 0x0708: umulh x14, x7, x7 *)
  0x9b087d0f;       (* 0x070c: mul x15, x8, x8 *)
  0x4ee5bca9;       (* 0x0710: addp v9.2d, v5.2d, v5.2d *)
  0x9bc87d10;       (* 0x0714: umulh x16, x8, x8 *)
  0x6e1940a5;       (* 0x0718: ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa92b3c4d;       (* 0x071c: stp x13, x15, [x2, #-336] *)
  0xa92c404e;       (* 0x0720: stp x14, x16, [x2, #-320] *)
  0x4ee58525;       (* 0x0724: add v5.2d, v9.2d, v5.2d *)
  0x9b097d2d;       (* 0x0728: mul x13, x9, x9 *)
  0x4efb84a5;       (* 0x072c: add v5.2d, v5.2d, v27.2d *)
  0x9bc97d2e;       (* 0x0730: umulh x14, x9, x9 *)
  0x9b0a7d4f;       (* 0x0734: mul x15, x10, x10 *)
  0x4ee784a7;       (* 0x0738: add v7.2d, v5.2d, v7.2d *)
  0x9bca7d50;       (* 0x073c: umulh x16, x10, x10 *)
  0xa92d3c4d;       (* 0x0740: stp x13, x15, [x2, #-304] *)
  0x4ee684e6;       (* 0x0744: add v6.2d, v7.2d, v6.2d *)
  0xa92e404e;       (* 0x0748: stp x14, x16, [x2, #-288] *)
  0x4eef84a7;       (* 0x074c: add v7.2d, v5.2d, v15.2d *)
  0x9b0b7d6d;       (* 0x0750: mul x13, x11, x11 *)
  0x9bcb7d6e;       (* 0x0754: umulh x14, x11, x11 *)
  0x4ee884e7;       (* 0x0758: add v7.2d, v7.2d, v8.2d *)
  0x9b0c7d8f;       (* 0x075c: mul x15, x12, x12 *)
  0x4eeb84a8;       (* 0x0760: add v8.2d, v5.2d, v11.2d *)
  0x9bcc7d90;       (* 0x0764: umulh x16, x12, x12 *)
  0xa92f3c4d;       (* 0x0768: stp x13, x15, [x2, #-272] *)
  0x4eea8508;       (* 0x076c: add v8.2d, v8.2d, v10.2d *)
  0xa930404e;       (* 0x0770: stp x14, x16, [x2, #-256] *)
  0x4eee84a9;       (* 0x0774: add v9.2d, v5.2d, v14.2d *)
  0x9b017c2d;       (* 0x0778: mul x13, x1, x1 *)
  0x9bc17c2e;       (* 0x077c: umulh x14, x1, x1 *)
  0x4eec8529;       (* 0x0780: add v9.2d, v9.2d, v12.2d *)
  0xa931384d;       (* 0x0784: stp x13, x14, [x2, #-240] *)
  0x4efa8529;       (* 0x0788: add v9.2d, v9.2d, v26.2d *)
  0xcb0100cd;       (* 0x078c: sub x13, x6, x1 *)
  0xd37ff9ae;       (* 0x0790: lsl x14, x13, #1 *)
  0x4ed938a5;       (* 0x0794: zip1 v5.2d, v5.2d, v25.2d *)
  0x9b0e7daf;       (* 0x0798: mul x15, x13, x14 *)
  0x4eed84a5;       (* 0x079c: add v5.2d, v5.2d, v13.2d *)
  0x9b4e7dad;       (* 0x07a0: smulh x13, x13, x14 *)
  0xcb0b012e;       (* 0x07a4: sub x14, x9, x11 *)
  0x4f7d1406;       (* 0x07a8: ssra v6.2d, v0.2d, #3 *)
  0x9b0e7dd0;       (* 0x07ac: mul x16, x14, x14 *)
  0x4f7d1427;       (* 0x07b0: ssra v7.2d, v1.2d, #3 *)
  0x9b4e7dce;       (* 0x07b4: smulh x14, x14, x14 *)
  0xa932404f;       (* 0x07b8: stp x15, x16, [x2, #-224] *)
  0x4f7d1448;       (* 0x07bc: ssra v8.2d, v2.2d, #3 *)
  0xa933384d;       (* 0x07c0: stp x13, x14, [x2, #-208] *)
  0x4f7d1469;       (* 0x07c4: ssra v9.2d, v3.2d, #3 *)
  0xcb0c00ed;       (* 0x07c8: sub x13, x7, x12 *)
  0xd37ff9ae;       (* 0x07cc: lsl x14, x13, #1 *)
  0x4f7d1485;       (* 0x07d0: ssra v5.2d, v4.2d, #3 *)
  0x9b0e7daf;       (* 0x07d4: mul x15, x13, x14 *)
  0x9b4e7dad;       (* 0x07d8: smulh x13, x13, x14 *)
  0xad492c6a;       (* 0x07dc: ldp q10, q11, [x3, #288] *)
  0xcb0100ee;       (* 0x07e0: sub x14, x7, x1 *)
  0xad4a346c;       (* 0x07e4: ldp q12, q13, [x3, #320] *)
  0x9b0e7dd0;       (* 0x07e8: mul x16, x14, x14 *)
  0x9b4e7dce;       (* 0x07ec: smulh x14, x14, x14 *)
  0x6f7a054a;       (* 0x07f0: ushr v10.2d, v10.2d, #6 *)
  0xa934404f;       (* 0x07f4: stp x15, x16, [x2, #-192] *)
  0x6f7a158a;       (* 0x07f8: usra v10.2d, v12.2d, #6 *)
  0xa935384d;       (* 0x07fc: stp x13, x14, [x2, #-176] *)
  0xcb0b010d;       (* 0x0800: sub x13, x8, x11 *)
  0x4eed856b;       (* 0x0804: add v11.2d, v11.2d, v13.2d *)
  0xd37ff9ae;       (* 0x0808: lsl x14, x13, #1 *)
  0x4eebbd4a;       (* 0x080c: addp v10.2d, v10.2d, v11.2d *)
  0x9b0e7daf;       (* 0x0810: mul x15, x13, x14 *)
  0x9b4e7dad;       (* 0x0814: smulh x13, x13, x14 *)
  0xad79306b;       (* 0x0818: ldp q11, q12, [x3, #-224] *)
  0xcb0c010e;       (* 0x081c: sub x14, x8, x12 *)
  0x6f7a056b;       (* 0x0820: ushr v11.2d, v11.2d, #6 *)
  0xd37ff9d0;       (* 0x0824: lsl x16, x14, #1 *)
  0x9b107dd1;       (* 0x0828: mul x17, x14, x16 *)
  0xad7a386d;       (* 0x082c: ldp q13, q14, [x3, #-192] *)
  0x9b507dce;       (* 0x0830: smulh x14, x14, x16 *)
  0x6f7a15ab;       (* 0x0834: usra v11.2d, v13.2d, #6 *)
  0xa936444f;       (* 0x0838: stp x15, x17, [x2, #-160] *)
  0xa937384d;       (* 0x083c: stp x13, x14, [x2, #-144] *)
  0x6eeb84c6;       (* 0x0840: sub v6.2d, v6.2d, v11.2d *)
  0xcb0a012d;       (* 0x0844: sub x13, x9, x10 *)
  0xad7b346b;       (* 0x0848: ldp q11, q13, [x3, #-160] *)
  0xd37ff9ae;       (* 0x084c: lsl x14, x13, #1 *)
  0x9b0e7daf;       (* 0x0850: mul x15, x13, x14 *)
  0x6f7a056b;       (* 0x0854: ushr v11.2d, v11.2d, #6 *)
  0x9b4e7dad;       (* 0x0858: smulh x13, x13, x14 *)
  0xcb0600ae;       (* 0x085c: sub x14, x5, x6 *)
  0xad7c406f;       (* 0x0860: ldp q15, q16, [x3, #-128] *)
  0x9b0e7dd0;       (* 0x0864: mul x16, x14, x14 *)
  0x6f7a15eb;       (* 0x0868: usra v11.2d, v15.2d, #6 *)
  0x9b4e7dce;       (* 0x086c: smulh x14, x14, x14 *)
  0xa938404f;       (* 0x0870: stp x15, x16, [x2, #-128] *)
  0x6eeb84c6;       (* 0x0874: sub v6.2d, v6.2d, v11.2d *)
  0xa939384d;       (* 0x0878: stp x13, x14, [x2, #-112] *)
  0xad7d3c6b;       (* 0x087c: ldp q11, q15, [x3, #-96] *)
  0xcb0700ad;       (* 0x0880: sub x13, x5, x7 *)
  0x9b0d7dae;       (* 0x0884: mul x14, x13, x13 *)
  0x6f7a156c;       (* 0x0888: usra v12.2d, v11.2d, #6 *)
  0x9b4d7dad;       (* 0x088c: smulh x13, x13, x13 *)
  0xad7e446b;       (* 0x0890: ldp q11, q17, [x3, #-64] *)
  0xcb0c014f;       (* 0x0894: sub x15, x10, x12 *)
  0xd37ff9f0;       (* 0x0898: lsl x16, x15, #1 *)
  0x6f7a156e;       (* 0x089c: usra v14.2d, v11.2d, #6 *)
  0x9b107df1;       (* 0x08a0: mul x17, x15, x16 *)
  0x4eee858b;       (* 0x08a4: add v11.2d, v12.2d, v14.2d *)
  0x9b507def;       (* 0x08a8: smulh x15, x15, x16 *)
  0xa93a444e;       (* 0x08ac: stp x14, x17, [x2, #-96] *)
  0x6eeb84e7;       (* 0x08b0: sub v7.2d, v7.2d, v11.2d *)
  0xa93b3c4d;       (* 0x08b4: stp x13, x15, [x2, #-80] *)
  0xad7f306b;       (* 0x08b8: ldp q11, q12, [x3, #-32] *)
  0xcb01010d;       (* 0x08bc: sub x13, x8, x1 *)
  0xd37ff9ae;       (* 0x08c0: lsl x14, x13, #1 *)
  0x6f7a156d;       (* 0x08c4: usra v13.2d, v11.2d, #6 *)
  0x9b0e7daf;       (* 0x08c8: mul x15, x13, x14 *)
  0xad40386b;       (* 0x08cc: ldp q11, q14, [x3] *)
  0x9b4e7dad;       (* 0x08d0: smulh x13, x13, x14 *)
  0xcb01012e;       (* 0x08d4: sub x14, x9, x1 *)
  0x6f7a1570;       (* 0x08d8: usra v16.2d, v11.2d, #6 *)
  0x9b0e7dd0;       (* 0x08dc: mul x16, x14, x14 *)
  0x4ef085ab;       (* 0x08e0: add v11.2d, v13.2d, v16.2d *)
  0x9b4e7dce;       (* 0x08e4: smulh x14, x14, x14 *)
  0xa93c404f;       (* 0x08e8: stp x15, x16, [x2, #-64] *)
  0x6eeb84e7;       (* 0x08ec: sub v7.2d, v7.2d, v11.2d *)
  0xa93d384d;       (* 0x08f0: stp x13, x14, [x2, #-48] *)
  0xcb0c012d;       (* 0x08f4: sub x13, x9, x12 *)
  0xad41346b;       (* 0x08f8: ldp q11, q13, [x3, #32] *)
  0xd37ff9ae;       (* 0x08fc: lsl x14, x13, #1 *)
  0x6f7a156f;       (* 0x0900: usra v15.2d, v11.2d, #6 *)
  0x9b0e7daf;       (* 0x0904: mul x15, x13, x14 *)
  0x9b4e7dad;       (* 0x0908: smulh x13, x13, x14 *)
  0xad42406b;       (* 0x090c: ldp q11, q16, [x3, #64] *)
  0xcb0800ae;       (* 0x0910: sub x14, x5, x8 *)
  0x6f7a1571;       (* 0x0914: usra v17.2d, v11.2d, #6 *)
  0x9b0e7dd0;       (* 0x0918: mul x16, x14, x14 *)
  0x9b4e7dce;       (* 0x091c: smulh x14, x14, x14 *)
  0x4ef185eb;       (* 0x0920: add v11.2d, v15.2d, v17.2d *)
  0xa93e404f;       (* 0x0924: stp x15, x16, [x2, #-32] *)
  0x6eeb8508;       (* 0x0928: sub v8.2d, v8.2d, v11.2d *)
  0xa93f384d;       (* 0x092c: stp x13, x14, [x2, #-16] *)
  0xcb0b014d;       (* 0x0930: sub x13, x10, x11 *)
  0xad433c6b;       (* 0x0934: ldp q11, q15, [x3, #96] *)
  0xd37ff9ae;       (* 0x0938: lsl x14, x13, #1 *)
  0x6f7a156c;       (* 0x093c: usra v12.2d, v11.2d, #6 *)
  0x9b0e7daf;       (* 0x0940: mul x15, x13, x14 *)
  0x9b4e7dad;       (* 0x0944: smulh x13, x13, x14 *)
  0xad44446b;       (* 0x0948: ldp q11, q17, [x3, #128] *)
  0xcb0700ce;       (* 0x094c: sub x14, x6, x7 *)
  0x6f7a156e;       (* 0x0950: usra v14.2d, v11.2d, #6 *)
  0x9b0e7dd0;       (* 0x0954: mul x16, x14, x14 *)
  0x9b4e7dce;       (* 0x0958: smulh x14, x14, x14 *)
  0x4eee858b;       (* 0x095c: add v11.2d, v12.2d, v14.2d *)
  0xa900404f;       (* 0x0960: stp x15, x16, [x2] *)
  0x6eeb8508;       (* 0x0964: sub v8.2d, v8.2d, v11.2d *)
  0xa901384d;       (* 0x0968: stp x13, x14, [x2, #16] *)
  0xcb0800cd;       (* 0x096c: sub x13, x6, x8 *)
  0xad45306b;       (* 0x0970: ldp q11, q12, [x3, #160] *)
  0xd37ff9ae;       (* 0x0974: lsl x14, x13, #1 *)
  0x9b0e7daf;       (* 0x0978: mul x15, x13, x14 *)
  0x6f7a156d;       (* 0x097c: usra v13.2d, v11.2d, #6 *)
  0x9b4e7dad;       (* 0x0980: smulh x13, x13, x14 *)
  0xad46386b;       (* 0x0984: ldp q11, q14, [x3, #192] *)
  0xcb01016e;       (* 0x0988: sub x14, x11, x1 *)
  0x9b0e7dd0;       (* 0x098c: mul x16, x14, x14 *)
  0x6f7a1570;       (* 0x0990: usra v16.2d, v11.2d, #6 *)
  0x9b4e7dce;       (* 0x0994: smulh x14, x14, x14 *)
  0x4eee858b;       (* 0x0998: add v11.2d, v12.2d, v14.2d *)
  0xa902404f;       (* 0x099c: stp x15, x16, [x2, #32] *)
  0xa903384d;       (* 0x09a0: stp x13, x14, [x2, #48] *)
  0x4ef085ac;       (* 0x09a4: add v12.2d, v13.2d, v16.2d *)
  0xcb0900ad;       (* 0x09a8: sub x13, x5, x9 *)
  0x6eec8529;       (* 0x09ac: sub v9.2d, v9.2d, v12.2d *)
  0x9b0d7dae;       (* 0x09b0: mul x14, x13, x13 *)
  0x9b4d7dad;       (* 0x09b4: smulh x13, x13, x13 *)
  0xad47346c;       (* 0x09b8: ldp q12, q13, [x3, #224] *)
  0xcb0a00af;       (* 0x09bc: sub x15, x5, x10 *)
  0x6f7a158f;       (* 0x09c0: usra v15.2d, v12.2d, #6 *)
  0x9b0f7df0;       (* 0x09c4: mul x16, x15, x15 *)
  0x9b4f7def;       (* 0x09c8: smulh x15, x15, x15 *)
  0x4eed856b;       (* 0x09cc: add v11.2d, v11.2d, v13.2d *)
  0xa904404e;       (* 0x09d0: stp x14, x16, [x2, #64] *)
  0xad48346c;       (* 0x09d4: ldp q12, q13, [x3, #256] *)
  0xa9053c4d;       (* 0x09d8: stp x13, x15, [x2, #80] *)
  0xcb01014d;       (* 0x09dc: sub x13, x10, x1 *)
  0x6f7a1591;       (* 0x09e0: usra v17.2d, v12.2d, #6 *)
  0xd37ff9ae;       (* 0x09e4: lsl x14, x13, #1 *)
  0x4eed856b;       (* 0x09e8: add v11.2d, v11.2d, v13.2d *)
  0x9b0e7daf;       (* 0x09ec: mul x15, x13, x14 *)
  0x9b4e7dad;       (* 0x09f0: smulh x13, x13, x14 *)
  0x4ef185ec;       (* 0x09f4: add v12.2d, v15.2d, v17.2d *)
  0xcb0900ce;       (* 0x09f8: sub x14, x6, x9 *)
  0x6eec8529;       (* 0x09fc: sub v9.2d, v9.2d, v12.2d *)
  0x9b0e7dd0;       (* 0x0a00: mul x16, x14, x14 *)
  0x9b4e7dce;       (* 0x0a04: smulh x14, x14, x14 *)
  0x4eca796c;       (* 0x0a08: zip2 v12.2d, v11.2d, v10.2d *)
  0xa906404f;       (* 0x0a0c: stp x15, x16, [x2, #96] *)
  0xa907384d;       (* 0x0a10: stp x13, x14, [x2, #112] *)
  0x6ef8458c;       (* 0x0a14: ushl v12.2d, v12.2d, v24.2d *)
  0xcb0c016d;       (* 0x0a18: sub x13, x11, x12 *)
  0x6eec84c6;       (* 0x0a1c: sub v6.2d, v6.2d, v12.2d *)
  0xd37ff9ae;       (* 0x0a20: lsl x14, x13, #1 *)
  0x9b0e7daf;       (* 0x0a24: mul x15, x13, x14 *)
  0x4eea856a;       (* 0x0a28: add v10.2d, v11.2d, v10.2d *)
  0x9b4e7dad;       (* 0x0a2c: smulh x13, x13, x14 *)
  0x6eea84a5;       (* 0x0a30: sub v5.2d, v5.2d, v10.2d *)
  0xcb0800ee;       (* 0x0a34: sub x14, x7, x8 *)
  0x9b0e7dd0;       (* 0x0a38: mul x16, x14, x14 *)
  0x4e3f1cca;       (* 0x0a3c: and v10.16b, v6.16b, v31.16b *)
  0x9b4e7dce;       (* 0x0a40: smulh x14, x14, x14 *)
  0x4e3f1ceb;       (* 0x0a44: and v11.16b, v7.16b, v31.16b *)
  0xa908404f;       (* 0x0a48: stp x15, x16, [x2, #128] *)
  0xa909384d;       (* 0x0a4c: stp x13, x14, [x2, #144] *)
  0x4e3f1d0c;       (* 0x0a50: and v12.16b, v8.16b, v31.16b *)
  0xcb0b00ad;       (* 0x0a54: sub x13, x5, x11 *)
  0x4e3e1d2d;       (* 0x0a58: and v13.16b, v9.16b, v30.16b *)
  0x9b0d7dae;       (* 0x0a5c: mul x14, x13, x13 *)
  0x9b4d7dad;       (* 0x0a60: smulh x13, x13, x13 *)
  0x4e3d1cae;       (* 0x0a64: and v14.16b, v5.16b, v29.16b *)
  0xcb0c00af;       (* 0x0a68: sub x15, x5, x12 *)
  0x6f4604c6;       (* 0x0a6c: ushr v6.2d, v6.2d, #58 *)
  0x9b0f7df0;       (* 0x0a70: mul x16, x15, x15 *)
  0x9b4f7def;       (* 0x0a74: smulh x15, x15, x15 *)
  0x6f4604e7;       (* 0x0a78: ushr v7.2d, v7.2d, #58 *)
  0xa90a404e;       (* 0x0a7c: stp x14, x16, [x2, #160] *)
  0x6f460508;       (* 0x0a80: ushr v8.2d, v8.2d, #58 *)
  0xa90b3c4d;       (* 0x0a84: stp x13, x15, [x2, #176] *)
  0xcb01018d;       (* 0x0a88: sub x13, x12, x1 *)
  0x6efc4529;       (* 0x0a8c: ushl v9.2d, v9.2d, v28.2d *)
  0xd37ff9ae;       (* 0x0a90: lsl x14, x13, #1 *)
  0x9b0e7daf;       (* 0x0a94: mul x15, x13, x14 *)
  0x6f4604a5;       (* 0x0a98: ushr v5.2d, v5.2d, #58 *)
  0x9b4e7dad;       (* 0x0a9c: smulh x13, x13, x14 *)
  0x6e054125;       (* 0x0aa0: ext v5.16b, v9.16b, v5.16b, #8 *)
  0xcb0b00ce;       (* 0x0aa4: sub x14, x6, x11 *)
  0x9b0e7dd0;       (* 0x0aa8: mul x16, x14, x14 *)
  0x4ee58545;       (* 0x0aac: add v5.2d, v10.2d, v5.2d *)
  0x9b4e7dce;       (* 0x0ab0: smulh x14, x14, x14 *)
  0x4ee68566;       (* 0x0ab4: add v6.2d, v11.2d, v6.2d *)
  0xa90c404f;       (* 0x0ab8: stp x15, x16, [x2, #192] *)
  0xa90d384d;       (* 0x0abc: stp x13, x14, [x2, #208] *)
  0x4ee78587;       (* 0x0ac0: add v7.2d, v12.2d, v7.2d *)
  0xcb0a00cd;       (* 0x0ac4: sub x13, x6, x10 *)
  0x4ee885a8;       (* 0x0ac8: add v8.2d, v13.2d, v8.2d *)
  0xd37ff9ae;       (* 0x0acc: lsl x14, x13, #1 *)
  0x9b0e7daf;       (* 0x0ad0: mul x15, x13, x14 *)
  0x4ee985c9;       (* 0x0ad4: add v9.2d, v14.2d, v9.2d *)
  0x9b4e7dad;       (* 0x0ad8: smulh x13, x13, x14 *)
  0x4f4354a5;       (* 0x0adc: shl v5.2d, v5.2d, #3 *)
  0xcb0a00ee;       (* 0x0ae0: sub x14, x7, x10 *)
  0x9b0e7dd0;       (* 0x0ae4: mul x16, x14, x14 *)
  0x4f4354c6;       (* 0x0ae8: shl v6.2d, v6.2d, #3 *)
  0x9b4e7dce;       (* 0x0aec: smulh x14, x14, x14 *)
  0x4f4354e7;       (* 0x0af0: shl v7.2d, v7.2d, #3 *)
  0xa90e404f;       (* 0x0af4: stp x15, x16, [x2, #224] *)
  0xa90f384d;       (* 0x0af8: stp x13, x14, [x2, #240] *)
  0x4f435508;       (* 0x0afc: shl v8.2d, v8.2d, #3 *)
  0xcb0900ed;       (* 0x0b00: sub x13, x7, x9 *)
  0x4f435529;       (* 0x0b04: shl v9.2d, v9.2d, #3 *)
  0x9b0d7dae;       (* 0x0b08: mul x14, x13, x13 *)
  0x9b4d7dad;       (* 0x0b0c: smulh x13, x13, x13 *)
  0xad001885;       (* 0x0b10: stp q5, q6, [x4] *)
  0xcb090109;       (* 0x0b14: sub x9, x8, x9 *)
  0xad012087;       (* 0x0b18: stp q7, q8, [x4, #32] *)
  0x9b097d2f;       (* 0x0b1c: mul x15, x9, x9 *)
  0x9b497d29;       (* 0x0b20: smulh x9, x9, x9 *)
  0x3d801089;       (* 0x0b24: str q9, [x4, #64] *)
  0xa9103c4e;       (* 0x0b28: stp x14, x15, [x2, #256] *)
  0xa911244d;       (* 0x0b2c: stp x13, x9, [x2, #272] *)
  0xcb0100a1;       (* 0x0b30: sub x1, x5, x1 *)
  0x9b017c25;       (* 0x0b34: mul x5, x1, x1 *)
  0x9b417c21;       (* 0x0b38: smulh x1, x1, x1 *)
  0xcb0c00c6;       (* 0x0b3c: sub x6, x6, x12 *)
  0xd37ff8c9;       (* 0x0b40: lsl x9, x6, #1 *)
  0x9b097ccc;       (* 0x0b44: mul x12, x6, x9 *)
  0x9b497cc6;       (* 0x0b48: smulh x6, x6, x9 *)
  0xa9123045;       (* 0x0b4c: stp x5, x12, [x2, #288] *)
  0xa9131841;       (* 0x0b50: stp x1, x6, [x2, #304] *)
  0xcb0a0101;       (* 0x0b54: sub x1, x8, x10 *)
  0xd37ff825;       (* 0x0b58: lsl x5, x1, #1 *)
  0x9b057c26;       (* 0x0b5c: mul x6, x1, x5 *)
  0x9b457c21;       (* 0x0b60: smulh x1, x1, x5 *)
  0xcb0b00e5;       (* 0x0b64: sub x5, x7, x11 *)
  0x9b057ca7;       (* 0x0b68: mul x7, x5, x5 *)
  0x9b457ca5;       (* 0x0b6c: smulh x5, x5, x5 *)
  0xa9141c46;       (* 0x0b70: stp x6, x7, [x2, #320] *)
  0xa9151441;       (* 0x0b74: stp x1, x5, [x2, #336] *)
  0x54000421;       (* 0x0b78: b.ne bfc <Lp521_jscalarmul_alt_kp_n1_2> // b.any *)
  0x912543e1;       (* 0x0b7c: add x1, sp, #0x950 *)
  0xad402c2a;       (* 0x0b80: ldp q10, q11, [x1] *)
  0xad41342c;       (* 0x0b84: ldp q12, q13, [x1, #32] *)
  0x3dc0102e;       (* 0x0b88: ldr q14, [x1, #64] *)
  0x4eea84a5;       (* 0x0b8c: add v5.2d, v5.2d, v10.2d *)
  0x4eeb84c6;       (* 0x0b90: add v6.2d, v6.2d, v11.2d *)
  0x4eec84e7;       (* 0x0b94: add v7.2d, v7.2d, v12.2d *)
  0x4eed8508;       (* 0x0b98: add v8.2d, v8.2d, v13.2d *)
  0x4eee8529;       (* 0x0b9c: add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;       (* 0x0ba0: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0ba4: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x0ba8: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x0bac: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x0bb0: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x0bb4: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x0bb8: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x0bbc: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x0bc0: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x0bc4: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x0bc8: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x0bcc: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x0bd0: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x0bd4: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x0bd8: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x0bdc: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x0be0: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x0be4: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x0be8: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x0bec: add v5.2d, v12.2d, v5.2d *)
  0xad003765;       (* 0x0bf0: stp q5, q13, [x27] *)
  0xad012f6e;       (* 0x0bf4: stp q14, q11, [x27, #32] *)
  0x3d801367;       (* 0x0bf8: str q7, [x27, #64] *)
  0xd2760042;       (* 0x0bfc: eor x2, x2, #0x400 *)
  0xd65f03c0;       (* 0x0c00: ret *)
  0xd503201f;       (* 0x0c04: nop *)
  0xd503201f;       (* 0x0c08: nop *)
  0xd503201f;       (* 0x0c0c: nop *)
  0xd503201f;       (* 0x0c10: nop *)
  0xd503201f;       (* 0x0c14: nop *)
  0xd503201f;       (* 0x0c18: nop *)
  0xd503201f;       (* 0x0c1c: nop *)
  0xd503201f;       (* 0x0c20: nop *)
  0xd503201f;       (* 0x0c24: nop *)
  0xd503201f;       (* 0x0c28: nop *)
  0xd503201f;       (* 0x0c2c: nop *)
  0xd503201f;       (* 0x0c30: nop *)
  0xd503201f;       (* 0x0c34: nop *)
  0xd503201f;       (* 0x0c38: nop *)
  0xd503201f;       (* 0x0c3c: nop *)
  0xad401805;       (* 0x0c40: ldp q5, q6, [x0] *)
  0xad412007;       (* 0x0c44: ldp q7, q8, [x0, #32] *)
  0x3dc01009;       (* 0x0c48: ldr q9, [x0, #64] *)
  0xad402c2a;       (* 0x0c4c: ldp q10, q11, [x1] *)
  0xad41342c;       (* 0x0c50: ldp q12, q13, [x1, #32] *)
  0x3dc0102e;       (* 0x0c54: ldr q14, [x1, #64] *)
  0xad40406f;       (* 0x0c58: ldp q15, q16, [x3] *)
  0xad414871;       (* 0x0c5c: ldp q17, q18, [x3, #32] *)
  0x3dc01073;       (* 0x0c60: ldr q19, [x3, #64] *)
  0x4f4457f4;       (* 0x0c64: shl v20.2d, v31.2d, #4 *)
  0x4f4457d5;       (* 0x0c68: shl v21.2d, v30.2d, #4 *)
  0x4eef84af;       (* 0x0c6c: add v15.2d, v5.2d, v15.2d *)
  0x6eea85ef;       (* 0x0c70: sub v15.2d, v15.2d, v10.2d *)
  0x4ef485ef;       (* 0x0c74: add v15.2d, v15.2d, v20.2d *)
  0x4ef084d0;       (* 0x0c78: add v16.2d, v6.2d, v16.2d *)
  0x6eeb8610;       (* 0x0c7c: sub v16.2d, v16.2d, v11.2d *)
  0x4ef48610;       (* 0x0c80: add v16.2d, v16.2d, v20.2d *)
  0x4ef184f1;       (* 0x0c84: add v17.2d, v7.2d, v17.2d *)
  0x6eec8631;       (* 0x0c88: sub v17.2d, v17.2d, v12.2d *)
  0x4ef48631;       (* 0x0c8c: add v17.2d, v17.2d, v20.2d *)
  0x4ef28512;       (* 0x0c90: add v18.2d, v8.2d, v18.2d *)
  0x6eed8652;       (* 0x0c94: sub v18.2d, v18.2d, v13.2d *)
  0x4ef58652;       (* 0x0c98: add v18.2d, v18.2d, v21.2d *)
  0x4ef38533;       (* 0x0c9c: add v19.2d, v9.2d, v19.2d *)
  0x6eee8673;       (* 0x0ca0: sub v19.2d, v19.2d, v14.2d *)
  0x4ef48673;       (* 0x0ca4: add v19.2d, v19.2d, v20.2d *)
  0x4eea84a5;       (* 0x0ca8: add v5.2d, v5.2d, v10.2d *)
  0x4eeb84c6;       (* 0x0cac: add v6.2d, v6.2d, v11.2d *)
  0x4eec84e7;       (* 0x0cb0: add v7.2d, v7.2d, v12.2d *)
  0x4eed8508;       (* 0x0cb4: add v8.2d, v8.2d, v13.2d *)
  0x4eee8529;       (* 0x0cb8: add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;       (* 0x0cbc: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0cc0: shl v11.2d, v30.2d, #3 *)
  0x4e2a1dec;       (* 0x0cc4: and v12.16b, v15.16b, v10.16b *)
  0x4e2a1e0d;       (* 0x0cc8: and v13.16b, v16.16b, v10.16b *)
  0x4e2a1e2e;       (* 0x0ccc: and v14.16b, v17.16b, v10.16b *)
  0x4e2b1e54;       (* 0x0cd0: and v20.16b, v18.16b, v11.16b *)
  0x4e2a1e75;       (* 0x0cd4: and v21.16b, v19.16b, v10.16b *)
  0x6eec85ef;       (* 0x0cd8: sub v15.2d, v15.2d, v12.2d *)
  0x6eed8610;       (* 0x0cdc: sub v16.2d, v16.2d, v13.2d *)
  0x6eee8631;       (* 0x0ce0: sub v17.2d, v17.2d, v14.2d *)
  0x6ef48652;       (* 0x0ce4: sub v18.2d, v18.2d, v20.2d *)
  0x6ef58673;       (* 0x0ce8: sub v19.2d, v19.2d, v21.2d *)
  0x6f4615ed;       (* 0x0cec: usra v13.2d, v15.2d, #58 *)
  0x6f46160e;       (* 0x0cf0: usra v14.2d, v16.2d, #58 *)
  0x6f461634;       (* 0x0cf4: usra v20.2d, v17.2d, #58 *)
  0x6efc464f;       (* 0x0cf8: ushl v15.2d, v18.2d, v28.2d *)
  0x6f460670;       (* 0x0cfc: ushr v16.2d, v19.2d, #58 *)
  0x4eef86b1;       (* 0x0d00: add v17.2d, v21.2d, v15.2d *)
  0x6e1041ef;       (* 0x0d04: ext v15.16b, v15.16b, v16.16b, #8 *)
  0x4eef858c;       (* 0x0d08: add v12.2d, v12.2d, v15.2d *)
  0xad0034ac;       (* 0x0d0c: stp q12, q13, [x5] *)
  0xad0150ae;       (* 0x0d10: stp q14, q20, [x5, #32] *)
  0x3d8010b1;       (* 0x0d14: str q17, [x5, #64] *)
  0x4e2a1cac;       (* 0x0d18: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x0d1c: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x0d20: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x0d24: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x0d28: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x0d2c: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x0d30: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x0d34: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x0d38: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x0d3c: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x0d40: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x0d44: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x0d48: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x0d4c: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x0d50: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x0d54: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x0d58: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x0d5c: add v5.2d, v12.2d, v5.2d *)
  0xad003485;       (* 0x0d60: stp q5, q13, [x4] *)
  0xad012c8e;       (* 0x0d64: stp q14, q11, [x4, #32] *)
  0x3d801087;       (* 0x0d68: str q7, [x4, #64] *)
  0xd65f03c0;       (* 0x0d6c: ret *)
  0xd503201f;       (* 0x0d70: nop *)
  0xd503201f;       (* 0x0d74: nop *)
  0xd503201f;       (* 0x0d78: nop *)
  0xd503201f;       (* 0x0d7c: nop *)
  0x913083e9;       (* 0x0d80: add x9, sp, #0xc20 *)
  0x9131c3ea;       (* 0x0d84: add x10, sp, #0xc70 *)
  0x913303eb;       (* 0x0d88: add x11, sp, #0xcc0 *)
  0x4f4357e5;       (* 0x0d8c: shl v5.2d, v31.2d, #3 *)
  0x4f4557e6;       (* 0x0d90: shl v6.2d, v31.2d, #5 *)
  0x4ee684a5;       (* 0x0d94: add v5.2d, v5.2d, v6.2d *)
  0x4f4357c6;       (* 0x0d98: shl v6.2d, v30.2d, #3 *)
  0x4f4557c7;       (* 0x0d9c: shl v7.2d, v30.2d, #5 *)
  0x4ee784c6;       (* 0x0da0: add v6.2d, v6.2d, v7.2d *)
  0x3dc00127;       (* 0x0da4: ldr q7, [x9] *)
  0x3dc00148;       (* 0x0da8: ldr q8, [x10] *)
  0x3dc00169;       (* 0x0dac: ldr q9, [x11] *)
  0x4ee584e7;       (* 0x0db0: add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;       (* 0x0db4: sub v7.2d, v7.2d, v8.2d *)
  0x4f415528;       (* 0x0db8: shl v8.2d, v9.2d, #1 *)
  0x4ee98508;       (* 0x0dbc: add v8.2d, v8.2d, v9.2d *)
  0x6ee884e7;       (* 0x0dc0: sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;       (* 0x0dc4: ldr q8, [x9, #16] *)
  0x3dc00549;       (* 0x0dc8: ldr q9, [x10, #16] *)
  0x3dc0056a;       (* 0x0dcc: ldr q10, [x11, #16] *)
  0x4ee58508;       (* 0x0dd0: add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;       (* 0x0dd4: sub v8.2d, v8.2d, v9.2d *)
  0x4f415549;       (* 0x0dd8: shl v9.2d, v10.2d, #1 *)
  0x4eea8529;       (* 0x0ddc: add v9.2d, v9.2d, v10.2d *)
  0x6ee98508;       (* 0x0de0: sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;       (* 0x0de4: ldr q9, [x9, #32] *)
  0x3dc0094a;       (* 0x0de8: ldr q10, [x10, #32] *)
  0x3dc0096b;       (* 0x0dec: ldr q11, [x11, #32] *)
  0x4ee58529;       (* 0x0df0: add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;       (* 0x0df4: sub v9.2d, v9.2d, v10.2d *)
  0x4f41556a;       (* 0x0df8: shl v10.2d, v11.2d, #1 *)
  0x4eeb854a;       (* 0x0dfc: add v10.2d, v10.2d, v11.2d *)
  0x6eea8529;       (* 0x0e00: sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;       (* 0x0e04: ldr q10, [x9, #48] *)
  0x3dc00d4b;       (* 0x0e08: ldr q11, [x10, #48] *)
  0x3dc00d6c;       (* 0x0e0c: ldr q12, [x11, #48] *)
  0x4ee68546;       (* 0x0e10: add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;       (* 0x0e14: sub v6.2d, v6.2d, v11.2d *)
  0x4f41558a;       (* 0x0e18: shl v10.2d, v12.2d, #1 *)
  0x4eec854a;       (* 0x0e1c: add v10.2d, v10.2d, v12.2d *)
  0x6eea84c6;       (* 0x0e20: sub v6.2d, v6.2d, v10.2d *)
  0x3dc0112a;       (* 0x0e24: ldr q10, [x9, #64] *)
  0x3dc0114b;       (* 0x0e28: ldr q11, [x10, #64] *)
  0x3dc0116c;       (* 0x0e2c: ldr q12, [x11, #64] *)
  0x4ee58545;       (* 0x0e30: add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;       (* 0x0e34: sub v5.2d, v5.2d, v11.2d *)
  0x4f41558a;       (* 0x0e38: shl v10.2d, v12.2d, #1 *)
  0x4eec854a;       (* 0x0e3c: add v10.2d, v10.2d, v12.2d *)
  0x6eea84a5;       (* 0x0e40: sub v5.2d, v5.2d, v10.2d *)
  0x4f4357ea;       (* 0x0e44: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0e48: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x0e4c: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x0e50: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x0e54: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x0e58: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x0e5c: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x0e60: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x0e64: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x0e68: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x0e6c: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x0e70: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x0e74: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x0e78: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x0e7c: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x0e80: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x0e84: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x0e88: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x0e8c: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x0e90: add v5.2d, v12.2d, v5.2d *)
  0x913583e9;       (* 0x0e94: add x9, sp, #0xd60 *)
  0xad003525;       (* 0x0e98: stp q5, q13, [x9] *)
  0xad012d2e;       (* 0x0e9c: stp q14, q11, [x9, #32] *)
  0x3d801127;       (* 0x0ea0: str q7, [x9, #64] *)
  0x9131c3e9;       (* 0x0ea4: add x9, sp, #0xc70 *)
  0x912e03ea;       (* 0x0ea8: add x10, sp, #0xb80 *)
  0x4f4457e5;       (* 0x0eac: shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;       (* 0x0eb0: shl v6.2d, v30.2d, #4 *)
  0x3dc00127;       (* 0x0eb4: ldr q7, [x9] *)
  0x3dc00148;       (* 0x0eb8: ldr q8, [x10] *)
  0x4ee584e7;       (* 0x0ebc: add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;       (* 0x0ec0: sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;       (* 0x0ec4: ldr q8, [x9, #16] *)
  0x3dc00549;       (* 0x0ec8: ldr q9, [x10, #16] *)
  0x4ee58508;       (* 0x0ecc: add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;       (* 0x0ed0: sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;       (* 0x0ed4: ldr q9, [x9, #32] *)
  0x3dc0094a;       (* 0x0ed8: ldr q10, [x10, #32] *)
  0x4ee58529;       (* 0x0edc: add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;       (* 0x0ee0: sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;       (* 0x0ee4: ldr q10, [x9, #48] *)
  0x3dc00d4b;       (* 0x0ee8: ldr q11, [x10, #48] *)
  0x4ee68546;       (* 0x0eec: add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;       (* 0x0ef0: sub v6.2d, v6.2d, v11.2d *)
  0x3dc0112a;       (* 0x0ef4: ldr q10, [x9, #64] *)
  0x3dc0114b;       (* 0x0ef8: ldr q11, [x10, #64] *)
  0x4ee58545;       (* 0x0efc: add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;       (* 0x0f00: sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;       (* 0x0f04: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0f08: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x0f0c: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x0f10: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x0f14: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x0f18: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x0f1c: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x0f20: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x0f24: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x0f28: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x0f2c: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x0f30: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x0f34: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x0f38: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x0f3c: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x0f40: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x0f44: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x0f48: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x0f4c: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x0f50: add v5.2d, v12.2d, v5.2d *)
  0x913803e9;       (* 0x0f54: add x9, sp, #0xe00 *)
  0xad003525;       (* 0x0f58: stp q5, q13, [x9] *)
  0xad012d2e;       (* 0x0f5c: stp q14, q11, [x9, #32] *)
  0x3d801127;       (* 0x0f60: str q7, [x9, #64] *)
  0x913583e9;       (* 0x0f64: add x9, sp, #0xd60 *)
  0x913303ea;       (* 0x0f68: add x10, sp, #0xcc0 *)
  0x3dc00125;       (* 0x0f6c: ldr q5, [x9] *)
  0x3dc00146;       (* 0x0f70: ldr q6, [x10] *)
  0x4ee684a5;       (* 0x0f74: add v5.2d, v5.2d, v6.2d *)
  0x3dc00526;       (* 0x0f78: ldr q6, [x9, #16] *)
  0x3dc00547;       (* 0x0f7c: ldr q7, [x10, #16] *)
  0x4ee784c6;       (* 0x0f80: add v6.2d, v6.2d, v7.2d *)
  0x3dc00927;       (* 0x0f84: ldr q7, [x9, #32] *)
  0x3dc00948;       (* 0x0f88: ldr q8, [x10, #32] *)
  0x4ee884e7;       (* 0x0f8c: add v7.2d, v7.2d, v8.2d *)
  0x3dc00d28;       (* 0x0f90: ldr q8, [x9, #48] *)
  0x3dc00d49;       (* 0x0f94: ldr q9, [x10, #48] *)
  0x4ee98508;       (* 0x0f98: add v8.2d, v8.2d, v9.2d *)
  0x3dc01129;       (* 0x0f9c: ldr q9, [x9, #64] *)
  0x3dc0114a;       (* 0x0fa0: ldr q10, [x10, #64] *)
  0x4eea8529;       (* 0x0fa4: add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;       (* 0x0fa8: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x0fac: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x0fb0: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x0fb4: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x0fb8: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x0fbc: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x0fc0: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x0fc4: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x0fc8: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x0fcc: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x0fd0: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x0fd4: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x0fd8: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x0fdc: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x0fe0: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x0fe4: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x0fe8: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x0fec: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x0ff0: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x0ff4: add v5.2d, v12.2d, v5.2d *)
  0x911b43e9;       (* 0x0ff8: add x9, sp, #0x6d0 *)
  0xad003525;       (* 0x0ffc: stp q5, q13, [x9] *)
  0xad012d2e;       (* 0x1000: stp q14, q11, [x9, #32] *)
  0x3d801127;       (* 0x1004: str q7, [x9, #64] *)
  0xd65f03c0;       (* 0x1008: ret *)
  0xd503201f;       (* 0x100c: nop *)
  0xd503201f;       (* 0x1010: nop *)
  0xd503201f;       (* 0x1014: nop *)
  0xd503201f;       (* 0x1018: nop *)
  0xd503201f;       (* 0x101c: nop *)
  0xd503201f;       (* 0x1020: nop *)
  0xd503201f;       (* 0x1024: nop *)
  0xd503201f;       (* 0x1028: nop *)
  0xd503201f;       (* 0x102c: nop *)
  0xd503201f;       (* 0x1030: nop *)
  0xd503201f;       (* 0x1034: nop *)
  0xd503201f;       (* 0x1038: nop *)
  0xd503201f;       (* 0x103c: nop *)
  0x913583e9;       (* 0x1040: add x9, sp, #0xd60 *)
  0x911dc3ea;       (* 0x1044: add x10, sp, #0x770 *)
  0x4f4457e5;       (* 0x1048: shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;       (* 0x104c: shl v6.2d, v30.2d, #4 *)
  0x3dc00127;       (* 0x1050: ldr q7, [x9] *)
  0x3dc00148;       (* 0x1054: ldr q8, [x10] *)
  0x4ee584e7;       (* 0x1058: add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;       (* 0x105c: sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;       (* 0x1060: ldr q8, [x9, #16] *)
  0x3dc00549;       (* 0x1064: ldr q9, [x10, #16] *)
  0x4ee58508;       (* 0x1068: add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;       (* 0x106c: sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;       (* 0x1070: ldr q9, [x9, #32] *)
  0x3dc0094a;       (* 0x1074: ldr q10, [x10, #32] *)
  0x4ee58529;       (* 0x1078: add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;       (* 0x107c: sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;       (* 0x1080: ldr q10, [x9, #48] *)
  0x3dc00d4b;       (* 0x1084: ldr q11, [x10, #48] *)
  0x4ee68546;       (* 0x1088: add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;       (* 0x108c: sub v6.2d, v6.2d, v11.2d *)
  0x3dc0112a;       (* 0x1090: ldr q10, [x9, #64] *)
  0x3dc0114b;       (* 0x1094: ldr q11, [x10, #64] *)
  0x4ee58545;       (* 0x1098: add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;       (* 0x109c: sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;       (* 0x10a0: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x10a4: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x10a8: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x10ac: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x10b0: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x10b4: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x10b8: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x10bc: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x10c0: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x10c4: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x10c8: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x10cc: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x10d0: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x10d4: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x10d8: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x10dc: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x10e0: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x10e4: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x10e8: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x10ec: add v5.2d, v12.2d, v5.2d *)
  0x912043e9;       (* 0x10f0: add x9, sp, #0x810 *)
  0xad003525;       (* 0x10f4: stp q5, q13, [x9] *)
  0xad012d2e;       (* 0x10f8: stp q14, q11, [x9, #32] *)
  0x3d801127;       (* 0x10fc: str q7, [x9, #64] *)
  0x913583e9;       (* 0x1100: add x9, sp, #0xd60 *)
  0x911dc3ea;       (* 0x1104: add x10, sp, #0x770 *)
  0x912e03eb;       (* 0x1108: add x11, sp, #0xb80 *)
  0x4f4457e5;       (* 0x110c: shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;       (* 0x1110: shl v6.2d, v30.2d, #4 *)
  0x3dc00127;       (* 0x1114: ldr q7, [x9] *)
  0x3dc00148;       (* 0x1118: ldr q8, [x10] *)
  0x3dc00169;       (* 0x111c: ldr q9, [x11] *)
  0x4ee884e7;       (* 0x1120: add v7.2d, v7.2d, v8.2d *)
  0x4ee584e7;       (* 0x1124: add v7.2d, v7.2d, v5.2d *)
  0x6ee984e7;       (* 0x1128: sub v7.2d, v7.2d, v9.2d *)
  0x3dc00528;       (* 0x112c: ldr q8, [x9, #16] *)
  0x3dc00549;       (* 0x1130: ldr q9, [x10, #16] *)
  0x3dc0056a;       (* 0x1134: ldr q10, [x11, #16] *)
  0x4ee98508;       (* 0x1138: add v8.2d, v8.2d, v9.2d *)
  0x4ee58508;       (* 0x113c: add v8.2d, v8.2d, v5.2d *)
  0x6eea8508;       (* 0x1140: sub v8.2d, v8.2d, v10.2d *)
  0x3dc00929;       (* 0x1144: ldr q9, [x9, #32] *)
  0x3dc0094a;       (* 0x1148: ldr q10, [x10, #32] *)
  0x3dc0096b;       (* 0x114c: ldr q11, [x11, #32] *)
  0x4eea8529;       (* 0x1150: add v9.2d, v9.2d, v10.2d *)
  0x4ee58529;       (* 0x1154: add v9.2d, v9.2d, v5.2d *)
  0x6eeb8529;       (* 0x1158: sub v9.2d, v9.2d, v11.2d *)
  0x3dc00d2a;       (* 0x115c: ldr q10, [x9, #48] *)
  0x3dc00d4b;       (* 0x1160: ldr q11, [x10, #48] *)
  0x3dc00d6c;       (* 0x1164: ldr q12, [x11, #48] *)
  0x4eeb854a;       (* 0x1168: add v10.2d, v10.2d, v11.2d *)
  0x4ee68546;       (* 0x116c: add v6.2d, v10.2d, v6.2d *)
  0x6eec84c6;       (* 0x1170: sub v6.2d, v6.2d, v12.2d *)
  0x3dc0112a;       (* 0x1174: ldr q10, [x9, #64] *)
  0x3dc0114b;       (* 0x1178: ldr q11, [x10, #64] *)
  0x3dc0116c;       (* 0x117c: ldr q12, [x11, #64] *)
  0x4eeb854a;       (* 0x1180: add v10.2d, v10.2d, v11.2d *)
  0x4ee58545;       (* 0x1184: add v5.2d, v10.2d, v5.2d *)
  0x6eec84a5;       (* 0x1188: sub v5.2d, v5.2d, v12.2d *)
  0x4f4357ea;       (* 0x118c: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x1190: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x1194: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x1198: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x119c: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x11a0: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x11a4: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x11a8: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x11ac: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x11b0: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x11b4: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x11b8: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x11bc: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x11c0: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x11c4: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x11c8: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x11cc: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x11d0: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x11d4: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x11d8: add v5.2d, v12.2d, v5.2d *)
  0x912183e9;       (* 0x11dc: add x9, sp, #0x860 *)
  0xad003525;       (* 0x11e0: stp q5, q13, [x9] *)
  0xad012d2e;       (* 0x11e4: stp q14, q11, [x9, #32] *)
  0x3d801127;       (* 0x11e8: str q7, [x9, #64] *)
  0xd65f03c0;       (* 0x11ec: ret *)
  0xd503201f;       (* 0x11f0: nop *)
  0xd503201f;       (* 0x11f4: nop *)
  0xd503201f;       (* 0x11f8: nop *)
  0xd503201f;       (* 0x11fc: nop *)
  0x4f4457e5;       (* 0x1200: shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;       (* 0x1204: shl v6.2d, v30.2d, #4 *)
  0x3dc00007;       (* 0x1208: ldr q7, [x0] *)
  0x3dc00028;       (* 0x120c: ldr q8, [x1] *)
  0x4ee584e7;       (* 0x1210: add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;       (* 0x1214: sub v7.2d, v7.2d, v8.2d *)
  0x3dc00408;       (* 0x1218: ldr q8, [x0, #16] *)
  0x3dc00429;       (* 0x121c: ldr q9, [x1, #16] *)
  0x4ee58508;       (* 0x1220: add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;       (* 0x1224: sub v8.2d, v8.2d, v9.2d *)
  0x3dc00809;       (* 0x1228: ldr q9, [x0, #32] *)
  0x3dc0082a;       (* 0x122c: ldr q10, [x1, #32] *)
  0x4ee58529;       (* 0x1230: add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;       (* 0x1234: sub v9.2d, v9.2d, v10.2d *)
  0x3dc00c0a;       (* 0x1238: ldr q10, [x0, #48] *)
  0x3dc00c2b;       (* 0x123c: ldr q11, [x1, #48] *)
  0x4ee68546;       (* 0x1240: add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;       (* 0x1244: sub v6.2d, v6.2d, v11.2d *)
  0x3dc0100a;       (* 0x1248: ldr q10, [x0, #64] *)
  0x3dc0102b;       (* 0x124c: ldr q11, [x1, #64] *)
  0x4ee58545;       (* 0x1250: add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;       (* 0x1254: sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;       (* 0x1258: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x125c: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x1260: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x1264: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x1268: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x126c: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x1270: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x1274: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x1278: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x127c: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x1280: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x1284: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x1288: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x128c: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x1290: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x1294: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x1298: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x129c: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x12a0: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x12a4: add v5.2d, v12.2d, v5.2d *)
  0xad003485;       (* 0x12a8: stp q5, q13, [x4] *)
  0xad012c8e;       (* 0x12ac: stp q14, q11, [x4, #32] *)
  0x3d801087;       (* 0x12b0: str q7, [x4, #64] *)
  0xd65f03c0;       (* 0x12b4: ret *)
  0xd503201f;       (* 0x12b8: nop *)
  0xd503201f;       (* 0x12bc: nop *)
  0x3dc00005;       (* 0x12c0: ldr q5, [x0] *)
  0x3dc00026;       (* 0x12c4: ldr q6, [x1] *)
  0x4ee684a5;       (* 0x12c8: add v5.2d, v5.2d, v6.2d *)
  0x3dc00406;       (* 0x12cc: ldr q6, [x0, #16] *)
  0x3dc00427;       (* 0x12d0: ldr q7, [x1, #16] *)
  0x4ee784c6;       (* 0x12d4: add v6.2d, v6.2d, v7.2d *)
  0x3dc00807;       (* 0x12d8: ldr q7, [x0, #32] *)
  0x3dc00828;       (* 0x12dc: ldr q8, [x1, #32] *)
  0x4ee884e7;       (* 0x12e0: add v7.2d, v7.2d, v8.2d *)
  0x3dc00c08;       (* 0x12e4: ldr q8, [x0, #48] *)
  0x3dc00c29;       (* 0x12e8: ldr q9, [x1, #48] *)
  0x4ee98508;       (* 0x12ec: add v8.2d, v8.2d, v9.2d *)
  0x3dc01009;       (* 0x12f0: ldr q9, [x0, #64] *)
  0x3dc0102a;       (* 0x12f4: ldr q10, [x1, #64] *)
  0x4eea8529;       (* 0x12f8: add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;       (* 0x12fc: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x1300: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x1304: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x1308: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x130c: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x1310: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x1314: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x1318: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x131c: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x1320: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x1324: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x1328: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x132c: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x1330: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x1334: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x1338: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x133c: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x1340: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x1344: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x1348: add v5.2d, v12.2d, v5.2d *)
  0xad003485;       (* 0x134c: stp q5, q13, [x4] *)
  0xad012c8e;       (* 0x1350: stp q14, q11, [x4, #32] *)
  0x3d801087;       (* 0x1354: str q7, [x4, #64] *)
  0xd65f03c0;       (* 0x1358: ret *)
  0xd503201f;       (* 0x135c: nop *)
  0xd503201f;       (* 0x1360: nop *)
  0xd503201f;       (* 0x1364: nop *)
  0xd503201f;       (* 0x1368: nop *)
  0xd503201f;       (* 0x136c: nop *)
  0xd503201f;       (* 0x1370: nop *)
  0xd503201f;       (* 0x1374: nop *)
  0xd503201f;       (* 0x1378: nop *)
  0xd503201f;       (* 0x137c: nop *)
  0x3dc00005;       (* 0x1380: ldr q5, [x0] *)
  0x3dc00026;       (* 0x1384: ldr q6, [x1] *)
  0x4f4154a7;       (* 0x1388: shl v7.2d, v5.2d, #1 *)
  0x4ee584e5;       (* 0x138c: add v5.2d, v7.2d, v5.2d *)
  0x4f4154c7;       (* 0x1390: shl v7.2d, v6.2d, #1 *)
  0x4ee684e6;       (* 0x1394: add v6.2d, v7.2d, v6.2d *)
  0x4ee684a5;       (* 0x1398: add v5.2d, v5.2d, v6.2d *)
  0x3dc00406;       (* 0x139c: ldr q6, [x0, #16] *)
  0x3dc00427;       (* 0x13a0: ldr q7, [x1, #16] *)
  0x4f4154c8;       (* 0x13a4: shl v8.2d, v6.2d, #1 *)
  0x4ee68506;       (* 0x13a8: add v6.2d, v8.2d, v6.2d *)
  0x4f4154e8;       (* 0x13ac: shl v8.2d, v7.2d, #1 *)
  0x4ee78507;       (* 0x13b0: add v7.2d, v8.2d, v7.2d *)
  0x4ee784c6;       (* 0x13b4: add v6.2d, v6.2d, v7.2d *)
  0x3dc00807;       (* 0x13b8: ldr q7, [x0, #32] *)
  0x3dc00828;       (* 0x13bc: ldr q8, [x1, #32] *)
  0x4f4154e9;       (* 0x13c0: shl v9.2d, v7.2d, #1 *)
  0x4ee78527;       (* 0x13c4: add v7.2d, v9.2d, v7.2d *)
  0x4f415509;       (* 0x13c8: shl v9.2d, v8.2d, #1 *)
  0x4ee88528;       (* 0x13cc: add v8.2d, v9.2d, v8.2d *)
  0x4ee884e7;       (* 0x13d0: add v7.2d, v7.2d, v8.2d *)
  0x3dc00c08;       (* 0x13d4: ldr q8, [x0, #48] *)
  0x3dc00c29;       (* 0x13d8: ldr q9, [x1, #48] *)
  0x4f41550a;       (* 0x13dc: shl v10.2d, v8.2d, #1 *)
  0x4ee88548;       (* 0x13e0: add v8.2d, v10.2d, v8.2d *)
  0x4f41552a;       (* 0x13e4: shl v10.2d, v9.2d, #1 *)
  0x4ee98549;       (* 0x13e8: add v9.2d, v10.2d, v9.2d *)
  0x4ee98508;       (* 0x13ec: add v8.2d, v8.2d, v9.2d *)
  0x3dc01009;       (* 0x13f0: ldr q9, [x0, #64] *)
  0x3dc0102a;       (* 0x13f4: ldr q10, [x1, #64] *)
  0x4f41552b;       (* 0x13f8: shl v11.2d, v9.2d, #1 *)
  0x4ee98569;       (* 0x13fc: add v9.2d, v11.2d, v9.2d *)
  0x4f41554b;       (* 0x1400: shl v11.2d, v10.2d, #1 *)
  0x4eea856a;       (* 0x1404: add v10.2d, v11.2d, v10.2d *)
  0x4eea8529;       (* 0x1408: add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;       (* 0x140c: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x1410: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x1414: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x1418: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x141c: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x1420: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x1424: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x1428: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x142c: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x1430: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x1434: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x1438: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x143c: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x1440: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x1444: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x1448: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x144c: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x1450: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x1454: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x1458: add v5.2d, v12.2d, v5.2d *)
  0xad003485;       (* 0x145c: stp q5, q13, [x4] *)
  0xad012c8e;       (* 0x1460: stp q14, q11, [x4, #32] *)
  0x3d801087;       (* 0x1464: str q7, [x4, #64] *)
  0x4f4457e5;       (* 0x1468: shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;       (* 0x146c: shl v6.2d, v30.2d, #4 *)
  0x3dc00007;       (* 0x1470: ldr q7, [x0] *)
  0x3dc00028;       (* 0x1474: ldr q8, [x1] *)
  0x4ee584e7;       (* 0x1478: add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;       (* 0x147c: sub v7.2d, v7.2d, v8.2d *)
  0x3dc00408;       (* 0x1480: ldr q8, [x0, #16] *)
  0x3dc00429;       (* 0x1484: ldr q9, [x1, #16] *)
  0x4ee58508;       (* 0x1488: add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;       (* 0x148c: sub v8.2d, v8.2d, v9.2d *)
  0x3dc00809;       (* 0x1490: ldr q9, [x0, #32] *)
  0x3dc0082a;       (* 0x1494: ldr q10, [x1, #32] *)
  0x4ee58529;       (* 0x1498: add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;       (* 0x149c: sub v9.2d, v9.2d, v10.2d *)
  0x3dc00c0a;       (* 0x14a0: ldr q10, [x0, #48] *)
  0x3dc00c2b;       (* 0x14a4: ldr q11, [x1, #48] *)
  0x4ee68546;       (* 0x14a8: add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;       (* 0x14ac: sub v6.2d, v6.2d, v11.2d *)
  0x3dc0100a;       (* 0x14b0: ldr q10, [x0, #64] *)
  0x3dc0102b;       (* 0x14b4: ldr q11, [x1, #64] *)
  0x4ee58545;       (* 0x14b8: add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;       (* 0x14bc: sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;       (* 0x14c0: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x14c4: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;       (* 0x14c8: and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;       (* 0x14cc: and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;       (* 0x14d0: and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;       (* 0x14d4: and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;       (* 0x14d8: and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;       (* 0x14dc: sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;       (* 0x14e0: sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;       (* 0x14e4: sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;       (* 0x14e8: sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;       (* 0x14ec: sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;       (* 0x14f0: usra v13.2d, v7.2d, #58 *)
  0x6f46150e;       (* 0x14f4: usra v14.2d, v8.2d, #58 *)
  0x6f46152b;       (* 0x14f8: usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;       (* 0x14fc: ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;       (* 0x1500: ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;       (* 0x1504: add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;       (* 0x1508: ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;       (* 0x150c: add v5.2d, v12.2d, v5.2d *)
  0xad0034a5;       (* 0x1510: stp q5, q13, [x5] *)
  0xad012cae;       (* 0x1514: stp q14, q11, [x5, #32] *)
  0x3d8010a7;       (* 0x1518: str q7, [x5, #64] *)
  0xd65f03c0;       (* 0x151c: ret *)
  0xd503201f;       (* 0x1520: nop *)
  0xd503201f;       (* 0x1524: nop *)
  0xd503201f;       (* 0x1528: nop *)
  0xd503201f;       (* 0x152c: nop *)
  0xd503201f;       (* 0x1530: nop *)
  0xd503201f;       (* 0x1534: nop *)
  0xd503201f;       (* 0x1538: nop *)
  0xd503201f;       (* 0x153c: nop *)
  0x3dc00005;       (* 0x1540: ldr q5, [x0] *)
  0x4f4154a5;       (* 0x1544: shl v5.2d, v5.2d, #1 *)
  0x3dc00406;       (* 0x1548: ldr q6, [x0, #16] *)
  0x4f4154c6;       (* 0x154c: shl v6.2d, v6.2d, #1 *)
  0x3dc00807;       (* 0x1550: ldr q7, [x0, #32] *)
  0x4f4154e7;       (* 0x1554: shl v7.2d, v7.2d, #1 *)
  0x3dc00c08;       (* 0x1558: ldr q8, [x0, #48] *)
  0x4f415508;       (* 0x155c: shl v8.2d, v8.2d, #1 *)
  0x3dc01009;       (* 0x1560: ldr q9, [x0, #64] *)
  0x4f415529;       (* 0x1564: shl v9.2d, v9.2d, #1 *)
  0x4f4357ea;       (* 0x1568: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x156c: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x1570: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x1574: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x1578: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x157c: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x1580: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x1584: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x1588: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x158c: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x1590: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x1594: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x1598: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x159c: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x15a0: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x15a4: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x15a8: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x15ac: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x15b0: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x15b4: add v5.2d, v12.2d, v5.2d *)
  0xad003485;       (* 0x15b8: stp q5, q13, [x4] *)
  0xad012c8e;       (* 0x15bc: stp q14, q11, [x4, #32] *)
  0x3d801087;       (* 0x15c0: str q7, [x4, #64] *)
  0x3dc00005;       (* 0x15c4: ldr q5, [x0] *)
  0x4f4254a5;       (* 0x15c8: shl v5.2d, v5.2d, #2 *)
  0x3dc00406;       (* 0x15cc: ldr q6, [x0, #16] *)
  0x4f4254c6;       (* 0x15d0: shl v6.2d, v6.2d, #2 *)
  0x3dc00807;       (* 0x15d4: ldr q7, [x0, #32] *)
  0x4f4254e7;       (* 0x15d8: shl v7.2d, v7.2d, #2 *)
  0x3dc00c08;       (* 0x15dc: ldr q8, [x0, #48] *)
  0x4f425508;       (* 0x15e0: shl v8.2d, v8.2d, #2 *)
  0x3dc01009;       (* 0x15e4: ldr q9, [x0, #64] *)
  0x4f425529;       (* 0x15e8: shl v9.2d, v9.2d, #2 *)
  0x4f4357ea;       (* 0x15ec: shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;       (* 0x15f0: shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;       (* 0x15f4: and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;       (* 0x15f8: and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;       (* 0x15fc: and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;       (* 0x1600: and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;       (* 0x1604: and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;       (* 0x1608: sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;       (* 0x160c: sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;       (* 0x1610: sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;       (* 0x1614: sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;       (* 0x1618: sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;       (* 0x161c: usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;       (* 0x1620: usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;       (* 0x1624: usra v11.2d, v7.2d, #58 *)
  0x6efc4505;       (* 0x1628: ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;       (* 0x162c: ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;       (* 0x1630: add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;       (* 0x1634: ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;       (* 0x1638: add v5.2d, v12.2d, v5.2d *)
  0xad02b485;       (* 0x163c: stp q5, q13, [x4, #80] *)
  0xad03ac8e;       (* 0x1640: stp q14, q11, [x4, #112] *)
  0x3d802487;       (* 0x1644: str q7, [x4, #144] *)
  0xd65f03c0;       (* 0x1648: ret *)
  0xd503201f;       (* 0x164c: nop *)
  0xd503201f;       (* 0x1650: nop *)
  0xd503201f;       (* 0x1654: nop *)
  0xd503201f;       (* 0x1658: nop *)
  0xd503201f;       (* 0x165c: nop *)
  0xd503201f;       (* 0x1660: nop *)
  0xd503201f;       (* 0x1664: nop *)
  0xd503201f;       (* 0x1668: nop *)
  0xd503201f;       (* 0x166c: nop *)
  0xd503201f;       (* 0x1670: nop *)
  0xd503201f;       (* 0x1674: nop *)
  0xd503201f;       (* 0x1678: nop *)
  0xd503201f;       (* 0x167c: nop *)
  0x4e080d90;       (* 0x1680: dup v16.2d, x12 *)
  0x6f00e411;       (* 0x1684: movi v17.2d, #0x0 *)
  0x6f07e7f2;       (* 0x1688: movi v18.2d, #0xffffffffffffffff *)
  0x6f00e405;       (* 0x168c: movi v5.2d, #0x0 *)
  0x6f00e406;       (* 0x1690: movi v6.2d, #0x0 *)
  0x6f00e407;       (* 0x1694: movi v7.2d, #0x0 *)
  0x6f00e408;       (* 0x1698: movi v8.2d, #0x0 *)
  0x6f00e409;       (* 0x169c: movi v9.2d, #0x0 *)
  0x6f00e40a;       (* 0x16a0: movi v10.2d, #0x0 *)
  0x6f00e40b;       (* 0x16a4: movi v11.2d, #0x0 *)
  0x6f00e40c;       (* 0x16a8: movi v12.2d, #0x0 *)
  0x6f00e40d;       (* 0x16ac: movi v13.2d, #0x0 *)
  0x6f00e40e;       (* 0x16b0: movi v14.2d, #0x0 *)
  0xd280040f;       (* 0x16b4: mov x15, #0x20 // #32 *)
  0x6ef18e13;       (* 0x16b8: cmeq v19.2d, v16.2d, v17.2d *)
  0xad400520;       (* 0x16bc: ldp q0, q1, [x9] *)
  0xad410d22;       (* 0x16c0: ldp q2, q3, [x9, #32] *)
  0x3dc01124;       (* 0x16c4: ldr q4, [x9, #64] *)
  0x6eb31c05;       (* 0x16c8: bit v5.16b, v0.16b, v19.16b *)
  0x6eb31c26;       (* 0x16cc: bit v6.16b, v1.16b, v19.16b *)
  0x6eb31c47;       (* 0x16d0: bit v7.16b, v2.16b, v19.16b *)
  0x6eb31c68;       (* 0x16d4: bit v8.16b, v3.16b, v19.16b *)
  0x6eb31c89;       (* 0x16d8: bit v9.16b, v4.16b, v19.16b *)
  0xad428520;       (* 0x16dc: ldp q0, q1, [x9, #80] *)
  0xad438d22;       (* 0x16e0: ldp q2, q3, [x9, #112] *)
  0x3dc02524;       (* 0x16e4: ldr q4, [x9, #144] *)
  0x6eb31c0a;       (* 0x16e8: bit v10.16b, v0.16b, v19.16b *)
  0x6eb31c2b;       (* 0x16ec: bit v11.16b, v1.16b, v19.16b *)
  0x6eb31c4c;       (* 0x16f0: bit v12.16b, v2.16b, v19.16b *)
  0x6eb31c6d;       (* 0x16f4: bit v13.16b, v3.16b, v19.16b *)
  0x6eb31c8e;       (* 0x16f8: bit v14.16b, v4.16b, v19.16b *)
  0x6ef28631;       (* 0x16fc: sub v17.2d, v17.2d, v18.2d *)
  0x91050129;       (* 0x1700: add x9, x9, #0x140 *)
  0xf10005ef;       (* 0x1704: subs x15, x15, #0x1 *)
  0x54fffd81;       (* 0x1708: b.ne 16b8 <Lp521_jscalarmul_alt_kp_n1_3> // b.any *)
  0x4f4457e0;       (* 0x170c: shl v0.2d, v31.2d, #4 *)
  0x4f4457c1;       (* 0x1710: shl v1.2d, v30.2d, #4 *)
  0x6eea840f;       (* 0x1714: sub v15.2d, v0.2d, v10.2d *)
  0x6eeb8410;       (* 0x1718: sub v16.2d, v0.2d, v11.2d *)
  0x6eec8411;       (* 0x171c: sub v17.2d, v0.2d, v12.2d *)
  0x6eed8432;       (* 0x1720: sub v18.2d, v1.2d, v13.2d *)
  0x6eee8413;       (* 0x1724: sub v19.2d, v0.2d, v14.2d *)
  0x4f4357f4;       (* 0x1728: shl v20.2d, v31.2d, #3 *)
  0x4f4357d5;       (* 0x172c: shl v21.2d, v30.2d, #3 *)
  0x4e341de0;       (* 0x1730: and v0.16b, v15.16b, v20.16b *)
  0x4e341e01;       (* 0x1734: and v1.16b, v16.16b, v20.16b *)
  0x4e341e22;       (* 0x1738: and v2.16b, v17.16b, v20.16b *)
  0x4e351e43;       (* 0x173c: and v3.16b, v18.16b, v21.16b *)
  0x4e341e64;       (* 0x1740: and v4.16b, v19.16b, v20.16b *)
  0x6ee085ef;       (* 0x1744: sub v15.2d, v15.2d, v0.2d *)
  0x6ee18610;       (* 0x1748: sub v16.2d, v16.2d, v1.2d *)
  0x6ee28631;       (* 0x174c: sub v17.2d, v17.2d, v2.2d *)
  0x6ee38652;       (* 0x1750: sub v18.2d, v18.2d, v3.2d *)
  0x6ee48673;       (* 0x1754: sub v19.2d, v19.2d, v4.2d *)
  0x6f4615e1;       (* 0x1758: usra v1.2d, v15.2d, #58 *)
  0x6f461602;       (* 0x175c: usra v2.2d, v16.2d, #58 *)
  0x6f461623;       (* 0x1760: usra v3.2d, v17.2d, #58 *)
  0x6efc4652;       (* 0x1764: ushl v18.2d, v18.2d, v28.2d *)
  0x6f460673;       (* 0x1768: ushr v19.2d, v19.2d, #58 *)
  0x4ef28484;       (* 0x176c: add v4.2d, v4.2d, v18.2d *)
  0x6e134253;       (* 0x1770: ext v19.16b, v18.16b, v19.16b, #8 *)
  0x4ef38400;       (* 0x1774: add v0.2d, v0.2d, v19.2d *)
  0xcb0d03ed;       (* 0x1778: neg x13, x13 *)
  0x4e080db4;       (* 0x177c: dup v20.2d, x13 *)
  0x6eb41c0a;       (* 0x1780: bit v10.16b, v0.16b, v20.16b *)
  0x6eb41c2b;       (* 0x1784: bit v11.16b, v1.16b, v20.16b *)
  0x6eb41c4c;       (* 0x1788: bit v12.16b, v2.16b, v20.16b *)
  0x6eb41c6d;       (* 0x178c: bit v13.16b, v3.16b, v20.16b *)
  0x6eb41c8e;       (* 0x1790: bit v14.16b, v4.16b, v20.16b *)
  0xad0019c5;       (* 0x1794: stp q5, q6, [x14] *)
  0xad0121c7;       (* 0x1798: stp q7, q8, [x14, #32] *)
  0x3d8011c9;       (* 0x179c: str q9, [x14, #64] *)
  0xad02adca;       (* 0x17a0: stp q10, q11, [x14, #80] *)
  0xad03b5cc;       (* 0x17a4: stp q12, q13, [x14, #112] *)
  0x3d8025ce;       (* 0x17a8: str q14, [x14, #144] *)
  0xd65f03c0;       (* 0x17ac: ret *)
  0xd503201f;       (* 0x17b0: nop *)
  0xd503201f;       (* 0x17b4: nop *)
  0xd503201f;       (* 0x17b8: nop *)
  0xd503201f;       (* 0x17bc: nop *)
  0xa9b653f3;       (* 0x17c0: stp x19, x20, [sp, #-160]! *)
  0xa9015bf5;       (* 0x17c4: stp x21, x22, [sp, #16] *)
  0xa90263f7;       (* 0x17c8: stp x23, x24, [sp, #32] *)
  0xa9036bf9;       (* 0x17cc: stp x25, x26, [sp, #48] *)
  0xa90473fb;       (* 0x17d0: stp x27, x28, [sp, #64] *)
  0xa9057bfd;       (* 0x17d4: stp x29, x30, [sp, #80] *)
  0x6d0627e8;       (* 0x17d8: stp d8, d9, [sp, #96] *)
  0x6d072fea;       (* 0x17dc: stp d10, d11, [sp, #112] *)
  0x6d0837ec;       (* 0x17e0: stp d12, d13, [sp, #128] *)
  0x6d093fee;       (* 0x17e4: stp d14, d15, [sp, #144] *)
  0x910003fd;       (* 0x17e8: mov x29, sp *)
  0x910003e9;       (* 0x17ec: mov x9, sp *)
  0xd140112a;       (* 0x17f0: sub x10, x9, #0x4, lsl #12 *)
  0xd109014a;       (* 0x17f4: sub x10, x10, #0x240 *)
  0x9275d15f;       (* 0x17f8: and sp, x10, #0xfffffffffffff800 *)
  0x910b43ea;       (* 0x17fc: add x10, sp, #0x2d0 *)
  0xf9000140;       (* 0x1800: str x0, [x10] *)
  0x913d03e4;       (* 0x1804: add x4, sp, #0xf40 *)
  0xa9401845;       (* 0x1808: ldp x5, x6, [x2] *)
  0xa9412047;       (* 0x180c: ldp x7, x8, [x2, #16] *)
  0xa9422849;       (* 0x1810: ldp x9, x10, [x2, #32] *)
  0xa943304b;       (* 0x1814: ldp x11, x12, [x2, #48] *)
  0xf940204d;       (* 0x1818: ldr x13, [x2, #64] *)
  0xd37de4ae;       (* 0x181c: ubfiz x14, x5, #3, #58 *)
  0x93c9894f;       (* 0x1820: extr x15, x10, x9, #34 *)
  0xd37de5ef;       (* 0x1824: ubfiz x15, x15, #3, #58 *)
  0xa9003c8e;       (* 0x1828: stp x14, x15, [x4] *)
  0x93c5e8ce;       (* 0x182c: extr x14, x6, x5, #58 *)
  0xd37de5ce;       (* 0x1830: ubfiz x14, x14, #3, #58 *)
  0x93ca716f;       (* 0x1834: extr x15, x11, x10, #28 *)
  0xd37de5ef;       (* 0x1838: ubfiz x15, x15, #3, #58 *)
  0xa9013c8e;       (* 0x183c: stp x14, x15, [x4, #16] *)
  0x93c6d0ee;       (* 0x1840: extr x14, x7, x6, #52 *)
  0xd37de5ce;       (* 0x1844: ubfiz x14, x14, #3, #58 *)
  0x93cb598f;       (* 0x1848: extr x15, x12, x11, #22 *)
  0xd37de5ef;       (* 0x184c: ubfiz x15, x15, #3, #58 *)
  0xa9023c8e;       (* 0x1850: stp x14, x15, [x4, #32] *)
  0x93c7b90e;       (* 0x1854: extr x14, x8, x7, #46 *)
  0xd37de5ce;       (* 0x1858: ubfiz x14, x14, #3, #58 *)
  0x93cc41af;       (* 0x185c: extr x15, x13, x12, #16 *)
  0xd37de1ef;       (* 0x1860: ubfiz x15, x15, #3, #57 *)
  0xa9033c8e;       (* 0x1864: stp x14, x15, [x4, #48] *)
  0x93c8a12e;       (* 0x1868: extr x14, x9, x8, #40 *)
  0xd37de5ce;       (* 0x186c: ubfiz x14, x14, #3, #58 *)
  0xa9047c8e;       (* 0x1870: stp x14, xzr, [x4, #64] *)
  0x913e43e4;       (* 0x1874: add x4, sp, #0xf90 *)
  0xa9449845;       (* 0x1878: ldp x5, x6, [x2, #72] *)
  0xa945a047;       (* 0x187c: ldp x7, x8, [x2, #88] *)
  0xa946a849;       (* 0x1880: ldp x9, x10, [x2, #104] *)
  0xa947b04b;       (* 0x1884: ldp x11, x12, [x2, #120] *)
  0xf940444d;       (* 0x1888: ldr x13, [x2, #136] *)
  0xd37de4ae;       (* 0x188c: ubfiz x14, x5, #3, #58 *)
  0x93c9894f;       (* 0x1890: extr x15, x10, x9, #34 *)
  0xd37de5ef;       (* 0x1894: ubfiz x15, x15, #3, #58 *)
  0xa9003c8e;       (* 0x1898: stp x14, x15, [x4] *)
  0x93c5e8ce;       (* 0x189c: extr x14, x6, x5, #58 *)
  0xd37de5ce;       (* 0x18a0: ubfiz x14, x14, #3, #58 *)
  0x93ca716f;       (* 0x18a4: extr x15, x11, x10, #28 *)
  0xd37de5ef;       (* 0x18a8: ubfiz x15, x15, #3, #58 *)
  0xa9013c8e;       (* 0x18ac: stp x14, x15, [x4, #16] *)
  0x93c6d0ee;       (* 0x18b0: extr x14, x7, x6, #52 *)
  0xd37de5ce;       (* 0x18b4: ubfiz x14, x14, #3, #58 *)
  0x93cb598f;       (* 0x18b8: extr x15, x12, x11, #22 *)
  0xd37de5ef;       (* 0x18bc: ubfiz x15, x15, #3, #58 *)
  0xa9023c8e;       (* 0x18c0: stp x14, x15, [x4, #32] *)
  0x93c7b90e;       (* 0x18c4: extr x14, x8, x7, #46 *)
  0xd37de5ce;       (* 0x18c8: ubfiz x14, x14, #3, #58 *)
  0x93cc41af;       (* 0x18cc: extr x15, x13, x12, #16 *)
  0xd37de1ef;       (* 0x18d0: ubfiz x15, x15, #3, #57 *)
  0xa9033c8e;       (* 0x18d4: stp x14, x15, [x4, #48] *)
  0x93c8a12e;       (* 0x18d8: extr x14, x9, x8, #40 *)
  0xd37de5ce;       (* 0x18dc: ubfiz x14, x14, #3, #58 *)
  0xa9047c8e;       (* 0x18e0: stp x14, xzr, [x4, #64] *)
  0x913f83e4;       (* 0x18e4: add x4, sp, #0xfe0 *)
  0xa9491845;       (* 0x18e8: ldp x5, x6, [x2, #144] *)
  0xa94a2047;       (* 0x18ec: ldp x7, x8, [x2, #160] *)
  0xa94b2849;       (* 0x18f0: ldp x9, x10, [x2, #176] *)
  0xa94c304b;       (* 0x18f4: ldp x11, x12, [x2, #192] *)
  0xf940684d;       (* 0x18f8: ldr x13, [x2, #208] *)
  0xd37de4ae;       (* 0x18fc: ubfiz x14, x5, #3, #58 *)
  0x93c9894f;       (* 0x1900: extr x15, x10, x9, #34 *)
  0xd37de5ef;       (* 0x1904: ubfiz x15, x15, #3, #58 *)
  0xa9003c8e;       (* 0x1908: stp x14, x15, [x4] *)
  0x93c5e8ce;       (* 0x190c: extr x14, x6, x5, #58 *)
  0xd37de5ce;       (* 0x1910: ubfiz x14, x14, #3, #58 *)
  0x93ca716f;       (* 0x1914: extr x15, x11, x10, #28 *)
  0xd37de5ef;       (* 0x1918: ubfiz x15, x15, #3, #58 *)
  0xa9013c8e;       (* 0x191c: stp x14, x15, [x4, #16] *)
  0x93c6d0ee;       (* 0x1920: extr x14, x7, x6, #52 *)
  0xd37de5ce;       (* 0x1924: ubfiz x14, x14, #3, #58 *)
  0x93cb598f;       (* 0x1928: extr x15, x12, x11, #22 *)
  0xd37de5ef;       (* 0x192c: ubfiz x15, x15, #3, #58 *)
  0xa9023c8e;       (* 0x1930: stp x14, x15, [x4, #32] *)
  0x93c7b90e;       (* 0x1934: extr x14, x8, x7, #46 *)
  0xd37de5ce;       (* 0x1938: ubfiz x14, x14, #3, #58 *)
  0x93cc41af;       (* 0x193c: extr x15, x13, x12, #16 *)
  0xd37de1ef;       (* 0x1940: ubfiz x15, x15, #3, #57 *)
  0xa9033c8e;       (* 0x1944: stp x14, x15, [x4, #48] *)
  0x93c8a12e;       (* 0x1948: extr x14, x9, x8, #40 *)
  0xd37de5ce;       (* 0x194c: ubfiz x14, x14, #3, #58 *)
  0xa9047c8e;       (* 0x1950: stp x14, xzr, [x4, #64] *)
  0xf940202e;       (* 0x1954: ldr x14, [x1, #64] *)
  0xd349fdcf;       (* 0x1958: lsr x15, x14, #9 *)
  0x910005ef;       (* 0x195c: add x15, x15, #0x1 *)
  0xd2937ee2;       (* 0x1960: mov x2, #0x9bf7 // #39927 *)
  0xf2add8e2;       (* 0x1964: movk x2, #0x6ec7, lsl #16 *)
  0xf2c91c22;       (* 0x1968: movk x2, #0x48e1, lsl #32 *)
  0xf2e89202;       (* 0x196c: movk x2, #0x4490, lsl #48 *)
  0x9b0f7c46;       (* 0x1970: mul x6, x2, x15 *)
  0xd2970a23;       (* 0x1974: mov x3, #0xb851 // #47185 *)
  0xf2aecc63;       (* 0x1978: movk x3, #0x7663, lsl #16 *)
  0xf2c6c8e3;       (* 0x197c: movk x3, #0x3647, lsl #32 *)
  0xf2f88943;       (* 0x1980: movk x3, #0xc44a, lsl #48 *)
  0x9b0f7c67;       (* 0x1984: mul x7, x3, x15 *)
  0xd28b45e4;       (* 0x1988: mov x4, #0x5a2f // #23087 *)
  0xf2a11ec4;       (* 0x198c: movk x4, #0x8f6, lsl #16 *)
  0xf2dfd6e4;       (* 0x1990: movk x4, #0xfeb7, lsl #32 *)
  0xf2f00664;       (* 0x1994: movk x4, #0x8033, lsl #48 *)
  0x9b0f7c88;       (* 0x1998: mul x8, x4, x15 *)
  0xd28d3285;       (* 0x199c: mov x5, #0x6994 // #27028 *)
  0xf2a81a05;       (* 0x19a0: movk x5, #0x40d0, lsl #16 *)
  0xf2cf0f85;       (* 0x19a4: movk x5, #0x787c, lsl #32 *)
  0xf2f5cf25;       (* 0x19a8: movk x5, #0xae79, lsl #48 *)
  0x9b0f7ca9;       (* 0x19ac: mul x9, x5, x15 *)
  0xd37ef5ea;       (* 0x19b0: lsl x10, x15, #2 *)
  0x8b0f014a;       (* 0x19b4: add x10, x10, x15 *)
  0x9bcf7c4d;       (* 0x19b8: umulh x13, x2, x15 *)
  0xab0d00e7;       (* 0x19bc: adds x7, x7, x13 *)
  0x9bcf7c6d;       (* 0x19c0: umulh x13, x3, x15 *)
  0xba0d0108;       (* 0x19c4: adcs x8, x8, x13 *)
  0x9bcf7c8d;       (* 0x19c8: umulh x13, x4, x15 *)
  0xba0d0129;       (* 0x19cc: adcs x9, x9, x13 *)
  0x9bcf7cad;       (* 0x19d0: umulh x13, x5, x15 *)
  0x9a0d014a;       (* 0x19d4: adc x10, x10, x13 *)
  0xa940342c;       (* 0x19d8: ldp x12, x13, [x1] *)
  0xab0c00c6;       (* 0x19dc: adds x6, x6, x12 *)
  0xba0d00e7;       (* 0x19e0: adcs x7, x7, x13 *)
  0xa941342c;       (* 0x19e4: ldp x12, x13, [x1, #16] *)
  0xba0c0108;       (* 0x19e8: adcs x8, x8, x12 *)
  0xba0d0129;       (* 0x19ec: adcs x9, x9, x13 *)
  0xa9422c2d;       (* 0x19f0: ldp x13, x11, [x1, #32] *)
  0xba0d014a;       (* 0x19f4: adcs x10, x10, x13 *)
  0xba1f016b;       (* 0x19f8: adcs x11, x11, xzr *)
  0xa943342c;       (* 0x19fc: ldp x12, x13, [x1, #48] *)
  0xba1f018c;       (* 0x1a00: adcs x12, x12, xzr *)
  0xba1f01ad;       (* 0x1a04: adcs x13, x13, xzr *)
  0xb277d9ce;       (* 0x1a08: orr x14, x14, #0xfffffffffffffe00 *)
  0xba1f01ce;       (* 0x1a0c: adcs x14, x14, xzr *)
  0xda9f23ef;       (* 0x1a10: csetm x15, cc // cc = lo, ul, last *)
  0x8a0f0042;       (* 0x1a14: and x2, x2, x15 *)
  0xeb0200c6;       (* 0x1a18: subs x6, x6, x2 *)
  0x8a0f0063;       (* 0x1a1c: and x3, x3, x15 *)
  0xfa0300e7;       (* 0x1a20: sbcs x7, x7, x3 *)
  0x8a0f0084;       (* 0x1a24: and x4, x4, x15 *)
  0xfa040108;       (* 0x1a28: sbcs x8, x8, x4 *)
  0x8a0f00a5;       (* 0x1a2c: and x5, x5, x15 *)
  0xfa050129;       (* 0x1a30: sbcs x9, x9, x5 *)
  0xd28000a2;       (* 0x1a34: mov x2, #0x5 // #5 *)
  0x8a0f0042;       (* 0x1a38: and x2, x2, x15 *)
  0xfa02014a;       (* 0x1a3c: sbcs x10, x10, x2 *)
  0xfa1f016b;       (* 0x1a40: sbcs x11, x11, xzr *)
  0xfa1f018c;       (* 0x1a44: sbcs x12, x12, xzr *)
  0xfa1f01ad;       (* 0x1a48: sbcs x13, x13, xzr *)
  0xda1f01ce;       (* 0x1a4c: sbc x14, x14, xzr *)
  0x924021ce;       (* 0x1a50: and x14, x14, #0x1ff *)
  0xd28c8120;       (* 0x1a54: mov x0, #0x6409 // #25609 *)
  0xf2b22700;       (* 0x1a58: movk x0, #0x9138, lsl #16 *)
  0xf2d6e3c0;       (* 0x1a5c: movk x0, #0xb71e, lsl #32 *)
  0xf2f76de0;       (* 0x1a60: movk x0, #0xbb6f, lsl #48 *)
  0xeb060001;       (* 0x1a64: subs x1, x0, x6 *)
  0xd288f5c0;       (* 0x1a68: mov x0, #0x47ae // #18350 *)
  0xf2b13380;       (* 0x1a6c: movk x0, #0x899c, lsl #16 *)
  0xf2d93700;       (* 0x1a70: movk x0, #0xc9b8, lsl #32 *)
  0xf2e776a0;       (* 0x1a74: movk x0, #0x3bb5, lsl #48 *)
  0xfa070002;       (* 0x1a78: sbcs x2, x0, x7 *)
  0xd294ba00;       (* 0x1a7c: mov x0, #0xa5d0 // #42448 *)
  0xf2bee120;       (* 0x1a80: movk x0, #0xf709, lsl #16 *)
  0xf2c02900;       (* 0x1a84: movk x0, #0x148, lsl #32 *)
  0xf2eff980;       (* 0x1a88: movk x0, #0x7fcc, lsl #48 *)
  0xfa080003;       (* 0x1a8c: sbcs x3, x0, x8 *)
  0xd292cd60;       (* 0x1a90: mov x0, #0x966b // #38507 *)
  0xf2b7e5e0;       (* 0x1a94: movk x0, #0xbf2f, lsl #16 *)
  0xf2d0f060;       (* 0x1a98: movk x0, #0x8783, lsl #32 *)
  0xf2ea30c0;       (* 0x1a9c: movk x0, #0x5186, lsl #48 *)
  0xfa090004;       (* 0x1aa0: sbcs x4, x0, x9 *)
  0x928000a0;       (* 0x1aa4: mov x0, #0xfffffffffffffffa // #-6 *)
  0xfa0a0005;       (* 0x1aa8: sbcs x5, x0, x10 *)
  0x92800000;       (* 0x1aac: mov x0, #0xffffffffffffffff // #-1 *)
  0xfa0b000f;       (* 0x1ab0: sbcs x15, x0, x11 *)
  0xfa0c0010;       (* 0x1ab4: sbcs x16, x0, x12 *)
  0xfa0d0011;       (* 0x1ab8: sbcs x17, x0, x13 *)
  0xd2803fe0;       (* 0x1abc: mov x0, #0x1ff // #511 *)
  0xda0e0000;       (* 0x1ac0: sbc x0, x0, x14 *)
  0xf24000df;       (* 0x1ac4: tst x6, #0x1 *)
  0x9a860026;       (* 0x1ac8: csel x6, x1, x6, eq // eq = none *)
  0x9a870047;       (* 0x1acc: csel x7, x2, x7, eq // eq = none *)
  0x9a880068;       (* 0x1ad0: csel x8, x3, x8, eq // eq = none *)
  0x9a890089;       (* 0x1ad4: csel x9, x4, x9, eq // eq = none *)
  0x9a8a00aa;       (* 0x1ad8: csel x10, x5, x10, eq // eq = none *)
  0x9a8b01eb;       (* 0x1adc: csel x11, x15, x11, eq // eq = none *)
  0x9a8c020c;       (* 0x1ae0: csel x12, x16, x12, eq // eq = none *)
  0x9a8d022d;       (* 0x1ae4: csel x13, x17, x13, eq // eq = none *)
  0x9a8e000e;       (* 0x1ae8: csel x14, x0, x14, eq // eq = none *)
  0xda9f13e0;       (* 0x1aec: csetm x0, eq // eq = none *)
  0x910b43e1;       (* 0x1af0: add x1, sp, #0x2d0 *)
  0xf9001420;       (* 0x1af4: str x0, [x1, #40] *)
  0x93c604e1;       (* 0x1af8: extr x1, x7, x6, #1 *)
  0x93c70502;       (* 0x1afc: extr x2, x8, x7, #1 *)
  0x93c80523;       (* 0x1b00: extr x3, x9, x8, #1 *)
  0x93c90544;       (* 0x1b04: extr x4, x10, x9, #1 *)
  0x93ca0565;       (* 0x1b08: extr x5, x11, x10, #1 *)
  0x93cb058f;       (* 0x1b0c: extr x15, x12, x11, #1 *)
  0x93cc05b0;       (* 0x1b10: extr x16, x13, x12, #1 *)
  0x93cd05d1;       (* 0x1b14: extr x17, x14, x13, #1 *)
  0xd341fdc0;       (* 0x1b18: lsr x0, x14, #1 *)
  0xb2770000;       (* 0x1b1c: orr x0, x0, #0x200 *)
  0x914007e6;       (* 0x1b20: add x6, sp, #0x1, lsl #12 *)
  0x912500c6;       (* 0x1b24: add x6, x6, #0x940 *)
  0xa90008c1;       (* 0x1b28: stp x1, x2, [x6] *)
  0xa90110c3;       (* 0x1b2c: stp x3, x4, [x6, #16] *)
  0xa9023cc5;       (* 0x1b30: stp x5, x15, [x6, #32] *)
  0xa90344d0;       (* 0x1b34: stp x16, x17, [x6, #48] *)
  0xa9047cc0;       (* 0x1b38: stp x0, xzr, [x6, #64] *)
  0xd2804083;       (* 0x1b3c: mov x3, #0x204 // #516 *)
  0xaa1f03ef;       (* 0x1b40: mov x15, xzr *)
  0xaa1f03e8;       (* 0x1b44: mov x8, xzr *)
  0x914007e5;       (* 0x1b48: add x5, sp, #0x1, lsl #12 *)
  0x912640a5;       (* 0x1b4c: add x5, x5, #0x990 *)
  0xd346fc67;       (* 0x1b50: lsr x7, x3, #6 *)
  0x92401469;       (* 0x1b54: and x9, x3, #0x3f *)
  0x8b070cc7;       (* 0x1b58: add x7, x6, x7, lsl #3 *)
  0xa9402cea;       (* 0x1b5c: ldp x10, x11, [x7] *)
  0x9ac9254a;       (* 0x1b60: lsr x10, x10, x9 *)
  0xd37ff96b;       (* 0x1b64: lsl x11, x11, #1 *)
  0xaa2903e9;       (* 0x1b68: mvn x9, x9 *)
  0x9ac9216b;       (* 0x1b6c: lsl x11, x11, x9 *)
  0xaa0b014a;       (* 0x1b70: orr x10, x10, x11 *)
  0x9240154a;       (* 0x1b74: and x10, x10, #0x3f *)
  0xd345154b;       (* 0x1b78: ubfx x11, x10, #5, #1 *)
  0xd100056c;       (* 0x1b7c: sub x12, x11, #0x1 *)
  0xca0a018c;       (* 0x1b80: eor x12, x12, x10 *)
  0x9240118c;       (* 0x1b84: and x12, x12, #0x1f *)
  0xd240016d;       (* 0x1b88: eor x13, x11, #0x1 *)
  0x9240018e;       (* 0x1b8c: and x14, x12, #0x1 *)
  0xca0e01ad;       (* 0x1b90: eor x13, x13, x14 *)
  0xca0801ad;       (* 0x1b94: eor x13, x13, x8 *)
  0x380014ac;       (* 0x1b98: strb w12, [x5], #1 *)
  0x380014ad;       (* 0x1b9c: strb w13, [x5], #1 *)
  0x924001e8;       (* 0x1ba0: and x8, x15, #0x1 *)
  0x910005ef;       (* 0x1ba4: add x15, x15, #0x1 *)
  0xf1001863;       (* 0x1ba8: subs x3, x3, #0x6 *)
  0x54fffd25;       (* 0x1bac: b.pl 1b50 <Lp521_jscalarmul_alt_kp_ct_rec> // b.nfrst *)
  0x928000a9;       (* 0x1bb0: mov x9, #0xfffffffffffffffa // #-6 *)
  0x9e670137;       (* 0x1bb4: fmov d23, x9 *)
  0xd280002a;       (* 0x1bb8: mov x10, #0x1 // #1 *)
  0x9e670158;       (* 0x1bbc: fmov d24, x10 *)
  0x6f00e419;       (* 0x1bc0: movi v25.2d, #0x0 *)
  0x6f00e41a;       (* 0x1bc4: movi v26.2d, #0x0 *)
  0xd2fb000b;       (* 0x1bc8: mov x11, #0xd800000000000000 // #-2882303761517117440 *)
  0x4e181d7a;       (* 0x1bcc: mov v26.d[1], x11 *)
  0x92800269;       (* 0x1bd0: mov x9, #0xffffffffffffffec // #-20 *)
  0xf2e9ffe9;       (* 0x1bd4: movk x9, #0x4fff, lsl #48 *)
  0x4e080d3b;       (* 0x1bd8: dup v27.2d, x9 *)
  0x9280072a;       (* 0x1bdc: mov x10, #0xffffffffffffffc6 // #-58 *)
  0x9e67015c;       (* 0x1be0: fmov d28, x10 *)
  0x9280070b;       (* 0x1be4: mov x11, #0xffffffffffffffc7 // #-57 *)
  0x4e181d7c;       (* 0x1be8: mov v28.d[1], x11 *)
  0x92ff8009;       (* 0x1bec: mov x9, #0x3ffffffffffffff // #288230376151711743 *)
  0x9e67013d;       (* 0x1bf0: fmov d29, x9 *)
  0x9e67013e;       (* 0x1bf4: fmov d30, x9 *)
  0x92ffc00a;       (* 0x1bf8: mov x10, #0x1ffffffffffffff // #144115188075855871 *)
  0x4e181d5e;       (* 0x1bfc: mov v30.d[1], x10 *)
  0x4e080d3f;       (* 0x1c00: dup v31.2d, x9 *)
  0x6f00e405;       (* 0x1c04: movi v5.2d, #0x0 *)
  0xd280010b;       (* 0x1c08: mov x11, #0x8 // #8 *)
  0x9e670166;       (* 0x1c0c: fmov d6, x11 *)
  0x910cc3ea;       (* 0x1c10: add x10, sp, #0x330 *)
  0xad001545;       (* 0x1c14: stp q5, q5, [x10] *)
  0xad011545;       (* 0x1c18: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c1c: str q5, [x10, #64] *)
  0x913bc3ea;       (* 0x1c20: add x10, sp, #0xef0 *)
  0xad001546;       (* 0x1c24: stp q6, q5, [x10] *)
  0xad011545;       (* 0x1c28: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c2c: str q5, [x10, #64] *)
  0x914007ea;       (* 0x1c30: add x10, sp, #0x1, lsl #12 *)
  0x910fc14a;       (* 0x1c34: add x10, x10, #0x3f0 *)
  0xad001546;       (* 0x1c38: stp q6, q5, [x10] *)
  0xad011545;       (* 0x1c3c: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c40: str q5, [x10, #64] *)
  0x914007ea;       (* 0x1c44: add x10, sp, #0x1, lsl #12 *)
  0x9111014a;       (* 0x1c48: add x10, x10, #0x440 *)
  0xad001546;       (* 0x1c4c: stp q6, q5, [x10] *)
  0xad011545;       (* 0x1c50: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c54: str q5, [x10, #64] *)
  0x914013ea;       (* 0x1c58: add x10, sp, #0x4, lsl #12 *)
  0x9106814a;       (* 0x1c5c: add x10, x10, #0x1a0 *)
  0xad001546;       (* 0x1c60: stp q6, q5, [x10] *)
  0xad011545;       (* 0x1c64: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c68: str q5, [x10, #64] *)
  0x914013ea;       (* 0x1c6c: add x10, sp, #0x4, lsl #12 *)
  0x9107c14a;       (* 0x1c70: add x10, x10, #0x1f0 *)
  0xad001546;       (* 0x1c74: stp q6, q5, [x10] *)
  0xad011545;       (* 0x1c78: stp q5, q5, [x10, #32] *)
  0x3d801145;       (* 0x1c7c: str q5, [x10, #64] *)
  0x9105c3e2;       (* 0x1c80: add x2, sp, #0x170 *)
  0xf10007ff;       (* 0x1c84: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x1c88: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1c8c: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1c90: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1c94: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1c98: movi v4.2d, #0x0 *)
  0x913f83e1;       (* 0x1c9c: add x1, sp, #0xfe0 *)
  0x910e03e4;       (* 0x1ca0: add x4, sp, #0x380 *)
  0x97fffa77;       (* 0x1ca4: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x913e43e1;       (* 0x1ca8: add x1, sp, #0xf90 *)
  0x914007e4;       (* 0x1cac: add x4, sp, #0x1, lsl #12 *)
  0x9100c084;       (* 0x1cb0: add x4, x4, #0x30 *)
  0x97fffa73;       (* 0x1cb4: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x913d03e0;       (* 0x1cb8: add x0, sp, #0xf40 *)
  0x914007e1;       (* 0x1cbc: add x1, sp, #0x1, lsl #12 *)
  0x9100c021;       (* 0x1cc0: add x1, x1, #0x30 *)
  0x914007e4;       (* 0x1cc4: add x4, sp, #0x1, lsl #12 *)
  0x91020084;       (* 0x1cc8: add x4, x4, #0x80 *)
  0x914007e5;       (* 0x1ccc: add x5, sp, #0x1, lsl #12 *)
  0x910340a5;       (* 0x1cd0: add x5, x5, #0xd0 *)
  0x97fffdab;       (* 0x1cd4: bl 1380 <Lp521_jscalarmul_alt_kp_vlin_uv0> *)
  0x914007e0;       (* 0x1cd8: add x0, sp, #0x1, lsl #12 *)
  0x91020000;       (* 0x1cdc: add x0, x0, #0x80 *)
  0x914007e1;       (* 0x1ce0: add x1, sp, #0x1, lsl #12 *)
  0x91034021;       (* 0x1ce4: add x1, x1, #0xd0 *)
  0x914007e4;       (* 0x1ce8: add x4, sp, #0x1, lsl #12 *)
  0x91048084;       (* 0x1cec: add x4, x4, #0x120 *)
  0x97fff8d4;       (* 0x1cf0: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e0;       (* 0x1cf4: add x0, sp, #0x1, lsl #12 *)
  0x91048000;       (* 0x1cf8: add x0, x0, #0x120 *)
  0x914007e4;       (* 0x1cfc: add x4, sp, #0x1, lsl #12 *)
  0x9105c084;       (* 0x1d00: add x4, x4, #0x170 *)
  0x97fffe0f;       (* 0x1d04: bl 1540 <Lp521_jscalarmul_alt_kp_vlin_24> *)
  0x913e43e0;       (* 0x1d08: add x0, sp, #0xf90 *)
  0x914007e4;       (* 0x1d0c: add x4, sp, #0x1, lsl #12 *)
  0x91160084;       (* 0x1d10: add x4, x4, #0x580 *)
  0x97fffe0b;       (* 0x1d14: bl 1540 <Lp521_jscalarmul_alt_kp_vlin_24> *)
  0x913d03e0;       (* 0x1d18: add x0, sp, #0xf40 *)
  0x914007e1;       (* 0x1d1c: add x1, sp, #0x1, lsl #12 *)
  0x91070021;       (* 0x1d20: add x1, x1, #0x1c0 *)
  0x914007e4;       (* 0x1d24: add x4, sp, #0x1, lsl #12 *)
  0x91084084;       (* 0x1d28: add x4, x4, #0x210 *)
  0x97fff8c5;       (* 0x1d2c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e1;       (* 0x1d30: add x1, sp, #0x1, lsl #12 *)
  0x91084021;       (* 0x1d34: add x1, x1, #0x210 *)
  0x914007e4;       (* 0x1d38: add x4, sp, #0x1, lsl #12 *)
  0x91290084;       (* 0x1d3c: add x4, x4, #0xa40 *)
  0x97fffa50;       (* 0x1d40: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e9;       (* 0x1d44: add x9, sp, #0x1, lsl #12 *)
  0x91290129;       (* 0x1d48: add x9, x9, #0xa40 *)
  0xad401925;       (* 0x1d4c: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x1d50: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x1d54: ldr q17, [x9, #64] *)
  0x4f4154a5;       (* 0x1d58: shl v5.2d, v5.2d, #1 *)
  0x6ee0b8a0;       (* 0x1d5c: neg v0.2d, v5.2d *)
  0x4f4154c6;       (* 0x1d60: shl v6.2d, v6.2d, #1 *)
  0x6ee0b8c1;       (* 0x1d64: neg v1.2d, v6.2d *)
  0x4f4154e7;       (* 0x1d68: shl v7.2d, v7.2d, #1 *)
  0x6ee0b8e2;       (* 0x1d6c: neg v2.2d, v7.2d *)
  0x4f415610;       (* 0x1d70: shl v16.2d, v16.2d, #1 *)
  0x6ee0ba03;       (* 0x1d74: neg v3.2d, v16.2d *)
  0x4f415631;       (* 0x1d78: shl v17.2d, v17.2d, #1 *)
  0x6ee0ba24;       (* 0x1d7c: neg v4.2d, v17.2d *)
  0x914007e0;       (* 0x1d80: add x0, sp, #0x1, lsl #12 *)
  0x9105c000;       (* 0x1d84: add x0, x0, #0x170 *)
  0x914007e1;       (* 0x1d88: add x1, sp, #0x1, lsl #12 *)
  0x91070021;       (* 0x1d8c: add x1, x1, #0x1c0 *)
  0x914007e4;       (* 0x1d90: add x4, sp, #0x1, lsl #12 *)
  0x91098084;       (* 0x1d94: add x4, x4, #0x260 *)
  0x97fff8aa;       (* 0x1d98: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x1d9c: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1da0: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1da4: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1da8: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1dac: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x1db0: add x0, sp, #0x1, lsl #12 *)
  0x91290000;       (* 0x1db4: add x0, x0, #0xa40 *)
  0x914007e1;       (* 0x1db8: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x1dbc: add x1, x1, #0x260 *)
  0x914007e4;       (* 0x1dc0: add x4, sp, #0x1, lsl #12 *)
  0x910e8084;       (* 0x1dc4: add x4, x4, #0x3a0 *)
  0x97fffd0e;       (* 0x1dc8: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007e1;       (* 0x1dcc: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x1dd0: add x1, x1, #0x3a0 *)
  0x914007e4;       (* 0x1dd4: add x4, sp, #0x1, lsl #12 *)
  0x912a4084;       (* 0x1dd8: add x4, x4, #0xa90 *)
  0x97fffa29;       (* 0x1ddc: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x1de0: add x0, sp, #0x1, lsl #12 *)
  0x91084000;       (* 0x1de4: add x0, x0, #0x210 *)
  0x914007e1;       (* 0x1de8: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x1dec: add x1, x1, #0x3a0 *)
  0x914007e4;       (* 0x1df0: add x4, sp, #0x1, lsl #12 *)
  0x912b8084;       (* 0x1df4: add x4, x4, #0xae0 *)
  0x97fff892;       (* 0x1df8: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e9;       (* 0x1dfc: add x9, sp, #0x1, lsl #12 *)
  0x912a4129;       (* 0x1e00: add x9, x9, #0xa90 *)
  0xad401925;       (* 0x1e04: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x1e08: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x1e0c: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x1e10: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x1e14: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x1e18: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x1e1c: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x1e20: neg v4.2d, v17.2d *)
  0x914007e0;       (* 0x1e24: add x0, sp, #0x1, lsl #12 *)
  0x91098000;       (* 0x1e28: add x0, x0, #0x260 *)
  0x914007e1;       (* 0x1e2c: add x1, sp, #0x1, lsl #12 *)
  0x912b8021;       (* 0x1e30: add x1, x1, #0xae0 *)
  0x914007e4;       (* 0x1e34: add x4, sp, #0x1, lsl #12 *)
  0x910c0084;       (* 0x1e38: add x4, x4, #0x300 *)
  0x97fff881;       (* 0x1e3c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x1e40: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1e44: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1e48: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1e4c: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1e50: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x1e54: add x0, sp, #0x1, lsl #12 *)
  0x912a4000;       (* 0x1e58: add x0, x0, #0xa90 *)
  0x914007e1;       (* 0x1e5c: add x1, sp, #0x1, lsl #12 *)
  0x910c0021;       (* 0x1e60: add x1, x1, #0x300 *)
  0x914007e4;       (* 0x1e64: add x4, sp, #0x1, lsl #12 *)
  0x910d4084;       (* 0x1e68: add x4, x4, #0x350 *)
  0x97fffce5;       (* 0x1e6c: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007e0;       (* 0x1e70: add x0, sp, #0x1, lsl #12 *)
  0x91290000;       (* 0x1e74: add x0, x0, #0xa40 *)
  0x914007e1;       (* 0x1e78: add x1, sp, #0x1, lsl #12 *)
  0x912b8021;       (* 0x1e7c: add x1, x1, #0xae0 *)
  0x914007e4;       (* 0x1e80: add x4, sp, #0x1, lsl #12 *)
  0x91098084;       (* 0x1e84: add x4, x4, #0x260 *)
  0x97fff86e;       (* 0x1e88: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e1;       (* 0x1e8c: add x1, sp, #0x1, lsl #12 *)
  0x910d4021;       (* 0x1e90: add x1, x1, #0x350 *)
  0x914007e4;       (* 0x1e94: add x4, sp, #0x1, lsl #12 *)
  0x910ac084;       (* 0x1e98: add x4, x4, #0x2b0 *)
  0x97fff9f9;       (* 0x1e9c: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x1ea0: add x0, sp, #0x1, lsl #12 *)
  0x910ac000;       (* 0x1ea4: add x0, x0, #0x2b0 *)
  0x914007e1;       (* 0x1ea8: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x1eac: add x1, x1, #0x260 *)
  0x914007e4;       (* 0x1eb0: add x4, sp, #0x1, lsl #12 *)
  0x912cc084;       (* 0x1eb4: add x4, x4, #0xb30 *)
  0x97fffcd2;       (* 0x1eb8: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007e9;       (* 0x1ebc: add x9, sp, #0x1, lsl #12 *)
  0x91098129;       (* 0x1ec0: add x9, x9, #0x260 *)
  0xad401925;       (* 0x1ec4: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x1ec8: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x1ecc: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x1ed0: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x1ed4: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x1ed8: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x1edc: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x1ee0: neg v4.2d, v17.2d *)
  0x914007e9;       (* 0x1ee4: add x9, sp, #0x1, lsl #12 *)
  0x910ac129;       (* 0x1ee8: add x9, x9, #0x2b0 *)
  0xad401925;       (* 0x1eec: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x1ef0: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x1ef4: ldr q17, [x9, #64] *)
  0x6ee58400;       (* 0x1ef8: sub v0.2d, v0.2d, v5.2d *)
  0x6ee68421;       (* 0x1efc: sub v1.2d, v1.2d, v6.2d *)
  0x6ee78442;       (* 0x1f00: sub v2.2d, v2.2d, v7.2d *)
  0x6ef08463;       (* 0x1f04: sub v3.2d, v3.2d, v16.2d *)
  0x6ef18484;       (* 0x1f08: sub v4.2d, v4.2d, v17.2d *)
  0x914007e0;       (* 0x1f0c: add x0, sp, #0x1, lsl #12 *)
  0x910c0000;       (* 0x1f10: add x0, x0, #0x300 *)
  0x914007e1;       (* 0x1f14: add x1, sp, #0x1, lsl #12 *)
  0x912cc021;       (* 0x1f18: add x1, x1, #0xb30 *)
  0x914007e4;       (* 0x1f1c: add x4, sp, #0x1, lsl #12 *)
  0x912e0084;       (* 0x1f20: add x4, x4, #0xb80 *)
  0x97fff847;       (* 0x1f24: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x1f28: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1f2c: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1f30: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1f34: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1f38: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x1f3c: add x0, sp, #0x1, lsl #12 *)
  0x912e0000;       (* 0x1f40: add x0, x0, #0xb80 *)
  0x914007e1;       (* 0x1f44: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x1f48: add x1, x1, #0x260 *)
  0x914007e4;       (* 0x1f4c: add x4, sp, #0x1, lsl #12 *)
  0x910e8084;       (* 0x1f50: add x4, x4, #0x3a0 *)
  0x97fffcab;       (* 0x1f54: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007fc;       (* 0x1f58: add x28, sp, #0x1, lsl #12 *)
  0x912e039c;       (* 0x1f5c: add x28, x28, #0xb80 *)
  0x6f00e400;       (* 0x1f60: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1f64: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1f68: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1f6c: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1f70: movi v4.2d, #0x0 *)
  0x914007e1;       (* 0x1f74: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x1f78: add x1, x1, #0x3a0 *)
  0x914007e4;       (* 0x1f7c: add x4, sp, #0x1, lsl #12 *)
  0x910c0084;       (* 0x1f80: add x4, x4, #0x300 *)
  0x97fff9bf;       (* 0x1f84: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x1f88: add x0, sp, #0x1, lsl #12 *)
  0x910d4000;       (* 0x1f8c: add x0, x0, #0x350 *)
  0x914007e1;       (* 0x1f90: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x1f94: add x1, x1, #0x3a0 *)
  0x91028384;       (* 0x1f98: add x4, x28, #0xa0 *)
  0x97fff829;       (* 0x1f9c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e9;       (* 0x1fa0: add x9, sp, #0x1, lsl #12 *)
  0x910c0129;       (* 0x1fa4: add x9, x9, #0x300 *)
  0xad401925;       (* 0x1fa8: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x1fac: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x1fb0: ldr q17, [x9, #64] *)
  0x4ea51ca0;       (* 0x1fb4: mov v0.16b, v5.16b *)
  0x4ea61cc1;       (* 0x1fb8: mov v1.16b, v6.16b *)
  0x4ea71ce2;       (* 0x1fbc: mov v2.16b, v7.16b *)
  0x4eb01e03;       (* 0x1fc0: mov v3.16b, v16.16b *)
  0x4eb11e24;       (* 0x1fc4: mov v4.16b, v17.16b *)
  0x914007e0;       (* 0x1fc8: add x0, sp, #0x1, lsl #12 *)
  0x91098000;       (* 0x1fcc: add x0, x0, #0x260 *)
  0x91028381;       (* 0x1fd0: add x1, x28, #0xa0 *)
  0x91014384;       (* 0x1fd4: add x4, x28, #0x50 *)
  0x97fff81a;       (* 0x1fd8: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x1fdc: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x1fe0: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x1fe4: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x1fe8: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x1fec: movi v4.2d, #0x0 *)
  0x91014380;       (* 0x1ff0: add x0, x28, #0x50 *)
  0x914007e1;       (* 0x1ff4: add x1, sp, #0x1, lsl #12 *)
  0x910c0021;       (* 0x1ff8: add x1, x1, #0x300 *)
  0x914007e4;       (* 0x1ffc: add x4, sp, #0x1, lsl #12 *)
  0x910d4084;       (* 0x2000: add x4, x4, #0x350 *)
  0x97fffcaf;       (* 0x2004: bl 12c0 <Lp521_jscalarmul_alt_kp_vlin_add> *)
  0x91000380;       (* 0x2008: add x0, x28, #0x0 *)
  0x91028381;       (* 0x200c: add x1, x28, #0xa0 *)
  0x914007e4;       (* 0x2010: add x4, sp, #0x1, lsl #12 *)
  0x91098084;       (* 0x2014: add x4, x4, #0x260 *)
  0x97fff80a;       (* 0x2018: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e1;       (* 0x201c: add x1, sp, #0x1, lsl #12 *)
  0x910d4021;       (* 0x2020: add x1, x1, #0x350 *)
  0x914007e4;       (* 0x2024: add x4, sp, #0x1, lsl #12 *)
  0x910ac084;       (* 0x2028: add x4, x4, #0x2b0 *)
  0x97fff995;       (* 0x202c: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x2030: add x0, sp, #0x1, lsl #12 *)
  0x910ac000;       (* 0x2034: add x0, x0, #0x2b0 *)
  0x914007e1;       (* 0x2038: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x203c: add x1, x1, #0x260 *)
  0x9103c384;       (* 0x2040: add x4, x28, #0xf0 *)
  0x97fffc6f;       (* 0x2044: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007e9;       (* 0x2048: add x9, sp, #0x1, lsl #12 *)
  0x91098129;       (* 0x204c: add x9, x9, #0x260 *)
  0xad401925;       (* 0x2050: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x2054: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2058: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x205c: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x2060: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x2064: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x2068: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x206c: neg v4.2d, v17.2d *)
  0x914007e9;       (* 0x2070: add x9, sp, #0x1, lsl #12 *)
  0x910ac129;       (* 0x2074: add x9, x9, #0x2b0 *)
  0xad401925;       (* 0x2078: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x207c: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2080: ldr q17, [x9, #64] *)
  0x6ee58400;       (* 0x2084: sub v0.2d, v0.2d, v5.2d *)
  0x6ee68421;       (* 0x2088: sub v1.2d, v1.2d, v6.2d *)
  0x6ee78442;       (* 0x208c: sub v2.2d, v2.2d, v7.2d *)
  0x6ef08463;       (* 0x2090: sub v3.2d, v3.2d, v16.2d *)
  0x6ef18484;       (* 0x2094: sub v4.2d, v4.2d, v17.2d *)
  0x914007e0;       (* 0x2098: add x0, sp, #0x1, lsl #12 *)
  0x910c0000;       (* 0x209c: add x0, x0, #0x300 *)
  0x9103c381;       (* 0x20a0: add x1, x28, #0xf0 *)
  0x91050384;       (* 0x20a4: add x4, x28, #0x140 *)
  0x97fff7e6;       (* 0x20a8: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x20ac: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x20b0: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x20b4: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x20b8: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x20bc: movi v4.2d, #0x0 *)
  0x91050380;       (* 0x20c0: add x0, x28, #0x140 *)
  0x914007e1;       (* 0x20c4: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x20c8: add x1, x1, #0x260 *)
  0x914007e4;       (* 0x20cc: add x4, sp, #0x1, lsl #12 *)
  0x910e8084;       (* 0x20d0: add x4, x4, #0x3a0 *)
  0x97fffc4b;       (* 0x20d4: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x9105039c;       (* 0x20d8: add x28, x28, #0x140 *)
  0x914007e1;       (* 0x20dc: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x20e0: add x1, x1, #0x3a0 *)
  0x914007e4;       (* 0x20e4: add x4, sp, #0x1, lsl #12 *)
  0x910c0084;       (* 0x20e8: add x4, x4, #0x300 *)
  0x97fff965;       (* 0x20ec: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x20f0: add x0, sp, #0x1, lsl #12 *)
  0x910d4000;       (* 0x20f4: add x0, x0, #0x350 *)
  0x914007e1;       (* 0x20f8: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x20fc: add x1, x1, #0x3a0 *)
  0x91028384;       (* 0x2100: add x4, x28, #0xa0 *)
  0x97fff7cf;       (* 0x2104: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e9;       (* 0x2108: add x9, sp, #0x1, lsl #12 *)
  0x910c0129;       (* 0x210c: add x9, x9, #0x300 *)
  0xad401925;       (* 0x2110: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x2114: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2118: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x211c: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x2120: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x2124: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x2128: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x212c: neg v4.2d, v17.2d *)
  0x914007e0;       (* 0x2130: add x0, sp, #0x1, lsl #12 *)
  0x91098000;       (* 0x2134: add x0, x0, #0x260 *)
  0x91028381;       (* 0x2138: add x1, x28, #0xa0 *)
  0x91014384;       (* 0x213c: add x4, x28, #0x50 *)
  0x97fff7c0;       (* 0x2140: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x2144: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x2148: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x214c: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2150: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2154: movi v4.2d, #0x0 *)
  0x91014380;       (* 0x2158: add x0, x28, #0x50 *)
  0x914007e1;       (* 0x215c: add x1, sp, #0x1, lsl #12 *)
  0x910c0021;       (* 0x2160: add x1, x1, #0x300 *)
  0x914007e4;       (* 0x2164: add x4, sp, #0x1, lsl #12 *)
  0x910d4084;       (* 0x2168: add x4, x4, #0x350 *)
  0x97fffc25;       (* 0x216c: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x91000380;       (* 0x2170: add x0, x28, #0x0 *)
  0x91028381;       (* 0x2174: add x1, x28, #0xa0 *)
  0x914007e4;       (* 0x2178: add x4, sp, #0x1, lsl #12 *)
  0x91098084;       (* 0x217c: add x4, x4, #0x260 *)
  0x97fff7b0;       (* 0x2180: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e1;       (* 0x2184: add x1, sp, #0x1, lsl #12 *)
  0x910d4021;       (* 0x2188: add x1, x1, #0x350 *)
  0x914007e4;       (* 0x218c: add x4, sp, #0x1, lsl #12 *)
  0x910ac084;       (* 0x2190: add x4, x4, #0x2b0 *)
  0x97fff93b;       (* 0x2194: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x2198: add x0, sp, #0x1, lsl #12 *)
  0x910ac000;       (* 0x219c: add x0, x0, #0x2b0 *)
  0x914007e1;       (* 0x21a0: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x21a4: add x1, x1, #0x260 *)
  0x9103c384;       (* 0x21a8: add x4, x28, #0xf0 *)
  0x97fffc15;       (* 0x21ac: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x914007e9;       (* 0x21b0: add x9, sp, #0x1, lsl #12 *)
  0x91098129;       (* 0x21b4: add x9, x9, #0x260 *)
  0xad401925;       (* 0x21b8: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x21bc: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x21c0: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x21c4: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x21c8: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x21cc: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x21d0: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x21d4: neg v4.2d, v17.2d *)
  0x914007e9;       (* 0x21d8: add x9, sp, #0x1, lsl #12 *)
  0x910ac129;       (* 0x21dc: add x9, x9, #0x2b0 *)
  0xad401925;       (* 0x21e0: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x21e4: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x21e8: ldr q17, [x9, #64] *)
  0x6ee58400;       (* 0x21ec: sub v0.2d, v0.2d, v5.2d *)
  0x6ee68421;       (* 0x21f0: sub v1.2d, v1.2d, v6.2d *)
  0x6ee78442;       (* 0x21f4: sub v2.2d, v2.2d, v7.2d *)
  0x6ef08463;       (* 0x21f8: sub v3.2d, v3.2d, v16.2d *)
  0x6ef18484;       (* 0x21fc: sub v4.2d, v4.2d, v17.2d *)
  0x914007e0;       (* 0x2200: add x0, sp, #0x1, lsl #12 *)
  0x910c0000;       (* 0x2204: add x0, x0, #0x300 *)
  0x9103c381;       (* 0x2208: add x1, x28, #0xf0 *)
  0x91050384;       (* 0x220c: add x4, x28, #0x140 *)
  0x97fff78c;       (* 0x2210: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x2214: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x2218: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x221c: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2220: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2224: movi v4.2d, #0x0 *)
  0x91050380;       (* 0x2228: add x0, x28, #0x140 *)
  0x914007e1;       (* 0x222c: add x1, sp, #0x1, lsl #12 *)
  0x91098021;       (* 0x2230: add x1, x1, #0x260 *)
  0x914007e4;       (* 0x2234: add x4, sp, #0x1, lsl #12 *)
  0x910e8084;       (* 0x2238: add x4, x4, #0x3a0 *)
  0x97fffbf1;       (* 0x223c: bl 1200 <Lp521_jscalarmul_alt_kp_vlin_sub> *)
  0x9105039c;       (* 0x2240: add x28, x28, #0x140 *)
  0x914013e9;       (* 0x2244: add x9, sp, #0x4, lsl #12 *)
  0x91040129;       (* 0x2248: add x9, x9, #0x100 *)
  0xeb09039f;       (* 0x224c: cmp x28, x9 *)
  0x54ffe881;       (* 0x2250: b.ne 1f60 <Lp521_jscalarmul_alt_kp_ct_fwd> // b.any *)
  0xf10007ff;       (* 0x2254: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x2258: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x225c: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x2260: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2264: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2268: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x226c: add x0, sp, #0x1, lsl #12 *)
  0x910d4000;       (* 0x2270: add x0, x0, #0x350 *)
  0x914007e1;       (* 0x2274: add x1, sp, #0x1, lsl #12 *)
  0x910e8021;       (* 0x2278: add x1, x1, #0x3a0 *)
  0x914007e4;       (* 0x227c: add x4, sp, #0x1, lsl #12 *)
  0x910c0084;       (* 0x2280: add x4, x4, #0x300 *)
  0x97fff76f;       (* 0x2284: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e9;       (* 0x2288: add x9, sp, #0x1, lsl #12 *)
  0x910c0129;       (* 0x228c: add x9, x9, #0x300 *)
  0xad401925;       (* 0x2290: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x2294: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2298: ldr q17, [x9, #64] *)
  0x4ea51ca0;       (* 0x229c: mov v0.16b, v5.16b *)
  0x4ea61cc1;       (* 0x22a0: mov v1.16b, v6.16b *)
  0x4ea71ce2;       (* 0x22a4: mov v2.16b, v7.16b *)
  0x4eb01e03;       (* 0x22a8: mov v3.16b, v16.16b *)
  0x4eb11e24;       (* 0x22ac: mov v4.16b, v17.16b *)
  0x914007e0;       (* 0x22b0: add x0, sp, #0x1, lsl #12 *)
  0x910fc000;       (* 0x22b4: add x0, x0, #0x3f0 *)
  0x91028381;       (* 0x22b8: add x1, x28, #0xa0 *)
  0x91014384;       (* 0x22bc: add x4, x28, #0x50 *)
  0x97fff760;       (* 0x22c0: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xd503201f;       (* 0x22c4: nop *)
  0xd503201f;       (* 0x22c8: nop *)
  0xd503201f;       (* 0x22cc: nop *)
  0x6f00e400;       (* 0x22d0: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x22d4: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x22d8: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x22dc: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x22e0: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x22e4: add x0, sp, #0x1, lsl #12 *)
  0x91110000;       (* 0x22e8: add x0, x0, #0x440 *)
  0x9103c381;       (* 0x22ec: add x1, x28, #0xf0 *)
  0x914007e4;       (* 0x22f0: add x4, sp, #0x1, lsl #12 *)
  0x910fc084;       (* 0x22f4: add x4, x4, #0x3f0 *)
  0x97fff752;       (* 0x22f8: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x910cc3fb;       (* 0x22fc: add x27, sp, #0x330 *)
  0xea1f03ff;       (* 0x2300: tst xzr, xzr *)
  0x91000380;       (* 0x2304: add x0, x28, #0x0 *)
  0x914007e1;       (* 0x2308: add x1, sp, #0x1, lsl #12 *)
  0x910fc021;       (* 0x230c: add x1, x1, #0x3f0 *)
  0x914007e4;       (* 0x2310: add x4, sp, #0x1, lsl #12 *)
  0x91110084;       (* 0x2314: add x4, x4, #0x440 *)
  0x97fff74a;       (* 0x2318: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xf10007ff;       (* 0x231c: cmp sp, #0x1 *)
  0x91014380;       (* 0x2320: add x0, x28, #0x50 *)
  0x914007e1;       (* 0x2324: add x1, sp, #0x1, lsl #12 *)
  0x91124021;       (* 0x2328: add x1, x1, #0x490 *)
  0x91000384;       (* 0x232c: add x4, x28, #0x0 *)
  0x97fff744;       (* 0x2330: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e0;       (* 0x2334: add x0, sp, #0x1, lsl #12 *)
  0x910fc000;       (* 0x2338: add x0, x0, #0x3f0 *)
  0xd1028381;       (* 0x233c: sub x1, x28, #0xa0 *)
  0x91014384;       (* 0x2340: add x4, x28, #0x50 *)
  0x97fff73f;       (* 0x2344: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xd105039c;       (* 0x2348: sub x28, x28, #0x140 *)
  0x914007e9;       (* 0x234c: add x9, sp, #0x1, lsl #12 *)
  0x91240129;       (* 0x2350: add x9, x9, #0x900 *)
  0xeb09039f;       (* 0x2354: cmp x28, x9 *)
  0x54fffbc1;       (* 0x2358: b.ne 22d0 <Lp521_jscalarmul_alt_kp_ct_bwd> // b.any *)
  0xf10007ff;       (* 0x235c: cmp sp, #0x1 *)
  0x914007e9;       (* 0x2360: add x9, sp, #0x1, lsl #12 *)
  0x91290129;       (* 0x2364: add x9, x9, #0xa40 *)
  0x914007eb;       (* 0x2368: add x11, sp, #0x1, lsl #12 *)
  0x9126416b;       (* 0x236c: add x11, x11, #0x990 *)
  0x3940016c;       (* 0x2370: ldrb w12, [x11] *)
  0x3940056d;       (* 0x2374: ldrb w13, [x11, #1] *)
  0x913943ee;       (* 0x2378: add x14, sp, #0xe50 *)
  0x97fffcc1;       (* 0x237c: bl 1680 <Lp521_jscalarmul_alt_kp_lookup> *)
  0xf10007ff;       (* 0x2380: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x2384: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x2388: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x238c: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2390: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2394: movi v4.2d, #0x0 *)
  0x914007e0;       (* 0x2398: add x0, sp, #0x1, lsl #12 *)
  0x9100c000;       (* 0x239c: add x0, x0, #0x30 *)
  0x914007e1;       (* 0x23a0: add x1, sp, #0x1, lsl #12 *)
  0x91070021;       (* 0x23a4: add x1, x1, #0x1c0 *)
  0x910e03e4;       (* 0x23a8: add x4, sp, #0x380 *)
  0x97fff725;       (* 0x23ac: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x913f83e0;       (* 0x23b0: add x0, sp, #0xfe0 *)
  0x914007e1;       (* 0x23b4: add x1, sp, #0x1, lsl #12 *)
  0x91160021;       (* 0x23b8: add x1, x1, #0x580 *)
  0x914007e4;       (* 0x23bc: add x4, sp, #0x1, lsl #12 *)
  0x91138084;       (* 0x23c0: add x4, x4, #0x4e0 *)
  0x97fff71f;       (* 0x23c4: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e0;       (* 0x23c8: add x0, sp, #0x1, lsl #12 *)
  0x91138000;       (* 0x23cc: add x0, x0, #0x4e0 *)
  0x914007e1;       (* 0x23d0: add x1, sp, #0x1, lsl #12 *)
  0x910fc021;       (* 0x23d4: add x1, x1, #0x3f0 *)
  0x914007e4;       (* 0x23d8: add x4, sp, #0x1, lsl #12 *)
  0x9114c084;       (* 0x23dc: add x4, x4, #0x530 *)
  0x97fff718;       (* 0x23e0: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e0;       (* 0x23e4: add x0, sp, #0x1, lsl #12 *)
  0x9114c000;       (* 0x23e8: add x0, x0, #0x530 *)
  0x914007e1;       (* 0x23ec: add x1, sp, #0x1, lsl #12 *)
  0x91138021;       (* 0x23f0: add x1, x1, #0x4e0 *)
  0x914007e4;       (* 0x23f4: add x4, sp, #0x1, lsl #12 *)
  0x91188084;       (* 0x23f8: add x4, x4, #0x620 *)
  0x97fff711;       (* 0x23fc: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x913943e0;       (* 0x2400: add x0, sp, #0xe50 *)
  0x914007e1;       (* 0x2404: add x1, sp, #0x1, lsl #12 *)
  0x91188021;       (* 0x2408: add x1, x1, #0x620 *)
  0x912043e4;       (* 0x240c: add x4, sp, #0x810 *)
  0x912183e5;       (* 0x2410: add x5, sp, #0x860 *)
  0x97fffbdb;       (* 0x2414: bl 1380 <Lp521_jscalarmul_alt_kp_vlin_uv0> *)
  0x914007e0;       (* 0x2418: add x0, sp, #0x1, lsl #12 *)
  0x91188000;       (* 0x241c: add x0, x0, #0x620 *)
  0x914007e4;       (* 0x2420: add x4, sp, #0x1, lsl #12 *)
  0x9119c084;       (* 0x2424: add x4, x4, #0x670 *)
  0x97fffc46;       (* 0x2428: bl 1540 <Lp521_jscalarmul_alt_kp_vlin_24> *)
  0x913a83e0;       (* 0x242c: add x0, sp, #0xea0 *)
  0xaa0003e1;       (* 0x2430: mov x1, x0 *)
  0x914007e4;       (* 0x2434: add x4, sp, #0x1, lsl #12 *)
  0x91200084;       (* 0x2438: add x4, x4, #0x800 *)
  0x97fff701;       (* 0x243c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x914007e0;       (* 0x2440: add x0, sp, #0x1, lsl #12 *)
  0x91200000;       (* 0x2444: add x0, x0, #0x800 *)
  0x914007e1;       (* 0x2448: add x1, sp, #0x1, lsl #12 *)
  0x91110021;       (* 0x244c: add x1, x1, #0x440 *)
  0x911c83e4;       (* 0x2450: add x4, sp, #0x720 *)
  0x97fff6fb;       (* 0x2454: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x913943e9;       (* 0x2458: add x9, sp, #0xe50 *)
  0x911b43ea;       (* 0x245c: add x10, sp, #0x6d0 *)
  0xa940312b;       (* 0x2460: ldp x11, x12, [x9] *)
  0xa941392d;       (* 0x2464: ldp x13, x14, [x9, #16] *)
  0xa900314b;       (* 0x2468: stp x11, x12, [x10] *)
  0xa901394d;       (* 0x246c: stp x13, x14, [x10, #16] *)
  0xa942312b;       (* 0x2470: ldp x11, x12, [x9, #32] *)
  0xa943392d;       (* 0x2474: ldp x13, x14, [x9, #48] *)
  0xa902314b;       (* 0x2478: stp x11, x12, [x10, #32] *)
  0xa903394d;       (* 0x247c: stp x13, x14, [x10, #48] *)
  0xa944312b;       (* 0x2480: ldp x11, x12, [x9, #64] *)
  0xa904314b;       (* 0x2484: stp x11, x12, [x10, #64] *)
  0x913a83e9;       (* 0x2488: add x9, sp, #0xea0 *)
  0x911dc3ea;       (* 0x248c: add x10, sp, #0x770 *)
  0xa940312b;       (* 0x2490: ldp x11, x12, [x9] *)
  0xa941392d;       (* 0x2494: ldp x13, x14, [x9, #16] *)
  0xa900314b;       (* 0x2498: stp x11, x12, [x10] *)
  0xa901394d;       (* 0x249c: stp x13, x14, [x10, #16] *)
  0xa942312b;       (* 0x24a0: ldp x11, x12, [x9, #32] *)
  0xa943392d;       (* 0x24a4: ldp x13, x14, [x9, #48] *)
  0xa902314b;       (* 0x24a8: stp x11, x12, [x10, #32] *)
  0xa903394d;       (* 0x24ac: stp x13, x14, [x10, #48] *)
  0xa944312b;       (* 0x24b0: ldp x11, x12, [x9, #64] *)
  0xa904314b;       (* 0x24b4: stp x11, x12, [x10, #64] *)
  0x913bc3e9;       (* 0x24b8: add x9, sp, #0xef0 *)
  0x911f03ea;       (* 0x24bc: add x10, sp, #0x7c0 *)
  0xa940312b;       (* 0x24c0: ldp x11, x12, [x9] *)
  0xa941392d;       (* 0x24c4: ldp x13, x14, [x9, #16] *)
  0xa900314b;       (* 0x24c8: stp x11, x12, [x10] *)
  0xa901394d;       (* 0x24cc: stp x13, x14, [x10, #16] *)
  0xa942312b;       (* 0x24d0: ldp x11, x12, [x9, #32] *)
  0xa943392d;       (* 0x24d4: ldp x13, x14, [x9, #48] *)
  0xa902314b;       (* 0x24d8: stp x11, x12, [x10, #32] *)
  0xa903394d;       (* 0x24dc: stp x13, x14, [x10, #48] *)
  0xa944312b;       (* 0x24e0: ldp x11, x12, [x9, #64] *)
  0xa904314b;       (* 0x24e4: stp x11, x12, [x10, #64] *)
  0x6f00e400;       (* 0x24e8: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x24ec: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x24f0: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x24f4: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x24f8: movi v4.2d, #0x0 *)
  0x911dc3e1;       (* 0x24fc: add x1, sp, #0x770 *)
  0x914007e4;       (* 0x2500: add x4, sp, #0x1, lsl #12 *)
  0x911c4084;       (* 0x2504: add x4, x4, #0x710 *)
  0x97fff85e;       (* 0x2508: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x914007e0;       (* 0x250c: add x0, sp, #0x1, lsl #12 *)
  0x911c4000;       (* 0x2510: add x0, x0, #0x710 *)
  0x914007e4;       (* 0x2514: add x4, sp, #0x1, lsl #12 *)
  0x911d8084;       (* 0x2518: add x4, x4, #0x760 *)
  0x97fffc09;       (* 0x251c: bl 1540 <Lp521_jscalarmul_alt_kp_vlin_24> *)
  0x910b43ea;       (* 0x2520: add x10, sp, #0x2d0 *)
  0x914007eb;       (* 0x2524: add x11, sp, #0x1, lsl #12 *)
  0x9129016b;       (* 0x2528: add x11, x11, #0xa40 *)
  0x914007ec;       (* 0x252c: add x12, sp, #0x1, lsl #12 *)
  0x9126498c;       (* 0x2530: add x12, x12, #0x992 *)
  0xf900094b;       (* 0x2534: str x11, [x10, #16] *)
  0xf9000d4c;       (* 0x2538: str x12, [x10, #24] *)
  0xd2800acb;       (* 0x253c: mov x11, #0x56 // #86 *)
  0xf900114b;       (* 0x2540: str x11, [x10, #32] *)
  0xd503201f;       (* 0x2544: nop *)
  0xd503201f;       (* 0x2548: nop *)
  0xd503201f;       (* 0x254c: nop *)
  0xd503201f;       (* 0x2550: nop *)
  0xd503201f;       (* 0x2554: nop *)
  0xd503201f;       (* 0x2558: nop *)
  0xd503201f;       (* 0x255c: nop *)
  0xd503201f;       (* 0x2560: nop *)
  0xd503201f;       (* 0x2564: nop *)
  0xd503201f;       (* 0x2568: nop *)
  0xd503201f;       (* 0x256c: nop *)
  0xd503201f;       (* 0x2570: nop *)
  0xd503201f;       (* 0x2574: nop *)
  0xd503201f;       (* 0x2578: nop *)
  0xd503201f;       (* 0x257c: nop *)
  0x910b43ea;       (* 0x2580: add x10, sp, #0x2d0 *)
  0xf9400949;       (* 0x2584: ldr x9, [x10, #16] *)
  0xf9400d4b;       (* 0x2588: ldr x11, [x10, #24] *)
  0x3940016c;       (* 0x258c: ldrb w12, [x11] *)
  0x3940056d;       (* 0x2590: ldrb w13, [x11, #1] *)
  0x9100096b;       (* 0x2594: add x11, x11, #0x2 *)
  0xf9000d4b;       (* 0x2598: str x11, [x10, #24] *)
  0x913943ee;       (* 0x259c: add x14, sp, #0xe50 *)
  0x97fffc38;       (* 0x25a0: bl 1680 <Lp521_jscalarmul_alt_kp_lookup> *)
  0xf10007ff;       (* 0x25a4: cmp sp, #0x1 *)
  0xd28000bc;       (* 0x25a8: mov x28, #0x5 // #5 *)
  0xd503201f;       (* 0x25ac: nop *)
  0x6f00e400;       (* 0x25b0: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x25b4: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x25b8: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x25bc: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x25c0: movi v4.2d, #0x0 *)
  0x912043e0;       (* 0x25c4: add x0, sp, #0x810 *)
  0x912183e1;       (* 0x25c8: add x1, sp, #0x860 *)
  0x9122c3e4;       (* 0x25cc: add x4, sp, #0x8b0 *)
  0x97fff69c;       (* 0x25d0: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x9122c3e9;       (* 0x25d4: add x9, sp, #0x8b0 *)
  0xad400520;       (* 0x25d8: ldp q0, q1, [x9] *)
  0xad410d22;       (* 0x25dc: ldp q2, q3, [x9, #32] *)
  0x3dc01124;       (* 0x25e0: ldr q4, [x9, #64] *)
  0x911c83e9;       (* 0x25e4: add x9, sp, #0x720 *)
  0xad404d32;       (* 0x25e8: ldp q18, q19, [x9] *)
  0xad415534;       (* 0x25ec: ldp q20, q21, [x9, #32] *)
  0x3dc01128;       (* 0x25f0: ldr q8, [x9, #64] *)
  0x6ef28400;       (* 0x25f4: sub v0.2d, v0.2d, v18.2d *)
  0x6ef38421;       (* 0x25f8: sub v1.2d, v1.2d, v19.2d *)
  0x6ef48442;       (* 0x25fc: sub v2.2d, v2.2d, v20.2d *)
  0x6ef58463;       (* 0x2600: sub v3.2d, v3.2d, v21.2d *)
  0x6ee88484;       (* 0x2604: sub v4.2d, v4.2d, v8.2d *)
  0x911b43e0;       (* 0x2608: add x0, sp, #0x6d0 *)
  0x9122c3e1;       (* 0x260c: add x1, sp, #0x8b0 *)
  0x912403e4;       (* 0x2610: add x4, sp, #0x900 *)
  0x97fff68b;       (* 0x2614: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x2618: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x261c: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x2620: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2624: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2628: movi v4.2d, #0x0 *)
  0x912403e1;       (* 0x262c: add x1, sp, #0x900 *)
  0x912543e4;       (* 0x2630: add x4, sp, #0x950 *)
  0x97fff813;       (* 0x2634: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x912543e9;       (* 0x2638: add x9, sp, #0x950 *)
  0xad401925;       (* 0x263c: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x2640: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2644: ldr q17, [x9, #64] *)
  0x4f4154a0;       (* 0x2648: shl v0.2d, v5.2d, #1 *)
  0x4ee58400;       (* 0x264c: add v0.2d, v0.2d, v5.2d *)
  0x6ee0b800;       (* 0x2650: neg v0.2d, v0.2d *)
  0x4f4154c1;       (* 0x2654: shl v1.2d, v6.2d, #1 *)
  0x4ee68421;       (* 0x2658: add v1.2d, v1.2d, v6.2d *)
  0x6ee0b821;       (* 0x265c: neg v1.2d, v1.2d *)
  0x4f4154e2;       (* 0x2660: shl v2.2d, v7.2d, #1 *)
  0x4ee78442;       (* 0x2664: add v2.2d, v2.2d, v7.2d *)
  0x6ee0b842;       (* 0x2668: neg v2.2d, v2.2d *)
  0x4f415603;       (* 0x266c: shl v3.2d, v16.2d, #1 *)
  0x4ef08463;       (* 0x2670: add v3.2d, v3.2d, v16.2d *)
  0x6ee0b863;       (* 0x2674: neg v3.2d, v3.2d *)
  0x4f415624;       (* 0x2678: shl v4.2d, v17.2d, #1 *)
  0x4ef18484;       (* 0x267c: add v4.2d, v4.2d, v17.2d *)
  0x6ee0b884;       (* 0x2680: neg v4.2d, v4.2d *)
  0x911b43fb;       (* 0x2684: add x27, sp, #0x6d0 *)
  0xea1f03ff;       (* 0x2688: tst xzr, xzr *)
  0x9122c3e1;       (* 0x268c: add x1, sp, #0x8b0 *)
  0x912683e4;       (* 0x2690: add x4, sp, #0x9a0 *)
  0x97fff7fb;       (* 0x2694: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0xf10007ff;       (* 0x2698: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x269c: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x26a0: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x26a4: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x26a8: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x26ac: movi v4.2d, #0x0 *)
  0x912403e0;       (* 0x26b0: add x0, sp, #0x900 *)
  0x912683e1;       (* 0x26b4: add x1, sp, #0x9a0 *)
  0x9127c3e4;       (* 0x26b8: add x4, sp, #0x9f0 *)
  0x97fff661;       (* 0x26bc: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x9127c3fb;       (* 0x26c0: add x27, sp, #0x9f0 *)
  0xea1f03ff;       (* 0x26c4: tst xzr, xzr *)
  0x911dc3e0;       (* 0x26c8: add x0, sp, #0x770 *)
  0x911f03e1;       (* 0x26cc: add x1, sp, #0x7c0 *)
  0x911c83e4;       (* 0x26d0: add x4, sp, #0x720 *)
  0x97fff65b;       (* 0x26d4: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xf10007ff;       (* 0x26d8: cmp sp, #0x1 *)
  0x911dc3e1;       (* 0x26dc: add x1, sp, #0x770 *)
  0x911f03e4;       (* 0x26e0: add x4, sp, #0x7c0 *)
  0x97fff7e7;       (* 0x26e4: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x912683e0;       (* 0x26e8: add x0, sp, #0x9a0 *)
  0x911dc3e1;       (* 0x26ec: add x1, sp, #0x770 *)
  0x912403e3;       (* 0x26f0: add x3, sp, #0x900 *)
  0x912043e4;       (* 0x26f4: add x4, sp, #0x810 *)
  0x912183e5;       (* 0x26f8: add x5, sp, #0x860 *)
  0x97fff951;       (* 0x26fc: bl c40 <Lp521_jscalarmul_alt_kp_lin_uv> *)
  0xf100079c;       (* 0x2700: subs x28, x28, #0x1 *)
  0x54fff561;       (* 0x2704: b.ne 25b0 <Lp521_jscalarmul_alt_kp_dbl> // b.any *)
  0xf10007ff;       (* 0x2708: cmp sp, #0x1 *)
  0x912043e0;       (* 0x270c: add x0, sp, #0x810 *)
  0x912183e1;       (* 0x2710: add x1, sp, #0x860 *)
  0x9122c3e4;       (* 0x2714: add x4, sp, #0x8b0 *)
  0x97fff64a;       (* 0x2718: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x9122c3e9;       (* 0x271c: add x9, sp, #0x8b0 *)
  0xad400520;       (* 0x2720: ldp q0, q1, [x9] *)
  0xad410d22;       (* 0x2724: ldp q2, q3, [x9, #32] *)
  0x3dc01124;       (* 0x2728: ldr q4, [x9, #64] *)
  0x911c83e9;       (* 0x272c: add x9, sp, #0x720 *)
  0xad404d32;       (* 0x2730: ldp q18, q19, [x9] *)
  0xad415534;       (* 0x2734: ldp q20, q21, [x9, #32] *)
  0x3dc01128;       (* 0x2738: ldr q8, [x9, #64] *)
  0x6ef28400;       (* 0x273c: sub v0.2d, v0.2d, v18.2d *)
  0x6ef38421;       (* 0x2740: sub v1.2d, v1.2d, v19.2d *)
  0x6ef48442;       (* 0x2744: sub v2.2d, v2.2d, v20.2d *)
  0x6ef58463;       (* 0x2748: sub v3.2d, v3.2d, v21.2d *)
  0x6ee88484;       (* 0x274c: sub v4.2d, v4.2d, v8.2d *)
  0x911b43e0;       (* 0x2750: add x0, sp, #0x6d0 *)
  0x9122c3e1;       (* 0x2754: add x1, sp, #0x8b0 *)
  0x912403e4;       (* 0x2758: add x4, sp, #0x900 *)
  0x97fff639;       (* 0x275c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x6f00e400;       (* 0x2760: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x2764: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x2768: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x276c: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2770: movi v4.2d, #0x0 *)
  0x912403e1;       (* 0x2774: add x1, sp, #0x900 *)
  0x912543e4;       (* 0x2778: add x4, sp, #0x950 *)
  0x97fff7c1;       (* 0x277c: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x912543e9;       (* 0x2780: add x9, sp, #0x950 *)
  0xad401925;       (* 0x2784: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x2788: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x278c: ldr q17, [x9, #64] *)
  0x4f4154a0;       (* 0x2790: shl v0.2d, v5.2d, #1 *)
  0x4ee58400;       (* 0x2794: add v0.2d, v0.2d, v5.2d *)
  0x6ee0b800;       (* 0x2798: neg v0.2d, v0.2d *)
  0x4f4154c1;       (* 0x279c: shl v1.2d, v6.2d, #1 *)
  0x4ee68421;       (* 0x27a0: add v1.2d, v1.2d, v6.2d *)
  0x6ee0b821;       (* 0x27a4: neg v1.2d, v1.2d *)
  0x4f4154e2;       (* 0x27a8: shl v2.2d, v7.2d, #1 *)
  0x4ee78442;       (* 0x27ac: add v2.2d, v2.2d, v7.2d *)
  0x6ee0b842;       (* 0x27b0: neg v2.2d, v2.2d *)
  0x4f415603;       (* 0x27b4: shl v3.2d, v16.2d, #1 *)
  0x4ef08463;       (* 0x27b8: add v3.2d, v3.2d, v16.2d *)
  0x6ee0b863;       (* 0x27bc: neg v3.2d, v3.2d *)
  0x4f415624;       (* 0x27c0: shl v4.2d, v17.2d, #1 *)
  0x4ef18484;       (* 0x27c4: add v4.2d, v4.2d, v17.2d *)
  0x6ee0b884;       (* 0x27c8: neg v4.2d, v4.2d *)
  0x911b43fb;       (* 0x27cc: add x27, sp, #0x6d0 *)
  0xea1f03ff;       (* 0x27d0: tst xzr, xzr *)
  0x9122c3e1;       (* 0x27d4: add x1, sp, #0x8b0 *)
  0x912683e4;       (* 0x27d8: add x4, sp, #0x9a0 *)
  0x97fff7a9;       (* 0x27dc: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0xf10007ff;       (* 0x27e0: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x27e4: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x27e8: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x27ec: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x27f0: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x27f4: movi v4.2d, #0x0 *)
  0x911dc3e0;       (* 0x27f8: add x0, sp, #0x770 *)
  0x911f03e1;       (* 0x27fc: add x1, sp, #0x7c0 *)
  0x9127c3e4;       (* 0x2800: add x4, sp, #0x9f0 *)
  0x97fff60f;       (* 0x2804: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x912403e0;       (* 0x2808: add x0, sp, #0x900 *)
  0x912683e1;       (* 0x280c: add x1, sp, #0x9a0 *)
  0x911f03e4;       (* 0x2810: add x4, sp, #0x7c0 *)
  0x97fff60b;       (* 0x2814: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x9127c3fb;       (* 0x2818: add x27, sp, #0x9f0 *)
  0xea1f03ff;       (* 0x281c: tst xzr, xzr *)
  0x911f03e0;       (* 0x2820: add x0, sp, #0x7c0 *)
  0x911f03e1;       (* 0x2824: add x1, sp, #0x7c0 *)
  0x911c83e4;       (* 0x2828: add x4, sp, #0x720 *)
  0x97fff605;       (* 0x282c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xf10007ff;       (* 0x2830: cmp sp, #0x1 *)
  0x913a83e0;       (* 0x2834: add x0, sp, #0xea0 *)
  0x911f03e1;       (* 0x2838: add x1, sp, #0x7c0 *)
  0x912903e4;       (* 0x283c: add x4, sp, #0xa40 *)
  0x97fff600;       (* 0x2840: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x913943e0;       (* 0x2844: add x0, sp, #0xe50 *)
  0x912903e1;       (* 0x2848: add x1, sp, #0xa40 *)
  0x912a43e4;       (* 0x284c: add x4, sp, #0xa90 *)
  0x97fff5fc;       (* 0x2850: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x911b43e9;       (* 0x2854: add x9, sp, #0x6d0 *)
  0xad401925;       (* 0x2858: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x285c: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x2860: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x2864: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x2868: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x286c: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x2870: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x2874: neg v4.2d, v17.2d *)
  0x910cc3fb;       (* 0x2878: add x27, sp, #0x330 *)
  0xea1f03ff;       (* 0x287c: tst xzr, xzr *)
  0x912a43e0;       (* 0x2880: add x0, sp, #0xa90 *)
  0x912903e1;       (* 0x2884: add x1, sp, #0xa40 *)
  0x912b83e4;       (* 0x2888: add x4, sp, #0xae0 *)
  0x97fff5ed;       (* 0x288c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xf10007ff;       (* 0x2890: cmp sp, #0x1 *)
  0x911dc3e9;       (* 0x2894: add x9, sp, #0x770 *)
  0xad401925;       (* 0x2898: ldp q5, q6, [x9] *)
  0xad414127;       (* 0x289c: ldp q7, q16, [x9, #32] *)
  0x3dc01131;       (* 0x28a0: ldr q17, [x9, #64] *)
  0x6ee0b8a0;       (* 0x28a4: neg v0.2d, v5.2d *)
  0x6ee0b8c1;       (* 0x28a8: neg v1.2d, v6.2d *)
  0x6ee0b8e2;       (* 0x28ac: neg v2.2d, v7.2d *)
  0x6ee0ba03;       (* 0x28b0: neg v3.2d, v16.2d *)
  0x6ee0ba24;       (* 0x28b4: neg v4.2d, v17.2d *)
  0x912cc3e1;       (* 0x28b8: add x1, sp, #0xb30 *)
  0x912e03e4;       (* 0x28bc: add x4, sp, #0xb80 *)
  0x97fff770;       (* 0x28c0: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x6f00e400;       (* 0x28c4: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x28c8: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x28cc: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x28d0: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x28d4: movi v4.2d, #0x0 *)
  0x912e03e1;       (* 0x28d8: add x1, sp, #0xb80 *)
  0x912f43e4;       (* 0x28dc: add x4, sp, #0xbd0 *)
  0x97fff768;       (* 0x28e0: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x912b83e0;       (* 0x28e4: add x0, sp, #0xae0 *)
  0x912f43e1;       (* 0x28e8: add x1, sp, #0xbd0 *)
  0x913083e4;       (* 0x28ec: add x4, sp, #0xc20 *)
  0x97fff5d4;       (* 0x28f0: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x911b43e0;       (* 0x28f4: add x0, sp, #0x6d0 *)
  0x912f43e1;       (* 0x28f8: add x1, sp, #0xbd0 *)
  0x9131c3e4;       (* 0x28fc: add x4, sp, #0xc70 *)
  0x97fff5d0;       (* 0x2900: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x9131c3e0;       (* 0x2904: add x0, sp, #0xc70 *)
  0x911dc3e1;       (* 0x2908: add x1, sp, #0x770 *)
  0x913303e4;       (* 0x290c: add x4, sp, #0xcc0 *)
  0x97fff5cc;       (* 0x2910: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x97fff91b;       (* 0x2914: bl d80 <Lp521_jscalarmul_alt_kp_linA> *)
  0x913583e0;       (* 0x2918: add x0, sp, #0xd60 *)
  0x912e03e1;       (* 0x291c: add x1, sp, #0xb80 *)
  0x913443e4;       (* 0x2920: add x4, sp, #0xd10 *)
  0x97fff5c7;       (* 0x2924: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x913443e9;       (* 0x2928: add x9, sp, #0xd10 *)
  0xad400520;       (* 0x292c: ldp q0, q1, [x9] *)
  0xad410d22;       (* 0x2930: ldp q2, q3, [x9, #32] *)
  0x3dc01124;       (* 0x2934: ldr q4, [x9, #64] *)
  0x910cc3fb;       (* 0x2938: add x27, sp, #0x330 *)
  0xea1f03ff;       (* 0x293c: tst xzr, xzr *)
  0x913583e0;       (* 0x2940: add x0, sp, #0xd60 *)
  0x913803e1;       (* 0x2944: add x1, sp, #0xe00 *)
  0x911c83e4;       (* 0x2948: add x4, sp, #0x720 *)
  0x97fff5bd;       (* 0x294c: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0xf10007ff;       (* 0x2950: cmp sp, #0x1 *)
  0x97fff9bb;       (* 0x2954: bl 1040 <Lp521_jscalarmul_alt_kp_linB> *)
  0x6f00e400;       (* 0x2958: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x295c: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x2960: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x2964: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x2968: movi v4.2d, #0x0 *)
  0x911f03e0;       (* 0x296c: add x0, sp, #0x7c0 *)
  0x912cc3e1;       (* 0x2970: add x1, sp, #0xb30 *)
  0x911c83e4;       (* 0x2974: add x4, sp, #0x720 *)
  0x97fff5b2;       (* 0x2978: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x911dc3e1;       (* 0x297c: add x1, sp, #0x770 *)
  0x911f03e4;       (* 0x2980: add x4, sp, #0x7c0 *)
  0x97fff73f;       (* 0x2984: bl 680 <Lp521_jscalarmul_alt_kp_leaf_ss> *)
  0x910b43ea;       (* 0x2988: add x10, sp, #0x2d0 *)
  0xf940114b;       (* 0x298c: ldr x11, [x10, #32] *)
  0xf100056b;       (* 0x2990: subs x11, x11, #0x1 *)
  0xf900114b;       (* 0x2994: str x11, [x10, #32] *)
  0x54ffdf41;       (* 0x2998: b.ne 2580 <Lp521_jscalarmul_alt_kp_win> // b.any *)
  0xf10007ff;       (* 0x299c: cmp sp, #0x1 *)
  0x6f00e400;       (* 0x29a0: movi v0.2d, #0x0 *)
  0x6f00e401;       (* 0x29a4: movi v1.2d, #0x0 *)
  0x6f00e402;       (* 0x29a8: movi v2.2d, #0x0 *)
  0x6f00e403;       (* 0x29ac: movi v3.2d, #0x0 *)
  0x6f00e404;       (* 0x29b0: movi v4.2d, #0x0 *)
  0x911b43e0;       (* 0x29b4: add x0, sp, #0x6d0 *)
  0x914007e1;       (* 0x29b8: add x1, sp, #0x1, lsl #12 *)
  0x911b0021;       (* 0x29bc: add x1, x1, #0x6c0 *)
  0x910e03e4;       (* 0x29c0: add x4, sp, #0x380 *)
  0x97fff59f;       (* 0x29c4: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x911dc3e0;       (* 0x29c8: add x0, sp, #0x770 *)
  0x914007e1;       (* 0x29cc: add x1, sp, #0x1, lsl #12 *)
  0x911ec021;       (* 0x29d0: add x1, x1, #0x7b0 *)
  0x914007e4;       (* 0x29d4: add x4, sp, #0x1, lsl #12 *)
  0x91214084;       (* 0x29d8: add x4, x4, #0x850 *)
  0x97fff599;       (* 0x29dc: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x911f03e0;       (* 0x29e0: add x0, sp, #0x7c0 *)
  0x914007e1;       (* 0x29e4: add x1, sp, #0x1, lsl #12 *)
  0x9119c021;       (* 0x29e8: add x1, x1, #0x670 *)
  0x914007e4;       (* 0x29ec: add x4, sp, #0x1, lsl #12 *)
  0x91228084;       (* 0x29f0: add x4, x4, #0x8a0 *)
  0x97fff593;       (* 0x29f4: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x910e03e0;       (* 0x29f8: add x0, sp, #0x380 *)
  0x910e03e1;       (* 0x29fc: add x1, sp, #0x380 *)
  0x914007e4;       (* 0x2a00: add x4, sp, #0x1, lsl #12 *)
  0x9123c084;       (* 0x2a04: add x4, x4, #0x8f0 *)
  0x97fff58e;       (* 0x2a08: bl 40 <Lp521_jscalarmul_alt_kp_leaf_rr> *)
  0x910b43ea;       (* 0x2a0c: add x10, sp, #0x2d0 *)
  0xf9400153;       (* 0x2a10: ldr x19, [x10] *)
  0xf9401555;       (* 0x2a14: ldr x21, [x10, #40] *)
  0x914007f4;       (* 0x2a18: add x20, sp, #0x1, lsl #12 *)
  0x91214294;       (* 0x2a1c: add x20, x20, #0x850 *)
  0xa9400e82;       (* 0x2a20: ldp x2, x3, [x20] *)
  0xa9411684;       (* 0x2a24: ldp x4, x5, [x20, #16] *)
  0xa9421e86;       (* 0x2a28: ldp x6, x7, [x20, #32] *)
  0xa9432688;       (* 0x2a2c: ldp x8, x9, [x20, #48] *)
  0xf940228a;       (* 0x2a30: ldr x10, [x20, #64] *)
  0xd343fc4b;       (* 0x2a34: lsr x11, x2, #3 *)
  0xd34f38cc;       (* 0x2a38: lsl x12, x6, #49 *)
  0xd34ffccd;       (* 0x2a3c: lsr x13, x6, #15 *)
  0xd35b694e;       (* 0x2a40: lsl x14, x10, #37 *)
  0xd35bfd4f;       (* 0x2a44: lsr x15, x10, #27 *)
  0xd36798b0;       (* 0x2a48: lsl x16, x5, #25 *)
  0xd367fcb1;       (* 0x2a4c: lsr x17, x5, #39 *)
  0xd373c921;       (* 0x2a50: lsl x1, x9, #13 *)
  0xd373fd20;       (* 0x2a54: lsr x0, x9, #51 *)
  0xab04dd6b;       (* 0x2a58: adds x11, x11, x4, lsl #55 *)
  0xd349fc96;       (* 0x2a5c: lsr x22, x4, #9 *)
  0xba16018c;       (* 0x2a60: adcs x12, x12, x22 *)
  0xd3555116;       (* 0x2a64: lsl x22, x8, #43 *)
  0xba1601ad;       (* 0x2a68: adcs x13, x13, x22 *)
  0xd355fd16;       (* 0x2a6c: lsr x22, x8, #21 *)
  0xba1601ce;       (* 0x2a70: adcs x14, x14, x22 *)
  0xd3618076;       (* 0x2a74: lsl x22, x3, #31 *)
  0xba1601ef;       (* 0x2a78: adcs x15, x15, x22 *)
  0xd361fc76;       (* 0x2a7c: lsr x22, x3, #33 *)
  0xba160210;       (* 0x2a80: adcs x16, x16, x22 *)
  0xd36db0f6;       (* 0x2a84: lsl x22, x7, #19 *)
  0xba160231;       (* 0x2a88: adcs x17, x17, x22 *)
  0xd36dfcf6;       (* 0x2a8c: lsr x22, x7, #45 *)
  0xba160021;       (* 0x2a90: adcs x1, x1, x22 *)
  0x9a1f0000;       (* 0x2a94: adc x0, x0, xzr *)
  0xd349fc02;       (* 0x2a98: lsr x2, x0, #9 *)
  0xb277d800;       (* 0x2a9c: orr x0, x0, #0xfffffffffffffe00 *)
  0xeb1f03ff;       (* 0x2aa0: cmp xzr, xzr *)
  0xba02016b;       (* 0x2aa4: adcs x11, x11, x2 *)
  0xba1f018c;       (* 0x2aa8: adcs x12, x12, xzr *)
  0xba1f01ad;       (* 0x2aac: adcs x13, x13, xzr *)
  0xba1f01ce;       (* 0x2ab0: adcs x14, x14, xzr *)
  0xba1f01ef;       (* 0x2ab4: adcs x15, x15, xzr *)
  0xba1f0210;       (* 0x2ab8: adcs x16, x16, xzr *)
  0xba1f0231;       (* 0x2abc: adcs x17, x17, xzr *)
  0xba1f0021;       (* 0x2ac0: adcs x1, x1, xzr *)
  0xba1f0000;       (* 0x2ac4: adcs x0, x0, xzr *)
  0xfa1f016b;       (* 0x2ac8: sbcs x11, x11, xzr *)
  0xfa1f018c;       (* 0x2acc: sbcs x12, x12, xzr *)
  0xfa1f01ad;       (* 0x2ad0: sbcs x13, x13, xzr *)
  0xfa1f01ce;       (* 0x2ad4: sbcs x14, x14, xzr *)
  0xfa1f01ef;       (* 0x2ad8: sbcs x15, x15, xzr *)
  0xfa1f0210;       (* 0x2adc: sbcs x16, x16, xzr *)
  0xfa1f0231;       (* 0x2ae0: sbcs x17, x17, xzr *)
  0xfa1f0021;       (* 0x2ae4: sbcs x1, x1, xzr *)
  0xda1f0000;       (* 0x2ae8: sbc x0, x0, xzr *)
  0x92402000;       (* 0x2aec: and x0, x0, #0x1ff *)
  0xa900326b;       (* 0x2af0: stp x11, x12, [x19] *)
  0xa9013a6d;       (* 0x2af4: stp x13, x14, [x19, #16] *)
  0xa902426f;       (* 0x2af8: stp x15, x16, [x19, #32] *)
  0xa9030671;       (* 0x2afc: stp x17, x1, [x19, #48] *)
  0xf9002260;       (* 0x2b00: str x0, [x19, #64] *)
  0x91014294;       (* 0x2b04: add x20, x20, #0x50 *)
  0x91012273;       (* 0x2b08: add x19, x19, #0x48 *)
  0xa9400e82;       (* 0x2b0c: ldp x2, x3, [x20] *)
  0xa9411684;       (* 0x2b10: ldp x4, x5, [x20, #16] *)
  0xa9421e86;       (* 0x2b14: ldp x6, x7, [x20, #32] *)
  0xa9432688;       (* 0x2b18: ldp x8, x9, [x20, #48] *)
  0xf940228a;       (* 0x2b1c: ldr x10, [x20, #64] *)
  0xd343fc4b;       (* 0x2b20: lsr x11, x2, #3 *)
  0xd34f38cc;       (* 0x2b24: lsl x12, x6, #49 *)
  0xd34ffccd;       (* 0x2b28: lsr x13, x6, #15 *)
  0xd35b694e;       (* 0x2b2c: lsl x14, x10, #37 *)
  0xd35bfd4f;       (* 0x2b30: lsr x15, x10, #27 *)
  0xd36798b0;       (* 0x2b34: lsl x16, x5, #25 *)
  0xd367fcb1;       (* 0x2b38: lsr x17, x5, #39 *)
  0xd373c921;       (* 0x2b3c: lsl x1, x9, #13 *)
  0xd373fd20;       (* 0x2b40: lsr x0, x9, #51 *)
  0xab04dd6b;       (* 0x2b44: adds x11, x11, x4, lsl #55 *)
  0xd349fc96;       (* 0x2b48: lsr x22, x4, #9 *)
  0xba16018c;       (* 0x2b4c: adcs x12, x12, x22 *)
  0xd3555116;       (* 0x2b50: lsl x22, x8, #43 *)
  0xba1601ad;       (* 0x2b54: adcs x13, x13, x22 *)
  0xd355fd16;       (* 0x2b58: lsr x22, x8, #21 *)
  0xba1601ce;       (* 0x2b5c: adcs x14, x14, x22 *)
  0xd3618076;       (* 0x2b60: lsl x22, x3, #31 *)
  0xba1601ef;       (* 0x2b64: adcs x15, x15, x22 *)
  0xd361fc76;       (* 0x2b68: lsr x22, x3, #33 *)
  0xba160210;       (* 0x2b6c: adcs x16, x16, x22 *)
  0xd36db0f6;       (* 0x2b70: lsl x22, x7, #19 *)
  0xba160231;       (* 0x2b74: adcs x17, x17, x22 *)
  0xd36dfcf6;       (* 0x2b78: lsr x22, x7, #45 *)
  0xba160021;       (* 0x2b7c: adcs x1, x1, x22 *)
  0x9a1f0000;       (* 0x2b80: adc x0, x0, xzr *)
  0xd349fc02;       (* 0x2b84: lsr x2, x0, #9 *)
  0xb277d800;       (* 0x2b88: orr x0, x0, #0xfffffffffffffe00 *)
  0xeb1f03ff;       (* 0x2b8c: cmp xzr, xzr *)
  0xba02016b;       (* 0x2b90: adcs x11, x11, x2 *)
  0xba1f018c;       (* 0x2b94: adcs x12, x12, xzr *)
  0xba1f01ad;       (* 0x2b98: adcs x13, x13, xzr *)
  0xba1f01ce;       (* 0x2b9c: adcs x14, x14, xzr *)
  0xba1f01ef;       (* 0x2ba0: adcs x15, x15, xzr *)
  0xba1f0210;       (* 0x2ba4: adcs x16, x16, xzr *)
  0xba1f0231;       (* 0x2ba8: adcs x17, x17, xzr *)
  0xba1f0021;       (* 0x2bac: adcs x1, x1, xzr *)
  0xba1f0000;       (* 0x2bb0: adcs x0, x0, xzr *)
  0xfa1f016b;       (* 0x2bb4: sbcs x11, x11, xzr *)
  0xfa1f018c;       (* 0x2bb8: sbcs x12, x12, xzr *)
  0xfa1f01ad;       (* 0x2bbc: sbcs x13, x13, xzr *)
  0xfa1f01ce;       (* 0x2bc0: sbcs x14, x14, xzr *)
  0xfa1f01ef;       (* 0x2bc4: sbcs x15, x15, xzr *)
  0xfa1f0210;       (* 0x2bc8: sbcs x16, x16, xzr *)
  0xfa1f0231;       (* 0x2bcc: sbcs x17, x17, xzr *)
  0xfa1f0021;       (* 0x2bd0: sbcs x1, x1, xzr *)
  0xda1f0000;       (* 0x2bd4: sbc x0, x0, xzr *)
  0x92402000;       (* 0x2bd8: and x0, x0, #0x1ff *)
  0xaa0c0162;       (* 0x2bdc: orr x2, x11, x12 *)
  0xaa0e01a3;       (* 0x2be0: orr x3, x13, x14 *)
  0xaa1001e4;       (* 0x2be4: orr x4, x15, x16 *)
  0xaa010225;       (* 0x2be8: orr x5, x17, x1 *)
  0xaa030042;       (* 0x2bec: orr x2, x2, x3 *)
  0xaa050084;       (* 0x2bf0: orr x4, x4, x5 *)
  0xaa000042;       (* 0x2bf4: orr x2, x2, x0 *)
  0xaa040042;       (* 0x2bf8: orr x2, x2, x4 *)
  0xeb1f005f;       (* 0x2bfc: cmp x2, xzr *)
  0xda9f03e2;       (* 0x2c00: csetm x2, ne // ne = any *)
  0x8a150042;       (* 0x2c04: and x2, x2, x21 *)
  0x92402043;       (* 0x2c08: and x3, x2, #0x1ff *)
  0xca02016b;       (* 0x2c0c: eor x11, x11, x2 *)
  0xca02018c;       (* 0x2c10: eor x12, x12, x2 *)
  0xca0201ad;       (* 0x2c14: eor x13, x13, x2 *)
  0xca0201ce;       (* 0x2c18: eor x14, x14, x2 *)
  0xca0201ef;       (* 0x2c1c: eor x15, x15, x2 *)
  0xca020210;       (* 0x2c20: eor x16, x16, x2 *)
  0xca020231;       (* 0x2c24: eor x17, x17, x2 *)
  0xca020021;       (* 0x2c28: eor x1, x1, x2 *)
  0xca030000;       (* 0x2c2c: eor x0, x0, x3 *)
  0xa900326b;       (* 0x2c30: stp x11, x12, [x19] *)
  0xa9013a6d;       (* 0x2c34: stp x13, x14, [x19, #16] *)
  0xa902426f;       (* 0x2c38: stp x15, x16, [x19, #32] *)
  0xa9030671;       (* 0x2c3c: stp x17, x1, [x19, #48] *)
  0xf9002260;       (* 0x2c40: str x0, [x19, #64] *)
  0x91014294;       (* 0x2c44: add x20, x20, #0x50 *)
  0x91012273;       (* 0x2c48: add x19, x19, #0x48 *)
  0xa9400e82;       (* 0x2c4c: ldp x2, x3, [x20] *)
  0xa9411684;       (* 0x2c50: ldp x4, x5, [x20, #16] *)
  0xa9421e86;       (* 0x2c54: ldp x6, x7, [x20, #32] *)
  0xa9432688;       (* 0x2c58: ldp x8, x9, [x20, #48] *)
  0xf940228a;       (* 0x2c5c: ldr x10, [x20, #64] *)
  0xd343fc4b;       (* 0x2c60: lsr x11, x2, #3 *)
  0xd34f38cc;       (* 0x2c64: lsl x12, x6, #49 *)
  0xd34ffccd;       (* 0x2c68: lsr x13, x6, #15 *)
  0xd35b694e;       (* 0x2c6c: lsl x14, x10, #37 *)
  0xd35bfd4f;       (* 0x2c70: lsr x15, x10, #27 *)
  0xd36798b0;       (* 0x2c74: lsl x16, x5, #25 *)
  0xd367fcb1;       (* 0x2c78: lsr x17, x5, #39 *)
  0xd373c921;       (* 0x2c7c: lsl x1, x9, #13 *)
  0xd373fd20;       (* 0x2c80: lsr x0, x9, #51 *)
  0xab04dd6b;       (* 0x2c84: adds x11, x11, x4, lsl #55 *)
  0xd349fc96;       (* 0x2c88: lsr x22, x4, #9 *)
  0xba16018c;       (* 0x2c8c: adcs x12, x12, x22 *)
  0xd3555116;       (* 0x2c90: lsl x22, x8, #43 *)
  0xba1601ad;       (* 0x2c94: adcs x13, x13, x22 *)
  0xd355fd16;       (* 0x2c98: lsr x22, x8, #21 *)
  0xba1601ce;       (* 0x2c9c: adcs x14, x14, x22 *)
  0xd3618076;       (* 0x2ca0: lsl x22, x3, #31 *)
  0xba1601ef;       (* 0x2ca4: adcs x15, x15, x22 *)
  0xd361fc76;       (* 0x2ca8: lsr x22, x3, #33 *)
  0xba160210;       (* 0x2cac: adcs x16, x16, x22 *)
  0xd36db0f6;       (* 0x2cb0: lsl x22, x7, #19 *)
  0xba160231;       (* 0x2cb4: adcs x17, x17, x22 *)
  0xd36dfcf6;       (* 0x2cb8: lsr x22, x7, #45 *)
  0xba160021;       (* 0x2cbc: adcs x1, x1, x22 *)
  0x9a1f0000;       (* 0x2cc0: adc x0, x0, xzr *)
  0xd349fc02;       (* 0x2cc4: lsr x2, x0, #9 *)
  0xb277d800;       (* 0x2cc8: orr x0, x0, #0xfffffffffffffe00 *)
  0xeb1f03ff;       (* 0x2ccc: cmp xzr, xzr *)
  0xba02016b;       (* 0x2cd0: adcs x11, x11, x2 *)
  0xba1f018c;       (* 0x2cd4: adcs x12, x12, xzr *)
  0xba1f01ad;       (* 0x2cd8: adcs x13, x13, xzr *)
  0xba1f01ce;       (* 0x2cdc: adcs x14, x14, xzr *)
  0xba1f01ef;       (* 0x2ce0: adcs x15, x15, xzr *)
  0xba1f0210;       (* 0x2ce4: adcs x16, x16, xzr *)
  0xba1f0231;       (* 0x2ce8: adcs x17, x17, xzr *)
  0xba1f0021;       (* 0x2cec: adcs x1, x1, xzr *)
  0xba1f0000;       (* 0x2cf0: adcs x0, x0, xzr *)
  0xfa1f016b;       (* 0x2cf4: sbcs x11, x11, xzr *)
  0xfa1f018c;       (* 0x2cf8: sbcs x12, x12, xzr *)
  0xfa1f01ad;       (* 0x2cfc: sbcs x13, x13, xzr *)
  0xfa1f01ce;       (* 0x2d00: sbcs x14, x14, xzr *)
  0xfa1f01ef;       (* 0x2d04: sbcs x15, x15, xzr *)
  0xfa1f0210;       (* 0x2d08: sbcs x16, x16, xzr *)
  0xfa1f0231;       (* 0x2d0c: sbcs x17, x17, xzr *)
  0xfa1f0021;       (* 0x2d10: sbcs x1, x1, xzr *)
  0xda1f0000;       (* 0x2d14: sbc x0, x0, xzr *)
  0x92402000;       (* 0x2d18: and x0, x0, #0x1ff *)
  0xa900326b;       (* 0x2d1c: stp x11, x12, [x19] *)
  0xa9013a6d;       (* 0x2d20: stp x13, x14, [x19, #16] *)
  0xa902426f;       (* 0x2d24: stp x15, x16, [x19, #32] *)
  0xa9030671;       (* 0x2d28: stp x17, x1, [x19, #48] *)
  0xf9002260;       (* 0x2d2c: str x0, [x19, #64] *)
  0x910003bf;       (* 0x2d30: mov sp, x29 *)
  0x6d493fee;       (* 0x2d34: ldp d14, d15, [sp, #144] *)
  0x6d4837ec;       (* 0x2d38: ldp d12, d13, [sp, #128] *)
  0x6d472fea;       (* 0x2d3c: ldp d10, d11, [sp, #112] *)
  0x6d4627e8;       (* 0x2d40: ldp d8, d9, [sp, #96] *)
  0xa9457bfd;       (* 0x2d44: ldp x29, x30, [sp, #80] *)
  0xa94473fb;       (* 0x2d48: ldp x27, x28, [sp, #64] *)
  0xa9436bf9;       (* 0x2d4c: ldp x25, x26, [sp, #48] *)
  0xa94263f7;       (* 0x2d50: ldp x23, x24, [sp, #32] *)
  0xa9415bf5;       (* 0x2d54: ldp x21, x22, [sp, #16] *)
  0xa8ca53f3;       (* 0x2d58: ldp x19, x20, [sp], #160 *)
  0xd65f03c0;       (* 0x2d5c: ret *)
];;

let P521_JSCALARMUL_ALT_EXEC = ARM_MK_EXEC_RULE p521_jscalarmul_alt_mc;;

(* ========================================================================= *)
(* The R-form vectors and the extra terms of the leaf calls.                 *)
(* ========================================================================= *)

(* The five 128-bit vectors of an R-form in memory. *)

let KPM_RFORM_BYTES128 = prove
 (`!p a s. read (memory :> bytes(p,80)) s = a
           ==> read (memory :> bytes128 p) s =
               word_join (word(bigdigit a 1):int64) (word(bigdigit a 0):int64) /\
               read (memory :> bytes128 (word_add p (word 16))) s =
               word_join (word(bigdigit a 3):int64) (word(bigdigit a 2):int64) /\
               read (memory :> bytes128 (word_add p (word 32))) s =
               word_join (word(bigdigit a 5):int64) (word(bigdigit a 4):int64) /\
               read (memory :> bytes128 (word_add p (word 48))) s =
               word_join (word(bigdigit a 7):int64) (word(bigdigit a 6):int64) /\
               read (memory :> bytes128 (word_add p (word 64))) s =
               word_join (word(bigdigit a 9):int64) (word(bigdigit a 8):int64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_VAL; WORD_ADD_0] THEN REPEAT CONJ_TAC THEN
  CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 1)) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lanes: the signed value (div 8) of a lane combination of limb words.      *)
(* ------------------------------------------------------------------------- *)

let KPM_SHL1_IWORD = prove
 (`!a. word_shl (iword a:int64) 1 = iword(&2 * a)`,
  GEN_TAC THEN REWRITE_TAC[INT_ARITH `&2 * a:int = a + a`; IWORD_INT_ADD] THEN
  CONV_TAC WORD_BLAST);;

let KPM_IVAL_IWORD64 = prove
 (`!t. --(&2 pow 63) <= t /\ t < &2 pow 63 ==> ival(iword t:int64) = t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let KPM_LANE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[WORD_IWORD; KPM_SHL1_IWORD; GSYM IWORD_INT_NEG;
              GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD;
                              GSYM INT_OF_NUM_POW]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  W(fun (asl,w) ->
     let ivt = lhand(lhand w) in
     let t = rand(rand ivt) in
     SUBGOAL_THEN (mk_eq(ivt,t)) SUBST1_TAC THENL
      [MATCH_MP_TAC KPM_IVAL_IWORD64 THEN ASM_INT_ARITH_TAC; ALL_TAC]) THEN
  W(fun (asl,w) ->
     let t = lhand(lhand w) and e = rhs w in
     SUBGOAL_THEN (mk_eq(t,mk_binop `( * ):int->int->int` `&8:int` e))
      SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN INT_ARITH_TAC;;

let KPM_LANE_ID = prove
 (`!x xd. x = 8 * xd /\ xd < 2 EXP 58 + 128
          ==> ival(word x:int64) div &8 = &xd`,
  KPM_LANE_TAC);;

let KPM_LANE_NEG = prove
 (`!x xd. x = 8 * xd /\ xd < 2 EXP 58 + 128
          ==> ival(word_neg(word x):int64) div &8 = -- &xd`,
  KPM_LANE_TAC);;

let KPM_LANE_NEG2 = prove
 (`!x xd. x = 8 * xd /\ xd < 2 EXP 58 + 128
          ==> ival(word_neg(word_shl (word x) 1):int64) div &8 = -- &2 * &xd`,
  KPM_LANE_TAC);;

let KPM_LANE_NEG3 = prove
 (`!x xd. x = 8 * xd /\ xd < 2 EXP 58 + 128
          ==> ival(word_neg(word_add (word_shl (word x) 1) (word x)):int64) div &8 =
              -- &3 * &xd`,
  KPM_LANE_TAC);;

let KPM_LANE_SUB = prove
 (`!x xd y yd. x = 8 * xd /\ xd < 2 EXP 58 + 128 /\
               y = 8 * yd /\ yd < 2 EXP 58 + 128
               ==> ival(word_sub (word x) (word y):int64) div &8 = &xd - &yd`,
  KPM_LANE_TAC);;

let KPM_LANE_NEGSUB = prove
 (`!x xd y yd. x = 8 * xd /\ xd < 2 EXP 58 + 128 /\
               y = 8 * yd /\ yd < 2 EXP 58 + 128
               ==> ival(word_sub (word_neg(word x)) (word y):int64) div &8 =
                   -- &xd - &yd`,
  KPM_LANE_TAC);;

(* The same with the quotient as x DIV 8 (for conditional rewriting). *)

let KPM_LANE_DIV_RULE th =
  let th1 = SPEC_ALL th in
  let [c1;c2] = conjuncts(lhand(concl th1)) in
  let x = lhs c1 and xd = rand(rhs c1) in
  let xdv = mk_comb(mk_comb(`(DIV)`,x),`8`) in
  let th2 = INST [xdv,xd] th1 in
  let [d1;d2] = conjuncts(lhand(concl th2)) in
  let mk v = UNDISCH(SPEC v (ARITH_RULE `!x. x MOD 8 = 0 ==> x = 8 * (x DIV 8)`)) in
  GEN_ALL(DISCH_ALL(MP th2 (CONJ (mk x) (ASSUME d2))));;

let KPM_LANE2_DIV_RULE th =
  let th1 = SPEC_ALL th in
  let [c1;c2;c3;c4] = conjuncts(lhand(concl th1)) in
  let x = lhs c1 and xd = rand(rhs c1) and y = lhs c3 and yd = rand(rhs c3) in
  let xdv = mk_comb(mk_comb(`(DIV)`,x),`8`) and ydv = mk_comb(mk_comb(`(DIV)`,y),`8`) in
  let th2 = INST [xdv,xd; ydv,yd] th1 in
  let [d1;d2;d3;d4] = conjuncts(lhand(concl th2)) in
  let mk v = UNDISCH(SPEC v (ARITH_RULE `!x. x MOD 8 = 0 ==> x = 8 * (x DIV 8)`)) in
  GEN_ALL(DISCH_ALL(MP th2 (end_itlist CONJ [mk x; ASSUME d2; mk y; ASSUME d4])));;

let KPM_LANE_ID' = KPM_LANE_DIV_RULE KPM_LANE_ID;;
let KPM_LANE_NEG' = KPM_LANE_DIV_RULE KPM_LANE_NEG;;
let KPM_LANE_NEG2' = KPM_LANE_DIV_RULE KPM_LANE_NEG2;;
let KPM_LANE_NEG3' = KPM_LANE_DIV_RULE KPM_LANE_NEG3;;
let KPM_LANE_SUB' = KPM_LANE2_DIV_RULE KPM_LANE_SUB;;
let KPM_LANE_NEGSUB' = KPM_LANE2_DIV_RULE KPM_LANE_NEGSUB;;

let KPM_SUBWORD_JOIN = WORD_BLAST
 `word_subword (word_join (h:int64) (l:int64):int128) (0,64):int64 = l /\
  word_subword (word_join (h:int64) (l:int64):int128) (64,64):int64 = h`;;

(* Carried R-forms: the nine limb words (own copies of the kp leaf       *)
(* lemmas).                                                              *)

let KPM_FORALL_1_7 = prove
 (`!P. (!k. 1 <= k /\ k <= 7 ==> P k) <=> (!k. k < 8 ==> 1 <= k ==> P k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_IMP] THEN EQ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let KPM_CARRIED_EXPAND = prove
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
  REWRITE_TAC[KPM_FORALL_1_7] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CONJ_ACI]);;

let KPM_VAL_EXPAND = prove
 (`!m. p521_hyb_val m =
       bigdigit m 0 DIV 8 + 2 EXP 58 * bigdigit m 2 DIV 8 +
       2 EXP 116 * bigdigit m 4 DIV 8 + 2 EXP 174 * bigdigit m 6 DIV 8 +
       2 EXP 232 * bigdigit m 8 DIV 8 + 2 EXP 290 * bigdigit m 1 DIV 8 +
       2 EXP 348 * bigdigit m 3 DIV 8 + 2 EXP 406 * bigdigit m 5 DIV 8 +
       2 EXP 464 * bigdigit m 7 DIV 8`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_val; p521_hyb_limb; p521_hyb_rword] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The extra-term lemmas: for each lane pattern, p521_kp_extra_ok of the     *)
(* five vectors and the value of p521_kp_extra as an integer combination.   *)
(* ------------------------------------------------------------------------- *)

let KPM_WEAKEN_BOUNDS_TAC =
  let r1 = ARITH_RULE `x < 2 EXP 58 + 64 ==> x < 2 EXP 58 + 128`
  and r2 = ARITH_RULE `x < 2 EXP 57 + 64 ==> x < 2 EXP 58 + 128` in
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_binary "<" c && (rand c = `2 EXP 58 + 64` || rand c = `2 EXP 57 + 64`)
    then MP_TAC th else failwith "")) THEN
  REPEAT(DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    ASSUME_TAC(try MATCH_MP r1 th with Failure _ -> MATCH_MP r2 th)));;

let KPM_EXTRA_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[KPM_CARRIED_EXPAND] THEN STRIP_TAC THEN
  KPM_WEAKEN_BOUNDS_TAC THEN
  REWRITE_TAC[p521_kp_extra_ok; p521_kp_extra; p521_kp_xl] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[KPM_SUBWORD_JOIN] THEN
  ASM_SIMP_TAC[KPM_LANE_ID'; KPM_LANE_NEG'; KPM_LANE_NEG2'; KPM_LANE_NEG3';
               KPM_LANE_SUB'; KPM_LANE_NEGSUB'] THEN
  REWRITE_TAC[KPM_VAL_EXPAND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD;
                              GSYM INT_OF_NUM_POW]) THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV INT_POW_CONV)) THEN
  ASM_INT_ARITH_TAC;;

let kpm_extra_stmt nargs lane rhs =
  let vec j = "(word_join (" ^ lane (2*j+1) ^ ") (" ^ lane (2*j) ^ "):int128)" in
  let es = String.concat " " (map vec (0--4)) in
  let vs, hyps =
    if nargs = 1 then "a", "p521_hyb_carried a"
    else "a b", "p521_hyb_carried a /\\ p521_hyb_carried b" in
  parse_term
   ("!" ^ vs ^ ". " ^ hyps ^ " ==> p521_kp_extra_ok " ^ es ^ " /\\ p521_kp_extra " ^
    es ^ " = " ^ rhs);;

let kpm_wd x k = "word(bigdigit " ^ x ^ " " ^ string_of_int k ^ "):int64";;

let KPM_EXTRA_ID = prove
 (kpm_extra_stmt 1 (fun k -> kpm_wd "a" k) "&(p521_hyb_val a)",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_NEG = prove
 (kpm_extra_stmt 1 (fun k -> "word_neg(" ^ kpm_wd "a" k ^ ")")
   "-- &(p521_hyb_val a)",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_NEG2 = prove
 (kpm_extra_stmt 1 (fun k -> "word_neg(word_shl (" ^ kpm_wd "a" k ^ ") 1)")
   "-- (&2 * &(p521_hyb_val a))",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_NEG3 = prove
 (kpm_extra_stmt 1
   (fun k -> "word_neg(word_add (word_shl (" ^ kpm_wd "a" k ^ ") 1) (" ^ kpm_wd "a" k ^ "))")
   "-- (&3 * &(p521_hyb_val a))",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_SUB = prove
 (kpm_extra_stmt 2 (fun k -> "word_sub (" ^ kpm_wd "a" k ^ ") (" ^ kpm_wd "b" k ^ ")")
   "&(p521_hyb_val a) - &(p521_hyb_val b)",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_NEGSUB = prove
 (kpm_extra_stmt 2
   (fun k -> "word_sub (word_neg(" ^ kpm_wd "a" k ^ ")) (" ^ kpm_wd "b" k ^ ")")
   "-- &(p521_hyb_val a) - &(p521_hyb_val b)",
  KPM_EXTRA_TAC);;

let KPM_EXTRA_ZERO = prove
 (`p521_kp_extra_ok (word 0) (word 0) (word 0) (word 0) (word 0) /\
   p521_kp_extra (word 0) (word 0) (word 0) (word 0) (word 0) = &0`,
  REWRITE_TAC[p521_kp_extra_ok; p521_kp_extra; p521_kp_xl] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The R-form 0 (the all-zero bytes, e.g. sp + 816). *)

let KPM_CARRIED_0 = prove
 (`p521_hyb_carried 0`,
  REWRITE_TAC[KPM_CARRIED_EXPAND; BIGDIGIT_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let KPM_VAL_0 = prove
 (`p521_hyb_val 0 = 0`,
  REWRITE_TAC[KPM_VAL_EXPAND; BIGDIGIT_0] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* Tactics for the main body of p521_jscalarmul_alt. A segment of            *)
(* straight-line code with local calls is proved by running an action list   *)
(* through KPM_ACTS_TAC.                                                     *)
(* ========================================================================= *)

let kpm_sp = `sp:int64`;;

let kpm_spoff k =
  if k = 0 then kpm_sp else
  mk_comb(mk_comb(`word_add:int64->int64->int64`, kpm_sp),
          mk_comb(`word:num->int64`, mk_small_numeral k));;

(* The sp offset of a normalized address term (sp or word_add sp (word k)). *)

let kpm_dest_spoff tm =
  if tm = kpm_sp then 0 else
  match tm with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when b = kpm_sp ->
      dest_small_numeral k
  | _ -> failwith "kpm_dest_spoff";;

(* ------------------------------------------------------------------------- *)
(* Finding facts in the assumptions.                                         *)
(* ------------------------------------------------------------------------- *)

let kpm_is_read_comp comp tm =
  match tm with
    Comb(Comb(Const("read",_),c),_) -> c = comp
  | _ -> false;;

(* The value of `read REG s = v` for the (unique live) state. *)

let kpm_reg_value (asl:(string*thm) list) reg =
  let th = find (fun th -> let c = concl th in
                   is_eq c && kpm_is_read_comp reg (lhs c)) (map snd asl) in
  rhs(concl th);;

let kpm_bytes_comp =
  let tmpl = `memory :> bytes(p:int64,n:num)` in
  fun p n -> vsubst [p,`p:int64`; mk_small_numeral n,`n:num`] tmpl;;

let kpm_mem_value (asl:(string*thm) list) p n =
  let comp = kpm_bytes_comp p n in
  rhs(concl(find (fun th -> let c = concl th in
                   is_eq c && kpm_is_read_comp comp (lhs c)) (map snd asl)));;

(* ------------------------------------------------------------------------- *)
(* The five 128-bit facts of an 80-byte R-form (before ldp q / ldr q).       *)
(* ------------------------------------------------------------------------- *)

let KPM_DROP128_TAC =
  DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes128 a) s = x`];;

let KPM_RFORM_TAC (ptm:term) : tactic = fun (asl,w) ->
  let ptm' = try rhs(concl(NORMALIZE_RELATIVE_ADDRESS_CONV ptm))
             with Failure _ -> ptm in
  let comp = kpm_bytes_comp ptm' 80 in
  let th = find (fun th -> let c = concl th in
                  is_eq c && kpm_is_read_comp comp (lhs c)) (map snd asl) in
  let th' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
              (MATCH_MP KPM_RFORM_BYTES128 th) in
  STRIP_ASSUME_TAC th' (asl,w);;

let KPM_RFORM_AT_TAC k = KPM_DROP128_TAC THEN KPM_RFORM_TAC (kpm_spoff k);;

(* ------------------------------------------------------------------------- *)
(* Tidying after steps: lanes of vector results, and ZF after cmp sp, #1.   *)
(* ------------------------------------------------------------------------- *)

let KPM_SP_NE1 = prove
 (`!sp:int64. aligned 2048 sp
     ==> ~(word_sub sp (word 1) = word 0) /\ ~(val(word_sub sp (word 1)) = 0) /\
         ~(sp = word 1) /\ ~(val sp = 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(sp:int64) = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `aligned 2048 (sp:int64)` THEN
    ASM_REWRITE_TAC[aligned] THEN
    CONV_TAC(DEPTH_CONV(DIVIDES_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sp:int64 = word 1)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_1]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let KPM_TIDY_TAC : tactic = fun (asl,w) ->
  let simp_q th =
    let c = concl th in
    is_eq c &&
    (match lhs c with
       Comb(Comb(Const("read",_),Const(q,_)),_) ->
         String.length q >= 2 && String.sub q 0 1 = "Q"
     | _ -> false) &&
    can (find_term (fun t -> match t with
                       Comb(Comb(Const("word_subword",_),Comb(Comb(Const("word_join",_),_),_)),_) -> true
                     | _ -> false)) (rhs c) in
  let alth = try Some(MATCH_MP KPM_SP_NE1
                   (find (fun th -> concl th = `aligned 2048 (sp:int64)`) (map snd asl)))
             with Failure _ -> None in
  let zf_tac =
    match alth with
      None -> ALL_TAC
    | Some th -> RULE_ASSUM_TAC(fun t ->
        let c = concl t in
        if (is_eq c && kpm_is_read_comp `ZF` (lhs c)) ||
           (is_neg c && kpm_is_read_comp `ZF` (rand c)) ||
           kpm_is_read_comp `ZF` c
        then REWRITE_RULE[th] t else t) in
  (RULE_ASSUM_TAC(fun th -> if simp_q th then REWRITE_RULE[KPM_SUBWORD_JOIN] th else th) THEN
   zf_tac) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The extra term of a leaf call: find the pattern of Q0..Q4 and add the     *)
(* facts p521_kp_extra_ok E0..E4 /\ p521_kp_extra E0..E4 = RHS.              *)
(* ------------------------------------------------------------------------- *)

let kpm_extra_lemmas =
  [KPM_EXTRA_ID; KPM_EXTRA_NEG; KPM_EXTRA_NEG2; KPM_EXTRA_NEG3;
   KPM_EXTRA_SUB; KPM_EXTRA_NEGSUB];;

let KPM_EXTRA_PREP_TAC : tactic = fun (asl,w) ->
  let qs = map (fun i -> kpm_reg_value asl (mk_const("Q" ^ string_of_int i,[])))
               (0--4) in
  if forall (fun q -> q = `word 0:int128`) qs then
    ASSUME_TAC KPM_EXTRA_ZERO (asl,w) else
  let try_lemma th =
    let th1 = SPEC_ALL th in
    let pats = snd(strip_comb(lhand(rand(rand(concl th1))))) in
    let i = term_match [] (list_mk_comb(`p521_kp_extra:int128->int128->int128->int128->int128->int`, pats))
                          (list_mk_comb(`p521_kp_extra:int128->int128->int128->int128->int128->int`, qs)) in
    INSTANTIATE i th1 in
  let th = tryfind try_lemma kpm_extra_lemmas in
  let hyps = conjuncts(lhand(concl th)) in
  let hths = map (fun h -> find (fun t -> concl t = h) (map snd asl)) hyps in
  ASSUME_TAC (MP th (end_itlist CONJ hths)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Local calls.                                                              *)
(* ------------------------------------------------------------------------- *)

let kpm_read_tm reg = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`, reg),
                              `s:armstate`);;

let kpm_mem_tm =
  let tmpl = `read (memory :> bytes(p:int64,n:num)) (s:armstate)` in
  fun p n -> vsubst [p,`p:int64`; mk_small_numeral n,`n:num`] tmpl;;

let kpm_spread k =
  mk_comb(mk_comb(`word_add:int64->int64->int64`, kpm_read_tm `SP`),
          mk_comb(`word:num->int64`, mk_small_numeral k));;

(* The rooms of the next leaf call from X2 = rn + 368. *)

let kpm_rooms asl =
  let k = kpm_dest_spoff (kpm_reg_value asl `X2`) - 368 in
  if k = 0 then kpm_sp, kpm_spoff 1024
  else if k = 1024 then kpm_spoff 1024, kpm_sp
  else failwith "kpm_rooms";;

let kpm_room_args asl ro =
  let r = kpm_mem_value asl ro 720 in
  match snd(strip_comb r) with
    [c;d] -> c, d
  | _ -> failwith "kpm_room_args";;

(* The instantiation of a callee's quantified variables from the state. *)

let kpm_ilist kind offset asl subth =
  let vs = fst(strip_forall(concl subth)) in
  let rn, ro = try kpm_rooms asl with Failure _ -> kpm_sp, kpm_sp in
  let cd = lazy (kpm_room_args asl ro) in
  let tabv = lazy (kpm_mem_value asl (kpm_spoff 6720) 10240) in
  let pcoff = mk_comb(mk_comb(`(+):num->num->num`, `pc:num`), mk_small_numeral offset) in
  let x0 = kpm_read_tm `X0` and x1 = kpm_read_tm `X1` and x3 = kpm_read_tm `X3`
  and x4 = kpm_read_tm `X4` and x5 = kpm_read_tm `X5` and x27 = kpm_read_tm `X27` in
  let leafmap v = match v with
      "pa" -> x0 | "pb" -> x1 | "pz" -> x4 | "pg" | "pt" -> x27
    | "rn" -> rn | "ro" -> ro
    | "a" -> kpm_mem_tm x0 80 | "b" -> kpm_mem_tm x1 80
    | "c" -> fst(Lazy.force cd) | "d" -> snd(Lazy.force cd)
    | "g" -> kpm_mem_tm x27 80
    | "v" -> kpm_mem_tm (kpm_spread 2384) 80
    | "stackpointer" -> kpm_read_tm `SP`
    | _ -> failwith ("kpm_ilist: " ^ v) in
  let regq v = if String.length v = 2 && v.[0] = 'e' then
                 Some(mk_comb(mk_comb(`read:(armstate,int128)component->armstate->int128`,
                       mk_const("Q" ^ String.sub v 1 1,[])), `s:armstate`))
               else None in
  let linmap v = match kind, v with
      _, "pc" -> pcoff | _, "returnaddress" -> kpm_read_tm `X30`
    | _, "stackpointer" -> kpm_read_tm `SP`
    | ("vsub"|"vadd"|"uv0"|"v24"), "pa" -> x0
    | ("vsub"|"vadd"|"uv0"), "pb" -> x1
    | ("vsub"|"vadd"|"v24"), "pz" -> x4
    | ("uv0"|"luv"), "pu" -> x4
    | ("uv0"|"luv"), "pv" -> x5
    | ("vsub"|"vadd"|"uv0"|"v24"), "a" -> kpm_mem_tm x0 80
    | ("vsub"|"vadd"|"uv0"), "b" -> kpm_mem_tm x1 80
    | "luv", "pd" -> x0 | "luv", "pn" -> x1 | "luv", "pl" -> x3
    | "luv", "d" -> kpm_mem_tm x0 80 | "luv", "n" -> kpm_mem_tm x1 80
    | "luv", "l" -> kpm_mem_tm x3 80
    | "lA", "a" -> kpm_mem_tm (kpm_spread 3104) 80
    | "lA", "b" -> kpm_mem_tm (kpm_spread 3184) 80
    | "lA", "c" -> kpm_mem_tm (kpm_spread 3264) 80
    | "lA", "e" -> kpm_mem_tm (kpm_spread 2944) 80
    | "lB", "x" -> kpm_mem_tm (kpm_spread 3424) 80
    | "lB", "y" -> kpm_mem_tm (kpm_spread 1904) 80
    | "lB", "w" -> kpm_mem_tm (kpm_spread 2944) 80
    | "lk", "ptab" -> kpm_read_tm `X9`
    | "lk", "ix" -> kpm_read_tm `X12`
    | "lk", "ng" -> kpm_read_tm `X13`
    | "lk", "pz" -> kpm_read_tm `X14`
    | "lk", "tabx" -> mk_comb(mk_const("kpm_tabx",[]), Lazy.force tabv)
    | "lk", "tabn" -> mk_comb(mk_const("kpm_tabn",[]), Lazy.force tabv)
    | _ -> failwith ("kpm_ilist: " ^ kind ^ " " ^ v) in
  let leaf = mem kind ["rr";"rrt";"rrj";"ss";"sst";"ssj"] in
  map (fun v -> let n = fst(dest_var v) in
         match regq n with
           Some t when leaf -> t
         | _ -> if n = "pc" then pcoff
                else if n = "returnaddress" then kpm_read_tm `X30`
                else if leaf then leafmap n else linmap n) vs;;

let kpm_callee kind =
  match kind with
    "rr" -> 0x40, p521_hyb_kp_leaf_rr_mc, P521_HYB_KP_LEAF_RR_SUBR_CORRECT
  | "rrt" -> 0x40, p521_hyb_kp_leaf_rr_mc, P521_HYB_KP_LEAF_RR_TAIL_SUBR_CORRECT
  | "rrj" -> 0x40, p521_hyb_kp_leaf_rr_mc, P521_HYB_KP_LEAF_RR_JUNK_SUBR_CORRECT
  | "ss" -> 0x680, p521_hyb_kp_leaf_ss_mc, P521_HYB_KP_LEAF_SS_SUBR_CORRECT
  | "sst" -> 0x680, p521_hyb_kp_leaf_ss_mc, P521_HYB_KP_LEAF_SS_TAIL_SUBR_CORRECT
  | "ssj" -> 0x680, p521_hyb_kp_leaf_ss_mc, P521_HYB_KP_LEAF_SS_JUNK_SUBR_CORRECT
  | "luv" -> 0xc40, p521_hyb_kp_lin_uv_mc, P521_HYB_KP_LIN_UV_CORRECT
  | "lA" -> 0xd80, p521_hyb_kp_linA_mc, P521_HYB_KP_LINA_CORRECT
  | "lB" -> 0x1040, p521_hyb_kp_linB_mc, P521_HYB_KP_LINB_CORRECT
  | "vsub" -> 0x1200, p521_hyb_kp_vlin_sub_mc, P521_HYB_KP_VLIN_SUB_CORRECT
  | "vadd" -> 0x12c0, p521_hyb_kp_vlin_add_mc, P521_HYB_KP_VLIN_ADD_CORRECT
  | "uv0" -> 0x1380, p521_hyb_kp_vlin_uv0_mc, P521_HYB_KP_VLIN_UV0_CORRECT
  | "v24" -> 0x1540, p521_hyb_kp_vlin_24_mc, P521_HYB_KP_VLIN_24_CORRECT
  | "lk" -> 0x1680, p521_hyb_kp_lookup_mc, P521_HYB_KP_LOOKUP_CORRECT
  | _ -> failwith ("kpm_callee: " ^ kind);;

let KPM_CALL_TAC kind n : tactic = fun (asl,w) ->
  let offset, submc, subth = kpm_callee kind in
  let ilist = kpm_ilist kind offset asl subth in
  ARM_SUBROUTINE_SIM_TAC
    (p521_jscalarmul_alt_mc, P521_JSCALARMUL_ALT_EXEC, offset, submc, subth)
    ilist n (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Keeping the MAYCHANGE assumption small (as R58_COMPACT_MAYCHANGE_TAC).   *)
(* ------------------------------------------------------------------------- *)

let KPM_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let newg = mk_comb(mk_comb(rator(rator fr), s0), sn) in
  (SUBGOAL_THEN newg ASSUME_TAC THENL
    [MONOTONE_MAYCHANGE_TAC;
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl mth))]) gl;;

(* ------------------------------------------------------------------------- *)
(* Closing a segment post: witnesses for the existentials from the state     *)
(* facts (a conjunct read c s = y gives y := the current value of c), then   *)
(* the chain equation `f args = outs` by P521_KP_LET_MATCH f args facts.     *)
(* ------------------------------------------------------------------------- *)

let rec KPM_EXISTS_TAC : tactic = fun (asl,w) ->
  if not (is_exists w) then ALL_TAC (asl,w) else
  let v, bod = dest_exists w in
  let bvs, mat = strip_exists bod in
  let cs = conjuncts mat in
  let c = find (fun c -> is_eq c && rhs c = v &&
                         not (exists (fun b -> vfree_in b (lhs c)) bvs)) cs in
  let t =
    if is_comb(lhs c) && is_comb(rator(lhs c)) &&
       (match rator(rator(lhs c)) with Const("read",_) -> true | _ -> false)
    then rhs(concl(find (fun th -> let d = concl th in
                           is_eq d && lhs d = lhs c) (map snd asl)))
    else lhs c in
  (EXISTS_TAC t THEN KPM_EXISTS_TAC) (asl,w);;

let kpm_def_name d =
  fst(dest_const(fst(strip_comb(lhs(snd(strip_forall(concl d)))))));;

let KPM_CHAIN_TAC defs : tactic = fun (asl,w) ->
  let head c = try fst(dest_const(fst(strip_comb(lhs c)))) with Failure _ -> "" in
  let eqs = filter (fun c -> is_eq c &&
                      exists (fun d -> kpm_def_name d = head c) defs) (conjuncts w) in
  let facts = map snd asl in
  let ths = map (fun c ->
     let d = find (fun d -> kpm_def_name d = head c) defs in
     P521_KP_LET_MATCH d (p521_kp_flatten_vs(snd(strip_comb(lhs c)))) facts) eqs in
  REWRITE_TAC ths (asl,w);;

let KPM_POST_TAC defs =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_TAC defs THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Loop support.                                                             *)
(* ------------------------------------------------------------------------- *)

let KPM_WORD_SUB1 = prove
 (`!i. word_sub (word (i + 1)) (word 1):int64 = word i`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPM_WORD_EQ0_SMALL = prove
 (`!i. i < 2 EXP 64 ==> (word i:int64 = word 0 <=> i = 0) /\
                        (val(word i:int64) = 0 <=> i = 0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; MOD_LT; VAL_WORD_0]);;

(* Ghost variables for the six window slots X f N Z U V. *)

let kpm_slot_offs = [1744; 1824; 1904; 1984; 2064; 2144];;

let KPM_GHOST_SLOTS_TAC names =
  MAP_EVERY (fun (k,nm) ->
     GHOST_INTRO_TAC (mk_var(nm,`:num`))
       (mk_comb(`read:(armstate,num)component->armstate->num`,
                kpm_bytes_comp (kpm_spoff k) 80)))
   (zip kpm_slot_offs names);;

(* Use a segment theorem (instantiated, antecedent dischargeable by        *)
(* rewriting with the assumptions) as a big step to state `name`.          *)

let KPM_BIGSTEP_TAC th name : tactic =
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMUL_ALT_EXEC name;;

(* ------------------------------------------------------------------------- *)
(* kp_linA computes [1744] = a - b - 2c directly; the chains have Xs = E + W *)
(* with E = a - b - 3c ([3424]) and W = c: add the derived congruence.       *)
(* ------------------------------------------------------------------------- *)

let KPM_LINA_XS = prove
 (`!w u a b c n:int.
     (u == a - b - &3 * c) (mod n) /\ (w == a - b - &2 * c) (mod n)
     ==> (w == u + c) (mod n)`,
  INTEGER_TAC);;

let KPM_LINA_FIX_TAC : tactic = fun (asl,w) ->
  let cong th = try Some(p521_kp_dest_cong(concl th), th) with Failure _ -> None in
  let cs = mapfilter (fun (_,th) -> match cong th with Some x -> x | None -> failwith "")
                     asl in
  let pat3 = `a - b - &3 * c:int` in
  let try1 ((t1,e1),th1) =
    let i = term_match [] pat3 e1 in
    let e2 = instantiate i `a - b - &2 * c:int` in
    let (_,th2) = find (fun ((_,e),_) -> e = e2) cs in
    MATCH_MP KPM_LINA_XS (CONJ th1 th2) in
  let th = tryfind try1 cs in
  ASSUME_TAC th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The action interpreter.                                                   *)
(* ------------------------------------------------------------------------- *)

type kpm_act = Ks of int * int | Kr of int | Kx | Kc of string * int;;

let KPM_ACT_TAC act =
  match act with
    Ks(a,b) -> ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (a--b) THEN KPM_TIDY_TAC
  | Kr k -> KPM_RFORM_AT_TAC k
  | Kx -> KPM_DROP128_TAC THEN KPM_TIDY_TAC THEN KPM_EXTRA_PREP_TAC
  | Kc(kind,n) -> KPM_CALL_TAC kind n THEN KPM_COMPACT_MAYCHANGE_TAC THEN
                  (if kind = "lA" then KPM_LINA_FIX_TAC else ALL_TAC);;

let KPM_ACTS_TAC acts = MAP_EVERY KPM_ACT_TAC acts;;

(* ========================================================================= *)
(* The kp_dbl loop body (pc + 0x25b0 .. pc + 0x2700): 7 leaf calls and       *)
(* kp_lin_uv, one doubling p521_kp_dbl of the window state.                  *)
(* ========================================================================= *)

let kpm_dbl_acts = [Ks(1,9); Kx; Kc("rr",10); Ks(11,11); Kr 2224; Ks(12,15); Kr 1824; Ks(16,27); Kx; Kc("rr",28); Ks(29,36); Kx; Kc("ss",37); Ks(38,38); Kr 2384; Ks(39,61); Kx; Kc("sst",62); Ks(63,72); Kx; Kc("rr",73); Ks(74,79); Kx; Kc("rrt",80); Ks(81,84); Kx; Kc("ss",85); Ks(86,91); Kc("luv",92)];;

let KPM_DBL_BODY = prove
 (`!pc sp rn ro x n z u v f.
    aligned 2048 sp /\
    (rn = sp /\ ro = word_add sp (word 1024) \/
     rn = word_add sp (word 1024) /\ ro = sp) /\
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x25b0) /\
          read SP s = sp /\ read ZF s = F /\
          read X2 s = word_add rn (word 368) /\
          read (memory :> bytes(ro,720)) s = p521_kp_room n n /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
          read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
          p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
          p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2700) /\
          read X2 s = word_add ro (word 368) /\
          read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
          read Q3 s = word 0 /\ read Q4 s = word 0 /\
          ?x' n' z' u' v' f'.
            read (memory :> bytes(rn,720)) s = p521_kp_room n' n' /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x' /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f' /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n' /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z' /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u' /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v' /\
            p521_hyb_carried x' /\ p521_hyb_carried n' /\ p521_hyb_carried z' /\
            p521_hyb_carried u' /\ p521_hyb_carried v' /\ p521_hyb_carried f' /\
            p521_kp_dbl (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
                         &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
                         &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521) =
            (&(p521_hyb_val x') rem &p_521,&(p521_hyb_val n') rem &p_521,
             &(p521_hyb_val z') rem &p_521,&(p521_hyb_val u') rem &p_521,
             &(p521_hyb_val v') rem &p_521,&(p521_hyb_val f') rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),2640)])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  KPM_ACTS_TAC kpm_dbl_acts THEN
  ENSURES_FINAL_STATE_TAC THEN KPM_POST_TAC [p521_kp_dbl]);;

(* ------------------------------------------------------------------------- *)
(* The kp_dbl loop (pc + 0x25b0 .. pc + 0x2708): five doublings.             *)
(* ------------------------------------------------------------------------- *)

let KPM_DBL_LOOP = prove
 (`!pc sp x n z u v f.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x25b0) /\
          read SP s = sp /\ read ZF s = F /\ read X28 s = word 5 /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes(sp,720)) s = p521_kp_room n n /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
          read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
          p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
          p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2708) /\
          read X2 s = word_add sp (word 368) /\
          read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
          read Q3 s = word 0 /\ read Q4 s = word 0 /\
          ?x' n' z' u' v' f'.
            read (memory :> bytes(word_add sp (word 1024),720)) s =
              p521_kp_room n' n' /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x' /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f' /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n' /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z' /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u' /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v' /\
            p521_hyb_carried x' /\ p521_hyb_carried n' /\ p521_hyb_carried z' /\
            p521_hyb_carried u' /\ p521_hyb_carried v' /\ p521_hyb_carried f' /\
            ITER 5 p521_kp_dbl
             (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
              &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
              &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521) =
            (&(p521_hyb_val x') rem &p_521,&(p521_hyb_val n') rem &p_521,
             &(p521_hyb_val z') rem &p_521,&(p521_hyb_val u') rem &p_521,
             &(p521_hyb_val v') rem &p_521,&(p521_hyb_val f') rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),2640)])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PDOWN_TAC `5` `pc + 0x25b0` `pc + 0x2704`
   `\i s. (read SP s = sp /\ read X28 s = word i /\ (read ZF s <=> i = 0) /\
           read X2 s = (if EVEN i then word_add sp (word 368)
                        else word_add sp (word 1392)) /\
           read (memory :> bytes((if EVEN i then word_add sp (word 1024) else sp),720)) s =
             p521_kp_room (read (memory :> bytes(word_add sp (word 1904),80)) s)
                          (read (memory :> bytes(word_add sp (word 1904),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 1744),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 1824),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 1904),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 1984),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 2064),80)) s) /\
           p521_hyb_carried (read (memory :> bytes(word_add sp (word 2144),80)) s) /\
           (&(p521_hyb_val (read (memory :> bytes(word_add sp (word 1744),80)) s)) rem &p_521,
            &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1904),80)) s)) rem &p_521,
            &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1984),80)) s)) rem &p_521,
            &(p521_hyb_val (read (memory :> bytes(word_add sp (word 2064),80)) s)) rem &p_521,
            &(p521_hyb_val (read (memory :> bytes(word_add sp (word 2144),80)) s)) rem &p_521,
            &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1824),80)) s)) rem &p_521) =
           ITER (5 - i) p521_kp_dbl
             (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
              &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
              &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521) /\
           read Q23 s = word 18446744073709551610 /\
           read Q24 s = word 1 /\
           read Q25 s = word 0 /\
           read Q26 s = word 287113247089541828547222325020554428416 /\
           read Q27 s = word 106338239662793269469134290871270768620 /\
           read Q28 s = word 340282366920938462430356939304033320902 /\
           read Q29 s = word 288230376151711743 /\
           read Q30 s = word 2658455991569831727649100423002849279 /\
           read Q31 s = word 5316911983139663473456714543563538431) /\
          (read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
           read Q3 s = word 0 /\ read Q4 s = word 0)` THEN
  REPEAT CONJ_TAC THENL
   [(* 5 <> 0 *)
    ARITH_TAC;

    (* Entry: no steps. *)
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[ITER];

    (* One doubling: the body theorem, then subs x28. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    KPM_GHOST_SLOTS_TAC ["x0";"f0";"n0";"z0";"u0";"v0"] THEN
    REWRITE_TAC[EVEN_ADD; ARITH_EVEN] THEN
    ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
    W(fun (asl,w) ->
       let rn, ro = kpm_rooms asl in
       KPM_BIGSTEP_TAC
        (SPECL [`pc:num`; `sp:int64`; rn; ro; `x0:num`; `n0:num`;
                `z0:num`; `u0:num`; `v0:num`; `f0:num`] KPM_DBL_BODY) "s1") THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [2] THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[KPM_WORD_SUB1]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[KPM_WORD_EQ0_SMALL; ARITH_RULE `i < 5 ==> i < 2 EXP 64`] THEN
    (SUBGOAL_THEN `5 - i = SUC(5 - (i + 1))` SUBST1_TAC THENL
      [ASM_ARITH_TAC; REWRITE_TAC[ITER]]) THEN
    ASM_REWRITE_TAC[];

    (* Back edge: b.ne taken. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (* Exit: b.ne not taken. *)
    KPM_GHOST_SLOTS_TAC ["x0";"f0";"n0";"z0";"u0";"v0"] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The last doubling of a window and the mixed addition of the looked-up     *)
(* entry (pc + 0x2708 .. pc + 0x2988): 19 leaf calls, kp_linA and kp_linB,   *)
(* one step p521_kp_dbladd of the window state.                              *)
(* ========================================================================= *)

let kpm_dbladd_acts = [Ks(1,5); Kx; Kc("rr",6); Ks(7,7); Kr 2224; Ks(8,11); Kr 1824; Ks(12,23); Kx; Kc("rr",24); Ks(25,32); Kx; Kc("ss",33); Ks(34,34); Kr 2384; Ks(35,57); Kx; Kc("sst",58); Ks(59,68); Kx; Kc("rr",69); Ks(70,73); Kx; Kc("rr",74); Ks(75,80); Kx; Kc("rrt",81); Ks(82,86); Kx; Kc("rr",87); Ks(88,91); Kx; Kc("rr",92); Ks(93,93); Kr 1744; Ks(94,107); Kx; Kc("rrt",108); Ks(109,110); Kr 1904; Ks(111,121); Kx; Kc("ss",122); Ks(123,130); Kx; Kc("ss",131); Ks(132,135); Kx; Kc("rr",136); Ks(137,140); Kx; Kc("rr",141); Ks(142,145); Kx; Kc("rr",146); Ks(147,147); Kc("lA",148); Ks(149,152); Kx; Kc("rr",153); Ks(154,154); Kr 3344; Ks(155,163); Kx; Kc("rrt",164); Ks(165,166); Kc("lB",167); Ks(168,176); Kx; Kc("rr",177); Ks(178,180); Kx; Kc("ss",181)];;

let KPM_DBLADD_BODY = prove
 (`!pc sp x n z u v f tx tn.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x2708) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
          read Q3 s = word 0 /\ read Q4 s = word 0 /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room n n /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
          read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
          read (memory :> bytes(word_add sp (word 3664),80)) s = tx /\
          read (memory :> bytes(word_add sp (word 3744),80)) s = tn /\
          p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
          p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
          p521_hyb_carried tx /\ p521_hyb_carried tn /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2988) /\
          read X2 s = word_add sp (word 1392) /\
          ?x' n' z' u' v' f'.
            read (memory :> bytes(sp,720)) s = p521_kp_room n' n' /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x' /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f' /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n' /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z' /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u' /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v' /\
            p521_hyb_carried x' /\ p521_hyb_carried n' /\ p521_hyb_carried z' /\
            p521_hyb_carried u' /\ p521_hyb_carried v' /\ p521_hyb_carried f' /\
            p521_kp_dbladd
             (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
              &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
              &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521)
             (&(p521_hyb_val tx) rem &p_521,&(p521_hyb_val tn) rem &p_521) =
            (&(p521_hyb_val x') rem &p_521,&(p521_hyb_val n') rem &p_521,
             &(p521_hyb_val z') rem &p_521,&(p521_hyb_val u') rem &p_521,
             &(p521_hyb_val v') rem &p_521,&(p521_hyb_val f') rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),2800)])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN
  KPM_ACTS_TAC kpm_dbladd_acts THEN
  ENSURES_FINAL_STATE_TAC THEN KPM_POST_TAC [p521_kp_dbladd]);;

(* ========================================================================= *)
(* The window loop (pc + 0x2580 .. pc + 0x299c). 86 windows, each the lookup *)
(* of the digit's table entry, five doublings (KPM_DBL_LOOP) and a doubling  *)
(* with the addition of the entry (KPM_DBLADD_BODY).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Slices of a memory region: the table entries and the digit bytes.        *)
(* ------------------------------------------------------------------------- *)

let KPM_BYTES_SLICE = prove
 (`!a k n m s.
     n + m <= k
     ==> read (memory :> bytes(word_add a (word n),m)) s =
         (read (memory :> bytes(a,k)) s DIV 2 EXP (8 * n)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let KPM_BYTES8_SLICE = prove
 (`!a k n s.
     n < k
     ==> read (memory :> bytes8 (word_add a (word n))) s =
         word((read (memory :> bytes(a,k)) s DIV 2 EXP (8 * n)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `k:num`; `n:num`; `1`; `s:armstate`]
         KPM_BYTES_SLICE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `n + 1 <= k <=> n < k`;
                  READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP (8 * 1) = 256`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[WORD_VAL]);;

(* The table (32 entries of 320 bytes, x at +0 and n at +80). *)

let kpm_tabx = new_definition
 `kpm_tabx tab j = (tab DIV 2 EXP (2560 * j)) MOD 2 EXP 640`;;

let kpm_tabn = new_definition
 `kpm_tabn tab j = (tab DIV 2 EXP (2560 * j + 640)) MOD 2 EXP 640`;;

let KPM_TABLE_SLICES = prove
 (`!a tab s.
     read (memory :> bytes(a,10240)) s = tab
     ==> !j. j < 32
             ==> read (memory :> bytes(word_add a (word(320 * j)),80)) s =
                 kpm_tabx tab j /\
                 read (memory :> bytes(word_add a (word(320 * j + 80)),80)) s =
                 kpm_tabn tab j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `10240`; `320 * j`; `80`; `s:armstate`]
           KPM_BYTES_SLICE);
    MP_TAC(SPECL [`a:int64`; `10240`; `320 * j + 80`; `80`; `s:armstate`]
           KPM_BYTES_SLICE)] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  ASM_REWRITE_TAC[kpm_tabx; kpm_tabn] THEN
  REWRITE_TAC[ARITH_RULE `8 * (320 * j) = 2560 * j`;
              ARITH_RULE `8 * (320 * j + 80) = 2560 * j + 640`;
              ARITH_RULE `8 * 80 = 640`]);;

(* The digits: 87 byte pairs (idx, neg flag) from sp + 6544. *)

let KPM_DIG_BYTES = prove
 (`!a dig s u.
     read (memory :> bytes(a,174)) s = dig /\ u < 87
     ==> read (memory :> bytes8 (word_add a (word(2 * u)))) s =
         word((dig DIV 2 EXP (16 * u)) MOD 256) /\
         read (memory :> bytes8 (word_add a (word(2 * u + 1)))) s =
         word((dig DIV 2 EXP (16 * u + 8)) MOD 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `174`; `2 * u`; `s:armstate`] KPM_BYTES8_SLICE);
    MP_TAC(SPECL [`a:int64`; `174`; `2 * u + 1`; `s:armstate`]
           KPM_BYTES8_SLICE)] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * (2 * u) = 16 * u`;
                  ARITH_RULE `8 * (2 * u + 1) = 16 * u + 8`]);;

let KPM_DIG_FACTS = prove
 (`!a dig s sc w.
     read (memory :> bytes(a,174)) s = dig /\
     (!w. w < 87
          ==> (dig DIV 2 EXP (16 * w)) MOD 256 = p521_kp_idx sc w /\
              (dig DIV 2 EXP (16 * w + 8)) MOD 256 =
              (if p521_kp_neg sc w then 1 else 0)) /\
     w < 87
     ==> read (memory :> bytes8 (word_add a (word(2 * w)))) s =
         word(p521_kp_idx sc w) /\
         read (memory :> bytes8 (word_add a (word(2 * w + 1)))) s =
         word(if p521_kp_neg sc w then 1 else 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC KPM_DIG_BYTES THEN ASM_REWRITE_TAC[]);;

(* The looked-up entry as the pair of values of the lookup's outputs. *)

let KPM_LK_EQ = prove
 (`!Xi Yi Zi sc w tab tn.
     (!j. j < 32
          ==> p521_hyb_carried (kpm_tabx tab j) /\
              p521_hyb_carried (kpm_tabn tab j) /\
              &(p521_hyb_val (kpm_tabx tab j)) rem &p_521 =
              FST(p521_kp_ent 31 Xi Yi Zi j) /\
              &(p521_hyb_val (kpm_tabn tab j)) rem &p_521 =
              SND(p521_kp_ent 31 Xi Yi Zi j)) /\
     (if (if p521_kp_neg sc w then 1 else 0) = 0
      then tn = kpm_tabn tab (p521_kp_idx sc w)
      else (&(p521_hyb_val tn):int ==
            -- &(p521_hyb_val (kpm_tabn tab (p521_kp_idx sc w)))) (mod &p_521))
     ==> p521_kp_lk Xi Yi Zi sc w =
         (&(p521_hyb_val (kpm_tabx tab (p521_kp_idx sc w))) rem &p_521,
          &(p521_hyb_val tn) rem &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_kp_lk; p521_kp_look] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p521_kp_idx sc w`) THEN
  REWRITE_TAC[P521_KP_IDX_RANGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN (SUBST1_TAC o SYM)))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  ASM_CASES_TAC `p521_kp_neg sc w` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THENL
   [REWRITE_TAC[INT_NEG_REM] THEN REWRITE_TAC[INT_REM_EQ] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* Small facts about the byte loads of the digit. *)

let KPM_DIGIT_VALS = prove
 (`!sc w. val(word_zx (word(p521_kp_idx sc w):byte):int64) = p521_kp_idx sc w /\
          p521_kp_idx sc w < 32 /\
          val(word_zx (word(if p521_kp_neg sc w then 1 else 0):byte):int64) =
          (if p521_kp_neg sc w then 1 else 0) /\
          (if p521_kp_neg sc w then 1 else 0) < 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sc:num`; `w:num`] P521_KP_IDX_RANGE) THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 32 ==> x < 256`;
               ARITH_RULE `x < 32 ==> x < 18446744073709551616`] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* The loop counter. *)

let KPM_WORD_SUB_86 = prove
 (`!i. i < 86 ==> word_sub (word (86 - i)) (word 1):int64 = word (86 - (i + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `86 - i = (86 - (i + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[KPM_WORD_SUB1]]);;

(* A segment theorem as a big step, its slot arguments from the state. *)

let KPM_SEG_BIGSTEP_TAC th name : tactic = fun (asl,w) ->
  let vs = fst(strip_forall(concl th)) in
  let offs = ["x",1744; "n",1904; "z",1984; "u",2064; "v",2144; "f",1824;
              "tx",3664; "tn",3744] in
  let inst v =
    let nm = fst(dest_var v) in
    if nm = "pc" then `pc:num` else if nm = "sp" then kpm_sp
    else kpm_mem_value asl (kpm_spoff (assoc nm offs)) 80 in
  KPM_BIGSTEP_TAC (SPECL (map inst vs) th) name (asl,w);;

(* ------------------------------------------------------------------------- *)
(* One window (pc + 0x2580 .. pc + 0x2988): the lookup of digit w, then     *)
(* ITER 5 p521_kp_dbl and p521_kp_dbladd with the looked-up entry.          *)
(* ------------------------------------------------------------------------- *)

let kpm_win_body_goal =
 `!pc sp Xi Yi Zi sc w dp tab x n z u v f.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    (!j. j < 32
         ==> p521_hyb_carried (kpm_tabx tab j) /\
             p521_hyb_carried (kpm_tabn tab j) /\
             &(p521_hyb_val (kpm_tabx tab j)) rem &p_521 =
             FST(p521_kp_ent 31 Xi Yi Zi j) /\
             &(p521_hyb_val (kpm_tabn tab j)) rem &p_521 =
             SND(p521_kp_ent 31 Xi Yi Zi j))
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x2580) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes64 (word_add sp (word 736))) s =
            word_add sp (word 6720) /\
          read (memory :> bytes64 (word_add sp (word 744))) s = dp /\
          read (memory :> bytes8 dp) s = word(p521_kp_idx sc w) /\
          read (memory :> bytes8 (word_add dp (word 1))) s =
            word(if p521_kp_neg sc w then 1 else 0) /\
          read (memory :> bytes(word_add sp (word 6720),10240)) s = tab /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(sp,720)) s = p521_kp_room n n /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
          read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
          p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
          p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2988) /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes64 (word_add sp (word 744))) s =
            word_add dp (word 2) /\
          ?x' n' z' u' v' f'.
            read (memory :> bytes(sp,720)) s = p521_kp_room n' n' /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x' /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f' /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n' /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z' /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u' /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v' /\
            p521_hyb_carried x' /\ p521_hyb_carried n' /\ p521_hyb_carried z' /\
            p521_hyb_carried u' /\ p521_hyb_carried v' /\ p521_hyb_carried f' /\
            p521_kp_dbladd
             (ITER 5 p521_kp_dbl
               (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
                &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
                &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521))
             (p521_kp_lk Xi Yi Zi sc w) =
            (&(p521_hyb_val x') rem &p_521,&(p521_hyb_val n') rem &p_521,
             &(p521_hyb_val z') rem &p_521,&(p521_hyb_val u') rem &p_521,
             &(p521_hyb_val v') rem &p_521,&(p521_hyb_val f') rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 744),8);
                 memory :> bytes(word_add sp (word 1024),2800)])`;;

(* ------------------------------------------------------------------------- *)
(* The window loop (pc + 0x2580 .. pc + 0x299c): 86 windows from the start  *)
(* state p521_kp_st ... 0 to p521_kp_st ... 86. The digits (87 byte pairs)   *)
(* and the table are read through one memory fact each, with their values  *)
(* as hypotheses.                                                            *)
(* ------------------------------------------------------------------------- *)

let kpm_win_loop_goal =
 `!pc sp Xi Yi Zi sc dig tab x n z u v f.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    (!j. j < 32
         ==> p521_hyb_carried (kpm_tabx tab j) /\
             p521_hyb_carried (kpm_tabn tab j) /\
             &(p521_hyb_val (kpm_tabx tab j)) rem &p_521 =
             FST(p521_kp_ent 31 Xi Yi Zi j) /\
             &(p521_hyb_val (kpm_tabn tab j)) rem &p_521 =
             SND(p521_kp_ent 31 Xi Yi Zi j)) /\
    (!w. w < 87
         ==> (dig DIV 2 EXP (16 * w)) MOD 256 = p521_kp_idx sc w /\
             (dig DIV 2 EXP (16 * w + 8)) MOD 256 =
             (if p521_kp_neg sc w then 1 else 0)) /\
    (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
     &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
     &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521) =
    p521_kp_st Xi Yi Zi sc 0
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x2580) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes64 (word_add sp (word 736))) s =
            word_add sp (word 6720) /\
          read (memory :> bytes64 (word_add sp (word 744))) s =
            word_add sp (word 6546) /\
          read (memory :> bytes64 (word_add sp (word 752))) s = word 86 /\
          read (memory :> bytes(word_add sp (word 6544),174)) s = dig /\
          read (memory :> bytes(word_add sp (word 6720),10240)) s = tab /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(sp,720)) s = p521_kp_room n n /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
          read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
          p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
          p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x299c) /\
          read X2 s = word_add sp (word 1392) /\
          ?x' n' z' u' v' f'.
            read (memory :> bytes(sp,720)) s = p521_kp_room n' n' /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x' /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f' /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n' /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z' /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u' /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v' /\
            p521_hyb_carried x' /\ p521_hyb_carried n' /\ p521_hyb_carried z' /\
            p521_hyb_carried u' /\ p521_hyb_carried v' /\ p521_hyb_carried f' /\
            (&(p521_hyb_val x') rem &p_521,&(p521_hyb_val n') rem &p_521,
             &(p521_hyb_val z') rem &p_521,&(p521_hyb_val u') rem &p_521,
             &(p521_hyb_val v') rem &p_521,&(p521_hyb_val f') rem &p_521) =
            p521_kp_st Xi Yi Zi sc 86)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 744),16);
                 memory :> bytes(word_add sp (word 1024),2800)])`;;

let kpm_win_inv =
 `\i s. (read SP s = sp /\
         read X2 s = word_add sp (word 1392) /\
         read (memory :> bytes64 (word_add sp (word 736))) s =
           word_add sp (word 6720) /\
         read (memory :> bytes64 (word_add sp (word 744))) s =
           word_add sp (word (6546 + 2 * i)) /\
         read (memory :> bytes64 (word_add sp (word 752))) s = word (86 - i) /\
         read (memory :> bytes(word_add sp (word 6544),174)) s = dig /\
         read (memory :> bytes(word_add sp (word 6720),10240)) s = tab /\
         read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
         read (memory :> bytes(sp,720)) s =
           p521_kp_room (read (memory :> bytes(word_add sp (word 1904),80)) s)
                        (read (memory :> bytes(word_add sp (word 1904),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 1744),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 1824),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 1904),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 1984),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 2064),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 2144),80)) s) /\
         (&(p521_hyb_val (read (memory :> bytes(word_add sp (word 1744),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1904),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1984),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 2064),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 2144),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 1824),80)) s)) rem &p_521) =
         p521_kp_st Xi Yi Zi sc i /\
         read Q23 s = word 18446744073709551610 /\
         read Q24 s = word 1 /\
         read Q25 s = word 0 /\
         read Q26 s = word 287113247089541828547222325020554428416 /\
         read Q27 s = word 106338239662793269469134290871270768620 /\
         read Q28 s = word 340282366920938462430356939304033320902 /\
         read Q29 s = word 288230376151711743 /\
         read Q30 s = word 2658455991569831727649100423002849279 /\
         read Q31 s = word 5316911983139663473456714543563538431) /\
        (read ZF s <=> i = 86)`;;

(* ------------------------------------------------------------------------- *)
(* Proofs.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The digit bytes as loaded by ldrb (byte -> 32 -> 64 bits). *)

let KPM_DIGIT_VALS2 = prove
 (`!sc w. val(word_zx (word_zx (word(p521_kp_idx sc w):byte):int32):int64) =
          p521_kp_idx sc w /\
          val(word_zx (word_zx (word(if p521_kp_neg sc w then 1 else 0):byte)
                        :int32):int64) =
          (if p521_kp_neg sc w then 1 else 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sc:num`; `w:num`] P521_KP_IDX_RANGE) THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 32 ==> x < 256`;
               ARITH_RULE `x < 32 ==> x < 4294967296`;
               ARITH_RULE `x < 32 ==> x < 18446744073709551616`] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let KPM_BIT_LT2 = prove
 (`!p. (if p then 1 else 0) < 2`, GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

(* From the table hypothesis (the one quantified fact without state reads): *)
(* the facts for entry p521_kp_idx sc w, then MESON.                         *)

let KPM_TABHYP_TAC : tactic =
  MP_TAC(SPECL [`sc:num`; `w:num`] P521_KP_IDX_RANGE) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                  can (find_term ((=) `kpm_tabn tab`)) (concl th) &&
                  not(can (find_term (fun t -> match t with
                        Comb(Comb(Const("read",_),_),Var(_,ty)) -> ty = `:armstate`
                      | _ -> false)) (concl th))
               then MP_TAC(SPEC `p521_kp_idx sc w` th) else NO_TAC) THEN
  MESON_TAC[];;

let KPM_WIN_BODY = prove
 (kpm_win_body_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KPM_TABLE_SLICES o
    check (fun th -> is_eq(concl th) &&
                     kpm_is_read_comp (kpm_bytes_comp (kpm_spoff 6720) 10240)
                                      (lhs(concl th)))) THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--9) THEN
  FIRST_ASSUM(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> t = `s9:armstate`)) (concl th))) THEN
  KPM_CALL_TAC "lk" 10 THENL
   [REWRITE_TAC[KPM_DIGIT_VALS2; P521_KP_IDX_RANGE; KPM_BIT_LT2] THEN
    KPM_TABHYP_TAC;
    ALL_TAC] THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (11--13) THEN KPM_TIDY_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[KPM_DIGIT_VALS2]) THEN
  SUBGOAL_THEN `p521_hyb_carried (kpm_tabx tab (p521_kp_idx sc w))`
  ASSUME_TAC THENL [KPM_TABHYP_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p521_kp_lk Xi Yi Zi sc w =
    (&(p521_hyb_val (kpm_tabx tab (p521_kp_idx sc w))) rem &p_521,
     &(p521_hyb_val n') rem &p_521)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KPM_LK_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  KPM_SEG_BIGSTEP_TAC KPM_DBL_LOOP "s14" THEN
  KPM_SEG_BIGSTEP_TAC KPM_DBLADD_BODY "s15" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[]);;

let KPM_WIN_LOOP = prove
 (kpm_win_loop_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `86` `pc + 0x2580` `pc + 0x2998` kpm_win_inv THEN
  REPEAT CONJ_TAC THENL
   [(* 86 <> 0 *)
    ARITH_TAC;

    (* Entry: no steps. *)
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];

    (* One window (digit i + 1), then the counter. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    KPM_GHOST_SLOTS_TAC ["x0";"f0";"n0";"z0";"u0";"v0"] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`word_add sp (word 6544):int64`; `dig:num`; `s0:armstate`;
                  `sc:num`; `i + 1`] KPM_DIG_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_RULE
      `word_add (word_add sp (word 6544)) (word (2 * (i + 1))):int64 =
       word_add sp (word (6546 + 2 * i))`;
                WORD_RULE
      `word_add (word_add sp (word 6544)) (word (2 * (i + 1) + 1)):int64 =
       word_add sp (word ((6546 + 2 * i) + 1))`] THEN
    STRIP_TAC THEN
    KPM_BIGSTEP_TAC
     (SPECL [`pc:num`; `sp:int64`; `Xi:int`; `Yi:int`; `Zi:int`; `sc:num`;
             `i + 1`; `word_add sp (word (6546 + 2 * i)):int64`; `tab:num`;
             `x0:num`; `n0:num`; `z0:num`; `u0:num`; `v0:num`; `f0:num`]
            KPM_WIN_BODY) "s1" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (2--5) THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPM_WORD_SUB_86 (ASSUME `i < 86`);
      ARITH_RULE `(6546 + 2 * i) + 2 = 6546 + 2 * (i + 1)`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[KPM_WORD_EQ0_SMALL; ARITH_RULE `86 - (i + 1) < 2 EXP 64`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM ADD1; p521_kp_st] THEN REWRITE_TAC[ADD1] THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `i < 86` THEN ARITH_TAC];

    (* Back edge: b.ne taken. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (* Exit: b.ne not taken. *)
    KPM_GHOST_SLOTS_TAC ["x0";"f0";"n0";"z0";"u0";"v0"] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The final part (pc + 0x299c .. pc + 0x2d30): the final products (chain    *)
(* p521_kp_final), the conversion of the three R-forms to 9-word normal form *)
(* mod p_521, the negation of y by the flip flag, the stores.                *)
(* ========================================================================= *)

(* The ten 64-bit words of an 80-byte R-form. *)

let KPM_RFORM_BYTES64 = prove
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

let KPM_SHIFT_PAIR = prove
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

let KPM_SHIFT_SUM = prove
 (`!x s. x MOD 8 = 0 /\ x < 2 EXP 64 /\ 1 <= s /\ s <= 60
         ==> &(val(word_shl (word x:int64) (61 - s))):real =
             &2 pow (64 - s) * &(x DIV 8) -
             &2 pow 64 * &(val(word_ushr (word x:int64) (s + 3)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `s:num`] KPM_SHIFT_PAIR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  MP_TAC(SPECL [`x DIV 8`; `2 EXP s`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP (64 - s) * 2 EXP s` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let kpm_shift_pairs = [2,6; 4,12; 6,18; 8,24; 1,30; 3,36; 5,42; 7,48];;

let KPM_SHIFTS_TAC (r:term) : tactic =
  MAP_EVERY (fun (k,s) ->
     MP_TAC(SPECL [mk_comb(mk_comb(`bigdigit`,r), mk_small_numeral k);
                   mk_small_numeral s] KPM_SHIFT_SUM) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[BIGDIGIT_BOUND] THEN CONV_TAC NUM_REDUCE_CONV;
       CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
       DISCH_THEN(fun th -> REWRITE_TAC[th])])
   kpm_shift_pairs;;

let KPM_USHR3 = prove
 (`!n i. val(word_ushr (word(bigdigit n i):int64) 3) = bigdigit n i DIV 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; BIGDIGIT_BOUND] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* One conversion block (57 steps): the R-form at X20 to its value mod      *)
(* p_521 as 9 words at X19. The blocks for x (pc + 0x2a20) and z            *)
(* (pc + 0x2c4c) are the same code; the y block (pc + 0x2b0c) has the same  *)
(* first 51 steps.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Steps 1--30: the packing into 9 words, = p521_hyb_val r exactly. *)

let KPM_PACK_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KPM_RFORM_BYTES64) THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC [15;17;19;21;23;25;27;29;30] (1--30) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s23; sum_s25;
                        sum_s27; sum_s29; sum_s30] = p521_hyb_val r`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [KPM_CARRIED_EXPAND] o
                check (fun th -> concl th = `p521_hyb_carried r`)) THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 9)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH; ARITH];
      REWRITE_TAC[KPM_VAL_EXPAND] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; KPM_VAL_EXPAND; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    KPM_SHIFTS_TAC `r:num` THEN REWRITE_TAC[KPM_USHR3] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)];;

(* Steps 31--51: the reduction mod p_521 of the 9 words (as in             *)
(* bignum_sqr_p521_alt): h = top >> 9, l = the low 521 bits, then h + l + 1 *)
(* with the carry out = (p_521 <= h + l), and the subtraction of ~carry.    *)
(* Leaves h and l abbreviated, with the facts h < p_521, l <= p_521 and     *)
(* p521_hyb_val r = 2 EXP 521 * h + l.                                      *)

let KPM_REDUCE_TAC =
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
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC (34--42) (31--42) THEN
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
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC (43--51) (43--51);;

(* The value of the 9 reduced words (sum_s43 .. sum_s50, word_and sum_s51  *)
(* 511) is p521_hyb_val r MOD p_521; pops the accumulators.                 *)

let KPM_REDUCED_TAC =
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

(* The x and z blocks: same code at pc + 0x2a20 and pc + 0x2c4c. *)

let kpm_tosat_goal a b = vsubst [mk_small_numeral a,`a:num`; mk_small_numeral b,`b:num`]
 `!pc p res r.
   p521_hyb_carried r /\
   nonoverlapping (word pc,0x2d60) (res,72)
   ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
             read PC s = word(pc + a) /\
             read X20 s = p /\ read X19 s = res /\
             read (memory :> bytes(p,80)) s = r)
        (\s. read PC s = word(pc + b) /\
             read X20 s = p /\ read X19 s = res /\
             read (memory :> bytes(res,72)) s = p521_hyb_val r MOD p_521)
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17; X22] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(res,72)])`;;

let KPM_TOSAT_TAC =
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN KPM_PACK_TAC THEN KPM_REDUCE_TAC THEN
  KPM_REDUCED_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (52--57) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let KPM_TOSAT_X = prove(kpm_tosat_goal 0x2a20 0x2b04, KPM_TOSAT_TAC);;

let KPM_TOSAT_Z = prove(kpm_tosat_goal 0x2c4c 0x2d30, KPM_TOSAT_TAC);;

(* The y block (pc + 0x2b0c): the same reduction, then y := p_521 - y if  *)
(* y <> 0 and the flip mask X21 is all ones (xor with the mask).           *)

let KPM_WORD_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x /\
             word_and (word 18446744073709551615) x = x /\
             word_xor x (word 18446744073709551615) = word_not x`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let KPM_ZERO_TEST_TAC : tactic = fun (asl,w) ->
  let t = find_term (fun t -> match t with
             Comb(Const("val",_),Comb(Comb(Const("word_sub",_),_),z)) ->
               z = `word 0:int64`
           | _ -> false) w in
  (SUBGOAL_THEN (mk_eq(mk_eq(t,`0`), `y = 0`)) SUBST1_TAC THENL
    [EXPAND_TAC "y" THEN
     REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL; WORD_SUB_0; VAL_EQ_0;
                 WORD_OR_EQ_0] THEN
     CONV_TAC TAUT;
     ALL_TAC]) (asl,w);;

let kpm_tosat_y_goal = `!pc p res r b.
   p521_hyb_carried r /\
   nonoverlapping (word pc,0x2d60) (res,72)
   ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
             read PC s = word(pc + 0x2b0c) /\
             read X20 s = p /\ read X19 s = res /\
             read X21 s = (if b then word 18446744073709551615 else word 0) /\
             read (memory :> bytes(p,80)) s = r)
        (\s. read PC s = word(pc + 0x2c44) /\
             read X20 s = p /\ read X19 s = res /\
             read (memory :> bytes(res,72)) s =
               (if b then (p_521 - p521_hyb_val r MOD p_521) MOD p_521
                else p521_hyb_val r MOD p_521))
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17; X22] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(res,72)])`;;

let KPM_TOSAT_Y = prove
 (kpm_tosat_y_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN KPM_PACK_TAC THEN KPM_REDUCE_TAC THEN
  KPM_REDUCED_TAC THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s43; sum_s44; sum_s45; sum_s46; sum_s47; sum_s48; sum_s49; sum_s50;
      word_and sum_s51 (word 511)] < p_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (52--78) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[GSYM(ASSUME `p521_hyb_val r = 2 EXP 521 * h + l`)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `p521_hyb_val r MOD p_521`)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s78" THEN
  ABBREV_TAC `n8 = word_and (sum_s51:int64) (word 511)` THEN
  ABBREV_TAC `y = bignum_of_wordlist [sum_s43; sum_s44; sum_s45; sum_s46;
                    sum_s47; sum_s48; sum_s49; sum_s50; n8]` THEN
  SUBGOAL_THEN `(p_521 - y) MOD p_521 = if y = 0 then 0 else p_521 - y`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o lhand o snd) THEN
    UNDISCH_TAC `y < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[WORD_AND_0; WORD_XOR_0; KPM_WORD_ONES] THEN
  KPM_ZERO_TEST_TAC THEN ASM_CASES_TAC `y = 0` THEN
  ASM_REWRITE_TAC[WORD_AND_0; WORD_XOR_0; KPM_WORD_ONES] THEN
  SUBGOAL_THEN `val(n8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [EXPAND_TAC "n8" THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(val(word_xor (n8:int64) (word 511))):real = &511 - &(val n8)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
    ASM_SIMP_TAC[WORD_XOR_MASK_WORD; VAL_WORD_SUB_CASES] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE `n < 2 EXP 9 ==> n <= 511`)) THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
    SIMP_TAC[REAL_OF_NUM_SUB];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  EXPAND_TAC "y" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let KPM_NEG_MOD = prove
 (`!y. &((p_521 - y MOD p_521) MOD p_521):int = (--(&y rem &p_521)) rem &p_521`,
  GEN_TAC THEN
  SUBGOAL_THEN `y MOD p_521 <= p_521` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);;

let kpm_final_acts = [Ks(1,11); Kx; Kc("rr",12); Ks(13,18); Kx; Kc("rr",19); Ks(20,25); Kx; Kc("rr",26); Ks(27,31); Kx; Kc("rr",32)];;

let kpm_final_goal =
 `!pc sp res b x n z f2 f4 f4c U V F.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    nonoverlapping (res,216) (word pc,0x2d60) /\
    nonoverlapping (res,216) (sp,16960) /\
    p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
    p521_hyb_carried f2 /\ p521_hyb_carried f4 /\ p521_hyb_carried f4c
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x299c) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes(sp,720)) s = p521_kp_room n n /\
          read (memory :> bytes64 (word_add sp (word 720))) s = res /\
          read (memory :> bytes64 (word_add sp (word 760))) s =
            (if b then word 18446744073709551615 else word 0) /\
          read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
          read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
          read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
          read (memory :> bytes(word_add sp (word 5744),80)) s = f2 /\
          read (memory :> bytes(word_add sp (word 5824),80)) s = f4 /\
          read (memory :> bytes(word_add sp (word 6064),80)) s = f4c /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2d30) /\
          bignum_from_memory(res,9) s < p_521 /\
          bignum_from_memory(word_add res (word 72),9) s < p_521 /\
          bignum_from_memory(word_add res (word 144),9) s < p_521 /\
          (&(bignum_from_memory(res,9) s),
           &(bignum_from_memory(word_add res (word 72),9) s),
           &(bignum_from_memory(word_add res (word 144),9) s)) =
          p521_kp_flipy b
           (p521_kp_final
             (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
              &(p521_hyb_val z) rem &p_521,U,V,F)
             (&(p521_hyb_val f2) rem &p_521,&(p521_hyb_val f4) rem &p_521,
              &(p521_hyb_val f4c) rem &p_521)))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 896),80);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 6224),240);
                 memory :> bytes(res,216)])`;;

(* ------------------------------------------------------------------------- *)
(* The final part (pc + 0x299c .. pc + 0x2d30): the 4 leaf calls (the first  *)
(* finishes the pending N * N of the last window into the dummy slot), then *)
(* the three conversion blocks.                                              *)
(* ------------------------------------------------------------------------- *)

let KPM_TOSAT_BIGSTEP_TAC th poff args name : tactic = fun (asl,w) ->
  let r = kpm_mem_value asl (kpm_spoff poff) 80 in
  let th' = SPECL ([`pc:num`; kpm_spoff poff] @ [hd args; r] @ tl args) th in
  KPM_BIGSTEP_TAC th' name (asl,w);;

let KPM_FINAL_CHAIN_TAC : tactic = fun (asl,w) ->
  let fin_tm = find_term (fun t ->
     is_comb t &&
     (try fst(dest_const(fst(strip_comb t))) = "p521_kp_final"
      with Failure _ -> false) &&
     length(snd(strip_comb t)) = 2) w in
  let th = P521_KP_LET_MATCH p521_kp_final
             (p521_kp_flatten_vs (snd(strip_comb fin_tm))) (map snd asl) in
  REWRITE_TAC[th] (asl,w);;

let KPM_FINAL = prove
 (kpm_final_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word pc,0x2d60) (res:int64,72) /\
    nonoverlapping (word pc,0x2d60) (word_add res (word 72):int64,72) /\
    nonoverlapping (word pc,0x2d60) (word_add res (word 144):int64,72)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  KPM_ACTS_TAC kpm_final_acts THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (33--37) THEN
  KPM_TOSAT_BIGSTEP_TAC KPM_TOSAT_X 6224 [`res:int64`] "s38" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (39--40) THEN
  KPM_TOSAT_BIGSTEP_TAC KPM_TOSAT_Y 6304
    [`word_add res (word 72):int64`; `b:bool`] "s41" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (42--43) THEN
  KPM_TOSAT_BIGSTEP_TAC KPM_TOSAT_Z 6384
    [`word_add res (word 144):int64`] "s44" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; ARITH_RULE `8 * 9 = 72`] THEN
  ASM_REWRITE_TAC[] THEN KPM_FINAL_CHAIN_TAC THEN
  REWRITE_TAC[p521_kp_flipy; PAIR_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[KPM_NEG_MOD; INT_OF_NUM_REM; MOD_LT_EQ] THEN
  REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* The scalar part (pc + 0x1954 .. pc + 0x1b50): k = n MOD n_521 (as in      *)
(* bignum_mod_n521_9), K = if EVEN k then n_521 - k else k, the flip mask at *)
(* sp + 760 and E = K DIV 2 + 2^521 at sp + 6464 (80 bytes), then the        *)
(* initial registers of the recoding loop.                                   *)
(* ========================================================================= *)

let KPM_VAL_AND1 = prove
 (`!x:int64. val(word_and x (word 1)) = val x MOD 2`,
  GEN_TAC THEN MP_TAC(ISPECL [`x:int64`; `1`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let KPM_VAL_EXTR1 = prove
 (`!(h:int64) (l:int64). val(word_subword (word_join h l:int128) (1,64):int64) =
               val l DIV 2 + 2 EXP 63 * (val h MOD 2)`,
  REPEAT GEN_TAC THEN SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; ARITH_RULE `1 <= 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let KPM_TOPE_BLAST = WORD_BLAST
 `!x:int64. word_or (word_ushr (word_and x (word 511)) 1) (word 512) =
            word_add (word_ushr (word_and x (word 511)) 1) (word 512)`;;

let KPM_VAL_TOPE = prove
 (`!w:int64. val w < 2 EXP 9
             ==> val(word_or (word_ushr w 1) (word 512)) = val w DIV 2 + 512`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `w:int64 = word_and w (word 511)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`);
                VAL_WORD_AND_MASK_WORD] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[KPM_TOPE_BLAST; VAL_WORD_ADD; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`); VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(w:int64)`; `512`] MOD_LT_EQ) THEN ARITH_TAC);;

let KPM_SHR1 = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8:int64 k.
     bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8] = k /\
     val w8 < 2 EXP 9
     ==> bignum_of_wordlist
          [word_subword (word_join w1 w0:int128) (1,64);
           word_subword (word_join w2 w1:int128) (1,64);
           word_subword (word_join w3 w2:int128) (1,64);
           word_subword (word_join w4 w3:int128) (1,64);
           word_subword (word_join w5 w4:int128) (1,64);
           word_subword (word_join w6 w5:int128) (1,64);
           word_subword (word_join w7 w6:int128) (1,64);
           word_subword (word_join w8 w7:int128) (1,64);
           word_or (word_ushr w8 1) (word 512); word 0] =
         k DIV 2 + 2 EXP 521`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  ASM_SIMP_TAC[bignum_of_wordlist; KPM_VAL_EXTR1; KPM_VAL_TOPE; VAL_WORD_0] THEN
  MAP_EVERY (fun i ->
    let v = mk_comb(`val:int64->num`, mk_var("w"^string_of_int i, `:int64`)) in
    MP_TAC(SPECL [v; `2`] DIVISION)) (0--8) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun i ->
    let v = mk_comb(`val:int64->num`, mk_var("w"^string_of_int i, `:int64`)) in
    let q = mk_var("q"^string_of_int i, `:num`)
    and r = mk_var("r"^string_of_int i, `:num`)
    and x = mk_var("x"^string_of_int i, `:num`) in
    SPEC_TAC(mk_comb(mk_comb(`(DIV)`, v), `2`), q) THEN
    SPEC_TAC(mk_comb(mk_comb(`(MOD)`, v), `2`), r) THEN
    SPEC_TAC(v, x)) (0--8) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  W(fun (asl,w) ->
     let l = lhs w and big = lhand(lhand(rhs w)) in
     SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`(DIV)`, big), `2`),
                         mk_comb(mk_comb(`(-)`, l), `2 EXP 521`))) SUBST1_TAC) THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r0:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ARITH_TAC]);;

let kpm_scal_goal =
 `!pc sp scalar n.
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x1954) /\
          read SP s = sp /\
          read X1 s = scalar /\
          bignum_from_memory (scalar,9) s = n)
     (\s. read PC s = word(pc + 0x1b50) /\
          read X3 s = word 516 /\
          read X5 s = word_add sp (word 6544) /\
          read X6 s = word_add sp (word 6464) /\
          read X8 s = word 0 /\
          read X15 s = word 0 /\
          read (memory :> bytes64 (word_add sp (word 760))) s =
            (if p521_kp_flip n then word 18446744073709551615 else word 0) /\
          read (memory :> bytes(word_add sp (word 6464),80)) s =
            p521_kp_K n DIV 2 + 2 EXP 521)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 760),8);
                 memory :> bytes(word_add sp (word 6464),80)])`;;

let KPM_SCAL = prove
 (kpm_scal_goal,
  REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`; `sp:int64`; `scalar:int64`; `n:num`] THEN
  DISCH_TAC THEN
  BIGNUM_TERMRANGE_TAC `9` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 9)) s0` THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--3) THEN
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
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC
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
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC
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
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC
   [50; 52; 54; 56; 59; 60; 61; 62; 63] (48--64) THEN
  SUBGOAL_THEN
   `n MOD n_521 =
    bignum_of_wordlist [sum_s50; sum_s52; sum_s54; sum_s56; sum_s59; sum_s60;
                        sum_s61; sum_s62; word_and sum_s63 (word 511)]`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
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
     `x - (q + &1) * n + n:real = x - q * n`] THEN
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
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
   ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ARM_ACCSTEPS_TAC P521_JSCALARMUL_ALT_EXEC [69;74;79;84;86;88;89;90;92] (65--92) THEN
  SUBGOAL_THEN `n MOD n_521 < n_521` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s69; sum_s74; sum_s79; sum_s84; sum_s86; sum_s88;
                        sum_s89; sum_s90; sum_s92] = n_521 - n MOD n_521`
  ASSUME_TAC THENL
  [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 9)` THEN
   REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH; ARITH];
     REWRITE_TAC[n_521] THEN ARITH_TAC;
     REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
     CONV_TAC WORD_REDUCE_CONV THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
   ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (93--127) THEN
  SUBGOAL_THEN `p521_kp_flip n <=> val(word_and (sum_s50:int64) (word 1)) = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[p521_kp_flip; KPM_VAL_AND1] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `n MOD n_521`)) THEN
    REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
    REWRITE_TAC[EVEN_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sum_s92:int64) < 2 EXP 9` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `val(sum_s92:int64) =
      bignum_of_wordlist [sum_s69; sum_s74; sum_s79; sum_s84; sum_s86; sum_s88;
                          sum_s89; sum_s90; sum_s92] DIV 2 EXP 512`
    SUBST1_TAC THENL
     [CONV_TAC(RAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_521] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_and sum_s63 (word 511):int64) < 2 EXP 9` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`); VAL_WORD_AND_MASK_WORD] THEN
    REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> lhs(concl th) = `n MOD n_521`)) THEN
  (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[p521_kp_K] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC KPM_SHR1 THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The recoding loop (pc + 0x1b50 .. pc + 0x1bb0). From E = K DIV 2 + 2^521  *)
(* at sp + 6464 it writes 87 digit byte pairs at sp + 6544: digit u (window  *)
(* 86 - u) has index byte p521_kp_idx sc u and sign byte p521_kp_neg sc u.   *)
(* kpm_digs sc i is the number made of the first i pairs.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The digit bytes as a number.                                              *)
(* ------------------------------------------------------------------------- *)

let kpm_digs = define
 `kpm_digs sc 0 = 0 /\
  kpm_digs sc (SUC i) =
    kpm_digs sc i +
    2 EXP (16 * i) *
    (p521_kp_idx sc i + 256 * (if p521_kp_neg sc i then 1 else 0))`;;

let KPM_DIG_LT = prove
 (`!sc i. p521_kp_idx sc i + 256 * (if p521_kp_neg sc i then 1 else 0) < 2 EXP 16`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`sc:num`; `i:num`] P521_KP_IDX_RANGE) THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let KPM_DIGS_BOUND = prove
 (`!sc i. kpm_digs sc i < 2 EXP (16 * i)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[kpm_digs] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`sc:num`; `i:num`] KPM_DIG_LT) THEN
  ABBREV_TAC `d = p521_kp_idx sc i + 256 * (if p521_kp_neg sc i then 1 else 0)` THEN
  REWRITE_TAC[ARITH_RULE `16 * SUC i = 16 * i + 16`; EXP_ADD] THEN
  DISCH_TAC THEN
  TRANS_TAC LTE_TRANS `2 EXP (16 * i) * (d + 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let KPM_DIGS_SPLIT = prove
 (`!sc i w. w < i
            ==> ?r. kpm_digs sc i =
                    kpm_digs sc w +
                    2 EXP (16 * w) *
                    ((p521_kp_idx sc w + 256 * (if p521_kp_neg sc w then 1 else 0)) +
                     2 EXP 16 * r)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `w:num` THEN STRIP_TAC THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[kpm_digs] THEN ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
    EXISTS_TAC `r + 2 EXP (16 * (i - w - 1)) *
                (p521_kp_idx sc i + 256 * (if p521_kp_neg sc i then 1 else 0))` THEN
    ASM_REWRITE_TAC[kpm_digs] THEN
    SUBGOAL_THEN `2 EXP (16 * i) = 2 EXP (16 * w) * 2 EXP 16 * 2 EXP (16 * (i - w - 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ARITH_TAC]]);;

let KPM_DIGS_DIGIT = prove
 (`!sc i w. w < i
            ==> (kpm_digs sc i DIV 2 EXP (16 * w)) MOD 256 = p521_kp_idx sc w /\
                (kpm_digs sc i DIV 2 EXP (16 * w + 8)) MOD 256 =
                (if p521_kp_neg sc w then 1 else 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`sc:num`; `i:num`; `w:num`] KPM_DIGS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`sc:num`; `w:num`] KPM_DIGS_BOUND) THEN
  MP_TAC(SPECL [`sc:num`; `w:num`] P521_KP_IDX_RANGE) THEN
  ABBREV_TAC `b = if p521_kp_neg sc w then 1 else 0` THEN
  SUBGOAL_THEN `b < 2` MP_TAC THENL
   [EXPAND_TAC "b" THEN COND_CASES_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `x = p521_kp_idx sc w` THEN
  ABBREV_TAC `d = kpm_digs sc w` THEN
  ABBREV_TAC `e = 2 EXP (16 * w)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(d + e * ((x + 256 * b) + 2 EXP 16 * r)) DIV e =
                (b + 256 * r) * 256 + x` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_RING;
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ARITH_RULE `x < 32 ==> x < 256`; ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `b + 256 * r = r * 256 + b`; MOD_MULT_ADD] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `b < 2 ==> b < 256`]);;

(* ------------------------------------------------------------------------- *)
(* The window: word address of E and the funnel shift.                      *)
(* ------------------------------------------------------------------------- *)

let KPM_SHL_USHR = prove
 (`!t. t < 2 EXP 64 ==> word_shl (word_ushr (word t:int64) 6) 3 = word (8 * (t DIV 64))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[word_shl; word_ushr] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `t < 2 EXP 64 ==> t DIV 2 EXP 6 < 2 EXP 64`] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let KPM_EWORD = prove
 (`!a ev j s. read (memory :> bytes(a,80)) s = ev /\ j < 10
              ==> read (memory :> bytes64 (word_add a (word (8 * j)))) s =
                  word(bigdigit ev j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  ASM_REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY; WORD_VAL]);;

let KPM_FUNNEL6 = prove
 (`!(lo:int64) (hi:int64) k.
     k < 64
     ==> val(word_or (word_ushr lo k) (word_shl (word_shl hi 1) (63 - k))) MOD 64 =
         ((2 EXP 64 * val hi + val lo) DIV 2 EXP k) MOD 64`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_0; BIT_WORD_AND; BIT_WORD_USHR;
                BIT_WORD_SHL; DIMINDEX_64] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `64 <= b + k` THENL
     [ASM_MESON_TAC[BIT_TRIVIAL; DIMINDEX_64]; ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64] THEN
  SUBGOAL_THEN `(2 EXP (63 - k) * (2 EXP 1 * val(hi:int64)) MOD 2 EXP 64) MOD 2 EXP 64 =
                (2 EXP (64 - k) * val hi) MOD 2 EXP 64` SUBST1_TAC THENL
   [CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 * val(hi:int64) + val(lo:int64)) DIV 2 EXP k =
                2 EXP (64 - k) * val hi + val lo DIV 2 EXP k` SUBST1_TAC THENL
   [SUBGOAL_THEN `2 EXP 64 = 2 EXP (64 - k) * 2 EXP k` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(a * b) * c + d = (a * c) * b + d:num`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 64 * 2 EXP 58`] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD] THEN
  REWRITE_TAC[ADD_SYM]);;

let KPM_AND63 = prove
 (`!x:int64. word_and x (word 63) = word(val x MOD 64)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPECL [`x:int64`; `6`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64)`; `64`] MOD_LT_EQ) THEN ARITH_TAC);;

let KPM_SHIFTAMTS = prove
 (`!t. t < 2 EXP 64
       ==> val(word_and (word t) (word 63):int64) MOD 64 = t MOD 64 /\
           val(word_not(word_and (word t) (word 63)):int64) MOD 64 =
           63 - t MOD 64`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[KPM_AND63] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  SUBGOAL_THEN `t MOD 64 < 64 /\ t MOD 64 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:num`; `64`] MOD_LT_EQ) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; VAL_WORD_NOT; VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2 EXP 58 - 1` THEN
  ASM_ARITH_TAC);;

let KPM_PAIR_WINDOW = prove
 (`!ev j m. m < 64
        ==> ((2 EXP 64 * bigdigit ev (j + 1) + bigdigit ev j) DIV 2 EXP m) MOD 64 =
            (ev DIV 2 EXP (64 * j + m)) MOD 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bigdigit] THEN
  REWRITE_TAC[ARITH_RULE `64 * (j + 1) = 64 * j + 64`; EXP_ADD; GSYM DIV_DIV] THEN
  ABBREV_TAC `a = ev DIV 2 EXP (64 * j)` THEN
  SUBGOAL_THEN `2 EXP 64 * (a DIV 2 EXP 64) MOD 2 EXP 64 + a MOD 2 EXP 64 =
                a MOD 2 EXP 128` SUBST1_TAC THENL
   [SUBGOAL_THEN `2 EXP 128 = 2 EXP 64 * 2 EXP 64` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[MOD_MULT_MOD] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[DIV_MOD] THEN
  REWRITE_TAC[ARITH_RULE `64 = 2 EXP 6`; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let KPM_WINDOW6 = prove
 (`!ev t. t < 2 EXP 64
       ==> word_and
            (word_or (word_jushr (word (bigdigit ev (t DIV 64)):int64)
                                 (word_and (word t) (word 63)))
                     (word_jshl (word_shl (word (bigdigit ev (t DIV 64 + 1))) 1)
                                (word_not (word_and (word t) (word 63)))))
            (word 63) =
           word((ev DIV 2 EXP t) MOD 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; word_jshl; DIMINDEX_64] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP KPM_SHIFTAMTS th]) THEN
  GEN_REWRITE_TAC LAND_CONV [KPM_AND63] THEN AP_TERM_TAC THEN
  SIMP_TAC[KPM_FUNNEL6; MOD_LT_EQ; ARITH_EQ] THEN
  SIMP_TAC[VAL_WORD; DIMINDEX_64; BIGDIGIT_BOUND; MOD_LT] THEN
  SIMP_TAC[KPM_PAIR_WINDOW; MOD_LT_EQ; ARITH_EQ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two digit bytes and the loop control.                                 *)
(* ------------------------------------------------------------------------- *)

let KPM_BYTES2 = prove
 (`!(a:int64) s. read (memory :> bytes(a,2)) s =
                 val(read (memory :> bytes8 a) s) +
                 256 * val(read (memory :> bytes8 (word_add a (word 1))) s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `1`; `read memory s`] READ_BYTES_COMBINE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BYTES8]);;

let KPM_BYTES_EXTEND2 = prove
 (`!sp m k s b0 b1.
     read (memory :> bytes8 (word_add sp (word (m + k)))) s = b0 /\
     read (memory :> bytes8 (word_add sp (word ((m + k) + 1)))) s = b1
     ==> read (memory :> bytes(word_add sp (word m),k + 2)) s =
         read (memory :> bytes(word_add sp (word m),k)) s +
         2 EXP (8 * k) * (val(b0:byte) + 256 * val(b1:byte))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; KPM_BYTES2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_ASSOC] THEN
  ASM_REWRITE_TAC[]);;

let KPM_RECODE_IDX = prove
 (`!e. e < 64
       ==> val(word_zx(word_zx(word_and
             (word_xor (word_sub (word_subword (word e:int64) (5,1):int64) (word 1))
                       (word e)) (word 31)):int32):byte) =
           (if 32 <= e then e - 32 else 31 - e)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let KPM_RECODE_NEG = prove
 (`!c e. e < 64
         ==> val(word_zx(word_zx(word_xor
               (word_xor (word_xor (word_subword (word e:int64) (5,1):int64) (word 1))
                         (word_and (word_and (word_xor
                            (word_sub (word_subword (word e:int64) (5,1):int64) (word 1))
                            (word e)) (word 31)) (word 1)))
               (word (if c then 1 else 0))):int32):byte) =
             (if ((e < 32 <=> ODD(if 32 <= e then e - 32 else 31 - e)) <=> c)
              then 1 else 0)`,
  GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let KPM_RECODE_NF = prove
 (`!i. i < 87
       ==> (ival(word_sub (word (516 - 6 * i)) (word 6):int64) < &0 <=> i + 1 = 87)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let KPM_X8 = prove
 (`!i. i < 2 EXP 64
       ==> word_and (word i) (word 1):int64 =
           word(if 2 <= i + 1 /\ EVEN(i + 1) then 1 else 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ; KPM_VAL_AND1] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[EVEN_ADD; ARITH_EVEN] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1] THEN
  CONV_TAC NUM_REDUCE_CONV THENL
   [ASM_REWRITE_TAC[GSYM EVEN_MOD];
    REWRITE_TAC[ARITH_RULE `2 <= i + 1 <=> ~(i = 0)`] THEN
    ASM_CASES_TAC `i = 0` THENL
     [UNDISCH_TAC `~EVEN i` THEN ASM_REWRITE_TAC[EVEN];
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[GSYM ODD_MOD; GSYM NOT_EVEN]]]);;

(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

let kpm_recode_goal =
 `!pc sp sc.
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x1b50) /\
          read SP s = sp /\
          read X3 s = word 516 /\
          read X5 s = word_add sp (word 6544) /\
          read X6 s = word_add sp (word 6464) /\
          read X8 s = word 0 /\
          read X15 s = word 0 /\
          read (memory :> bytes(word_add sp (word 6464),80)) s =
            p521_kp_K sc DIV 2 + 2 EXP 521)
     (\s. read PC s = word(pc + 0x1bb0) /\
          read (memory :> bytes(word_add sp (word 6544),174)) s = kpm_digs sc 87)
     (MAYCHANGE [PC; X3; X5; X7; X8; X9; X10; X11; X12; X13; X14; X15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 6544),174)])`;;

let kpm_recode_inv =
 `\i s. (read SP s = sp /\
         read X3 s = word_sub (word 516) (word (6 * i)) /\
         read X5 s = word_add sp (word (6544 + 2 * i)) /\
         read X6 s = word_add sp (word 6464) /\
         read X8 s = word(if 2 <= i /\ EVEN i then 1 else 0) /\
         read X15 s = word i /\
         read (memory :> bytes(word_add sp (word 6464),80)) s =
           p521_kp_K sc DIV 2 + 2 EXP 521 /\
         read (memory :> bytes(word_add sp (word 6544),2 * i)) s =
           kpm_digs sc i) /\
        (read NF s <=> i = 87)`;;

let KPM_RECODE = prove
 (kpm_recode_goal,
  REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`; `sp:int64`; `sc:num`] THEN DISCH_TAC THEN
  ENSURES_WHILE_PUP_TAC `87` `pc + 0x1b50` `pc + 0x1bac` kpm_recode_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[kpm_digs; WORD_SUB_0] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `word_sub (word 516) (word (6 * i)):int64 = word (516 - 6 * i)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[WORD_SUB] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `t = 516 - 6 * i` THEN
    SUBGOAL_THEN `t <= 516` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `ev = p521_kp_K sc DIV 2 + 2 EXP 521` THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPM_SHL_USHR
      (MP (ARITH_RULE `t <= 516 ==> t < 2 EXP 64`) (ASSUME `t <= 516`))]) THEN
    ABBREV_TAC `j = t DIV 64` THEN
    SUBGOAL_THEN `j < 9` ASSUME_TAC THENL [EXPAND_TAC "j" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
    MP_TAC(SPECL [`word_add sp (word 6464):int64`; `ev:num`; `j:num`; `s3:armstate`]
           KPM_EWORD) THEN
    MP_TAC(SPECL [`word_add sp (word 6464):int64`; `ev:num`; `j + 1`; `s3:armstate`]
           KPM_EWORD) THEN
    ASM_REWRITE_TAC[ARITH_RULE `j + 1 < 10 <=> j < 9`;
                    MATCH_MP (ARITH_RULE `j < 9 ==> j < 10`) (ASSUME `j < 9`)] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REWRITE_TAC[ARITH_RULE `6464 + 8 * (j + 1) = (6464 + 8 * j) + 8`] THEN
    REPEAT STRIP_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (4--10) THEN
    MP_TAC(SPECL [`ev:num`; `t:num`] KPM_WINDOW6) THEN
    ASM_REWRITE_TAC[MP (ARITH_RULE `t <= 516 ==> t < 2 EXP 64`) (ASSUME `t <= 516`)] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ABBREV_TAC `e = (ev DIV 2 EXP t) MOD 64` THEN
    SUBGOAL_THEN `e < 64` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (11--23) THEN
    SUBGOAL_THEN `e = p521_kp_e sc (86 - i)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[p521_kp_e] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `6 * (86 - i) = t` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`sp:int64`; `6544`; `2 * i`; `s23:armstate`;
                `read (memory :> bytes8 (word_add sp (word (6544 + 2 * i)))) s23`;
                `read (memory :> bytes8 (word_add sp (word ((6544 + 2 * i) + 1)))) s23`]
               KPM_BYTES_EXTEND2) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes(word_add sp (word 6544),2 * (i + 1))) s23 =
                  kpm_digs sc (i + 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `2 * (i + 1) = 2 * i + 2`] THEN
      SIMP_TAC[KPM_RECODE_IDX; KPM_RECODE_NEG; P521_KP_E_RANGE] THEN
      REWRITE_TAC[GSYM ADD1; kpm_digs; p521_kp_neg; p521_kp_idx] THEN
      REWRITE_TAC[ARITH_RULE `8 * 2 * i = 16 * i`];
      ALL_TAC] THEN
    MP_TAC(SPEC `i:num` KPM_RECODE_NF) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `word_sub (word t) (word 6):int64 = word_sub (word 516) (word (6 * (i + 1)))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [EXPAND_TAC "t" THEN
      SUBGOAL_THEN `word (516 - 6 * i):int64 = word_sub (word 516) (word (6 * i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[WORD_SUB] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `word_add (word_add sp (word (6544 + 2 * i))) (word 2):int64 =
                  word_add sp (word (6544 + 2 * (i + 1)))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPM_X8
      (MP (ARITH_RULE `i < 87 ==> i < 2 EXP 64`) (ASSUME `i < 87`)); GSYM WORD_ADD]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The constants and the table init (pc + 0x1bb0 .. pc + 0x1f60): the vector *)
(* constants Q23..Q31, the R-forms zero (sp + 816) and one (sp + 3824, 5104, *)
(* 5184, 16800, 16880), then 19 local calls, the first a junk leaf finish:   *)
(* chain p521_kp_tinit of the input R-forms.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* R-forms stored by 128-bit stores; chain equations on subterms.            *)
(* ------------------------------------------------------------------------- *)

let KPM_BYTES16_128 = prove
 (`!(a:int64) s. read (memory :> bytes(a,16)) s = val(read (memory :> bytes128 a) s)`,
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `16`; `read memory s`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let KPM_RFORM_OF128 = prove
 (`!(a:int64) s (v0:int128) (v1:int128) (v2:int128) (v3:int128) (v4:int128).
     read (memory :> bytes128 a) s = v0 /\
     read (memory :> bytes128 (word_add a (word 16))) s = v1 /\
     read (memory :> bytes128 (word_add a (word 32))) s = v2 /\
     read (memory :> bytes128 (word_add a (word 48))) s = v3 /\
     read (memory :> bytes128 (word_add a (word 64))) s = v4
     ==> read (memory :> bytes(a,80)) s =
         val v0 + 2 EXP 128 * (val v1 + 2 EXP 128 * (val v2 + 2 EXP 128 *
         (val v3 + 2 EXP 128 * val v4)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `80 = 16 + 64`; ARITH_RULE `64 = 16 + 48`;
              ARITH_RULE `48 = 16 + 32`; ARITH_RULE `32 = 16 + 16`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; KPM_BYTES16_128] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let KPM_CHAIN_SUB_TAC defs : tactic = fun (asl,w) ->
  let arity d = length(snd(strip_comb(lhs(snd(strip_forall(concl d)))))) in
  let dl = map (fun d -> kpm_def_name d, (d, arity d)) defs in
  let is_app t = try let f,args = strip_comb t in
                   let (_,n) = assoc (fst(dest_const f)) dl in length args = n
                 with Failure _ -> false in
  let apps = setify(find_terms is_app w) in
  let facts = map snd asl in
  let ths = map (fun t -> let f,args = strip_comb t in
                  let (d,_) = assoc (fst(dest_const f)) dl in
                  P521_KP_LET_MATCH d (p521_kp_flatten_vs args) facts) apps in
  REWRITE_TAC ths (asl,w);;

let KPM_RFORM_STORE_TAC k : tactic = fun (asl,w) ->
  let get128 off =
    let p = kpm_spoff off in
    find (fun th -> let c = concl th in is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes128",_),p'))),_) -> p' = p
        | _ -> false)) (map snd asl) in
  let ths = map (fun i -> get128 (k + 16 * i)) (0--4) in
  let s = rand(lhs(concl(hd ths))) in
  let vs = map (rhs o concl) ths in
  let ith = SPECL ([kpm_spoff k; s] @ vs) KPM_RFORM_OF128 in
  let ith' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) ith in
  let th = MP ith' (end_itlist CONJ ths) in
  ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[VAL_WORD; DIMINDEX_128] THENC
                                 NUM_REDUCE_CONV)) th) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The segment.                                                              *)
(* ------------------------------------------------------------------------- *)

let kpm_tinit_acts = [Ks(1,62); Kx; Kc("ssj",63); Ks(64,67); Kx; Kc("ss",68); Ks(69,76); Kc("uv0",77); Ks(78,84); Kx; Kc("rr",85); Ks(86,90); Kc("v24",91); Ks(92,95); Kc("v24",96); Ks(97,102); Kx; Kc("rr",103); Ks(104,108); Kx; Kc("ss",109); Ks(110,111); Kr 6720; Ks(112,131); Kx; Kc("rr",132); Ks(133,144); Kc("vsub",145); Ks(146,150); Kx; Kc("ss",151); Ks(152,158); Kx; Kc("rr",159); Ks(160,161); Kr 6800; Ks(162,176); Kx; Kc("rr",177); Ks(178,189); Kc("vsub",190); Ks(191,197); Kx; Kc("rr",198); Ks(199,203); Kx; Kc("ss",204); Ks(205,211); Kc("vsub",212); Ks(213,214); Kr 4704; Ks(215,224); Kr 4784; Ks(225,239); Kx; Kc("rr",240); Ks(241,252); Kc("vsub",253); Ks(254,255)];;

let kpm_tinit_goal =
 `!pc sp xi yi zi.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    p521_hyb_carried xi /\ p521_hyb_carried yi /\ p521_hyb_carried zi
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x1bb0) /\
          read SP s = sp /\
          read (memory :> bytes(word_add sp (word 3904),80)) s = xi /\
          read (memory :> bytes(word_add sp (word 3984),80)) s = yi /\
          read (memory :> bytes(word_add sp (word 4064),80)) s = zi)
     (\s. read PC s = word(pc + 0x1f60) /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 7040) /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(word_add sp (word 3824),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 5104),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 5184),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 16800),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 16880),80)) s = 8 /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431 /\
          ?z2 e4 y2y x0 n0 m0 l0 x1 q a bb lam.
            read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q l0 /\
            read (memory :> bytes(word_add sp (word 4144),80)) s = z2 /\
            read (memory :> bytes(word_add sp (word 4544),80)) s = e4 /\
            read (memory :> bytes(word_add sp (word 5504),80)) s = y2y /\
            read (memory :> bytes(word_add sp (word 6720),80)) s = x0 /\
            read (memory :> bytes(word_add sp (word 6800),80)) s = n0 /\
            read (memory :> bytes(word_add sp (word 6880),80)) s = m0 /\
            read (memory :> bytes(word_add sp (word 6960),80)) s = l0 /\
            read (memory :> bytes(word_add sp (word 7040),80)) s = x1 /\
            read (memory :> bytes(word_add sp (word 4864),80)) s = q /\
            read (memory :> bytes(word_add sp (word 4944),80)) s = a /\
            read (memory :> bytes(word_add sp (word 4704),80)) s = bb /\
            read (memory :> bytes(word_add sp (word 5024),80)) s = lam /\
            p521_hyb_carried z2 /\ p521_hyb_carried e4 /\ p521_hyb_carried y2y /\
            p521_hyb_carried x0 /\ p521_hyb_carried n0 /\ p521_hyb_carried m0 /\
            p521_hyb_carried l0 /\ p521_hyb_carried x1 /\ p521_hyb_carried q /\
            p521_hyb_carried a /\ p521_hyb_carried bb /\ p521_hyb_carried lam /\
            FST(p521_kp_tinit (&(p521_hyb_val xi),&(p521_hyb_val yi),&(p521_hyb_val zi))) =
            (&(p521_hyb_val z2) rem &p_521,&(p521_hyb_val e4) rem &p_521,
             &(p521_hyb_val y2y) rem &p_521) /\
            FST(FST(SND(p521_kp_tinit (&(p521_hyb_val xi),&(p521_hyb_val yi),
                                       &(p521_hyb_val zi))))) =
            &(p521_hyb_val x0) rem &p_521 /\
            SND(SND(p521_kp_tinit (&(p521_hyb_val xi),&(p521_hyb_val yi),
                                   &(p521_hyb_val zi)))) =
            (&(p521_hyb_val q) rem &p_521,&(p521_hyb_val m0) rem &p_521,
             &(p521_hyb_val n0) rem &p_521,&(p521_hyb_val a) rem &p_521,
             &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l0) rem &p_521,
             &(p521_hyb_val x1) rem &p_521,&(p521_hyb_val lam) rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 816),208);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 3824),80);
                 memory :> bytes(word_add sp (word 4144),1520);
                 memory :> bytes(word_add sp (word 6720),400);
                 memory :> bytes(word_add sp (word 16800),160)])`;;

let KPM_TINIT = prove
 (kpm_tinit_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN
  KPM_ACTS_TAC (fst(chop_list 1 kpm_tinit_acts)) THEN
  MAP_EVERY KPM_RFORM_STORE_TAC [816; 3824; 5104; 5184; 16800; 16880] THEN
  KPM_ACTS_TAC (snd(chop_list 1 kpm_tinit_acts)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tinit] THEN REWRITE_TAC[FST; SND]);;

(* ========================================================================= *)
(* The forward table loop (pc + 0x1f60 .. pc + 0x2254): 15 bodies, each two  *)
(* forward steps (p521_kp_tstep_p then p521_kp_tstep_m), writing the table   *)
(* entries 0 .. 29 at sp + 6720 + 320 j (slots x, n, m, l).                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The table as one number: slots of 80 bytes; entries checked against      *)
(* p521_kp_pre 31.                                                           *)
(* ------------------------------------------------------------------------- *)

let kpm_slot = new_definition
 `kpm_slot tp q = (tp DIV 2 EXP (640 * q)) MOD 2 EXP 640`;;

let kpm_entok = new_definition
 `kpm_entok Xi Yi Zi j x n m l <=>
    p521_hyb_carried x /\ p521_hyb_carried n /\
    p521_hyb_carried m /\ p521_hyb_carried l /\
    (&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
     &(p521_hyb_val m) rem &p_521,&(p521_hyb_val l) rem &p_521) =
    p521_kp_pre 31 Xi Yi Zi j`;;

let kpm_tabpre = new_definition
 `kpm_tabpre Xi Yi Zi k tp <=>
    !j. j < k
        ==> kpm_entok Xi Yi Zi j (kpm_slot tp (4 * j)) (kpm_slot tp (4 * j + 1))
                      (kpm_slot tp (4 * j + 2)) (kpm_slot tp (4 * j + 3))`;;

let KPM_BYTES_APPEND = prove
 (`!(a:int64) m n s.
     read (memory :> bytes(a,m + n)) s =
     read (memory :> bytes(a,m)) s +
     2 EXP (8 * m) * read (memory :> bytes(word_add a (word m),n)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let KPM_SLOT_APPEND = prove
 (`!a b k q. a < 2 EXP (640 * k)
             ==> kpm_slot (a + 2 EXP (640 * k) * b) q =
                 if q < k then kpm_slot a q else kpm_slot b (q - k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kpm_slot] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `2 EXP (640 * k) = 2 EXP (640 * q) * 2 EXP 640 * 2 EXP (640 * (k - q - 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[MOD_MULT_ADD; ARITH_RULE `a + b * c * d = (c * d) * b + a:num`] THEN
    ONCE_REWRITE_TAC[GSYM MULT_ASSOC] THEN REWRITE_TAC[MOD_MULT_ADD];
    SUBGOAL_THEN `2 EXP (640 * q) = 2 EXP (640 * k) * 2 EXP (640 * (q - k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM DIV_DIV] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + b * c = b * c + a:num`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let KPM_SLOT_READ = prove
 (`!(a:int64) k s q.
     80 * q + 80 <= k
     ==> kpm_slot (read (memory :> bytes(a,k)) s) q =
         read (memory :> bytes(word_add a (word (80 * q)),80)) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KPM_BYTES_SLICE] THEN
  REWRITE_TAC[kpm_slot; ARITH_RULE `8 * 80 * q = 640 * q`;
              ARITH_RULE `8 * (80 * q) = 640 * q`; ARITH_RULE `8 * 80 = 640`]);;

let KPM_SLOT_HI = prove
 (`!tp w k q. tp < 2 EXP (640 * k)
              ==> kpm_slot (tp + 2 EXP (640 * k) * w) (k + q) = kpm_slot w q`,
  SIMP_TAC[KPM_SLOT_APPEND; ARITH_RULE `~(k + q < k:num)`; ADD_SUB2]);;

let KPM_SLOT_LO = prove
 (`!tp w k q. tp < 2 EXP (640 * k) /\ q < k
              ==> kpm_slot (tp + 2 EXP (640 * k) * w) q = kpm_slot tp q`,
  SIMP_TAC[KPM_SLOT_APPEND]);;

let KPM_TABPRE_EXTEND = prove
 (`!Xi Yi Zi i tp w.
     tp < 2 EXP (5120 * i) /\ kpm_tabpre Xi Yi Zi (2 * i) tp /\
     kpm_entok Xi Yi Zi (2 * i) (kpm_slot w 0) (kpm_slot w 1)
               (kpm_slot w 2) (kpm_slot w 3) /\
     kpm_entok Xi Yi Zi (2 * i + 1) (kpm_slot w 4) (kpm_slot w 5)
               (kpm_slot w 6) (kpm_slot w 7)
     ==> kpm_tabpre Xi Yi Zi (2 * (i + 1)) (tp + 2 EXP (5120 * i) * w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `5120 * i = 640 * (8 * i)`] THEN STRIP_TAC THEN
  REWRITE_TAC[kpm_tabpre] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < 2 * i` THENL
   [ASM_SIMP_TAC[KPM_SLOT_LO; ARITH_RULE
     `j < 2 * i ==> 4 * j < 8 * i /\ 4 * j + 1 < 8 * i /\
                    4 * j + 2 < 8 * i /\ 4 * j + 3 < 8 * i`] THEN
    UNDISCH_TAC `kpm_tabpre Xi Yi Zi (2 * i) tp` THEN REWRITE_TAC[kpm_tabpre] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `j = 2 * i \/ j = 2 * i + 1` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `4 * 2 * i = 8 * i + 0`;
                  ARITH_RULE `4 * (2 * i) = 8 * i + 0`;
                  ARITH_RULE `4 * (2 * i) + 1 = 8 * i + 1`;
                  ARITH_RULE `4 * (2 * i) + 2 = 8 * i + 2`;
                  ARITH_RULE `4 * (2 * i) + 3 = 8 * i + 3`];
      REWRITE_TAC[ARITH_RULE `4 * (2 * i + 1) = 8 * i + 4`;
                  ARITH_RULE `4 * (2 * i + 1) + 1 = 8 * i + 5`;
                  ARITH_RULE `4 * (2 * i + 1) + 2 = 8 * i + 6`;
                  ARITH_RULE `4 * (2 * i + 1) + 3 = 8 * i + 7`]] THEN
    ASM_SIMP_TAC[KPM_SLOT_HI]]);;

(* ------------------------------------------------------------------------- *)
(* Loop arithmetic and the forward chain.                                    *)
(* ------------------------------------------------------------------------- *)

let KPM_FWD_X28 = prove
 (`!(sp:int64) i. word_add (word_add sp (word ((7040 + 640 * i) + 320))) (word 320) =
                  word_add sp (word (7040 + 640 * (i + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let KPM_FWD_ZF = prove
 (`!(sp:int64) i. i < 15
     ==> (val(word_sub (word_add sp (word (7040 + 640 * (i + 1))))
                       (word_add sp (word 16640))) = 0 <=> i + 1 = 15)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add sp a) (word_add sp b):int64 = word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SUBGOAL_THEN `7040 + 640 * (i + 1) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; ARITH_RULE `16640 < 2 EXP 64`] THEN
  ARITH_TAC);;

let KPM_FWD_2STEP = prove
 (`!Xi Yi Zi i.
     p521_kp_fwd Xi Yi Zi (2 * i + 1) =
     p521_kp_tstep_p (p521_kp_fwd Xi Yi Zi (2 * i)) /\
     p521_kp_fwd Xi Yi Zi (2 * (i + 1)) =
     p521_kp_tstep_m (p521_kp_tstep_p (p521_kp_fwd Xi Yi Zi (2 * i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * i + 1 = SUC(2 * i)`;
              ARITH_RULE `2 * (i + 1) = SUC(SUC(2 * i))`] THEN
  REWRITE_TAC[p521_kp_fwd; EVEN; EVEN_DOUBLE]);;

let KPM_PRE_SND = prove
 (`!Xi Yi Zi i. i < 31
     ==> SND(p521_kp_pre 31 Xi Yi Zi i) =
         (p521_kp_fn (p521_kp_fwd Xi Yi Zi i),
          p521_kp_fm (p521_kp_fwd Xi Yi Zi i),
          p521_kp_fl (p521_kp_fwd Xi Yi Zi i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_pre] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[]);;

let KPM_PRE_X = prove
 (`!Xi Yi Zi i. 0 < i /\ i < 31
     ==> FST(p521_kp_pre 31 Xi Yi Zi i) =
         p521_kp_fx (p521_kp_fwd Xi Yi Zi (i - 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_pre] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < i ==> ~(i = 0)`]);;

let KPM_PAIR_EQ_SPLIT = prove
 (`!(a:A) (b:B) p. (a,b) = p <=> a = FST p /\ b = SND p`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[PAIR_EQ]);;

let KPM_ENTOK_ALT = prove
 (`!Xi Yi Zi j x n m l.
     kpm_entok Xi Yi Zi j x n m l <=>
     p521_hyb_carried x /\ p521_hyb_carried n /\
     p521_hyb_carried m /\ p521_hyb_carried l /\
     &(p521_hyb_val x) rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi j) /\
     (&(p521_hyb_val n) rem &p_521,&(p521_hyb_val m) rem &p_521,
      &(p521_hyb_val l) rem &p_521) = SND(p521_kp_pre 31 Xi Yi Zi j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kpm_entok] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [KPM_PAIR_EQ_SPLIT] THEN
  REWRITE_TAC[]);;

let KPM_FWD_ENTOK = prove
 (`!Xi Yi Zi i xe ne me le xo n1 m1 l1 fq fa fb fl.
     i < 15 /\
     p521_hyb_carried xe /\ p521_hyb_carried ne /\ p521_hyb_carried me /\
     p521_hyb_carried le /\ p521_hyb_carried xo /\ p521_hyb_carried n1 /\
     p521_hyb_carried m1 /\ p521_hyb_carried l1 /\
     &(p521_hyb_val xe) rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi (2 * i)) /\
     (&(p521_hyb_val fq) rem &p_521,&(p521_hyb_val me) rem &p_521,
      &(p521_hyb_val ne) rem &p_521,&(p521_hyb_val fa) rem &p_521,
      &(p521_hyb_val fb) rem &p_521,&(p521_hyb_val le) rem &p_521,
      &(p521_hyb_val xo) rem &p_521,&(p521_hyb_val fl) rem &p_521) =
     p521_kp_fwd Xi Yi Zi (2 * i) /\
     p521_kp_fn (p521_kp_tstep_p (p521_kp_fwd Xi Yi Zi (2 * i))) =
     &(p521_hyb_val n1) rem &p_521 /\
     p521_kp_fm (p521_kp_tstep_p (p521_kp_fwd Xi Yi Zi (2 * i))) =
     &(p521_hyb_val m1) rem &p_521 /\
     p521_kp_fl (p521_kp_tstep_p (p521_kp_fwd Xi Yi Zi (2 * i))) =
     &(p521_hyb_val l1) rem &p_521
     ==> kpm_entok Xi Yi Zi (2 * i) xe ne me le /\
         kpm_entok Xi Yi Zi (2 * i + 1) xo n1 m1 l1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[KPM_ENTOK_ALT] THEN
  ASM_SIMP_TAC[KPM_PRE_SND; KPM_PRE_X;
               ARITH_RULE `i < 15 ==> 2 * i < 31 /\ 2 * i + 1 < 31 /\
                                      0 < 2 * i + 1 /\ (2 * i + 1) - 1 = 2 * i`] THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL KPM_FWD_2STEP)] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
     (try fst(dest_const(fst(strip_comb(rhs(concl th))))) = "p521_kp_fwd"
      with Failure _ -> false) then SUBST1_TAC(SYM th) else NO_TAC) THEN
  REWRITE_TAC[p521_kp_fn; p521_kp_fm; p521_kp_fl; p521_kp_fx]);;

let KPM_ADDR3 = prove
 (`!(sp:int64) a b c.
     word_add (word_add (word_add sp (word a)) (word b)) (word c) =
     word_add sp (word ((a + c) + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One loop body (pc + 0x1f60 .. pc + 0x2240), generic entry pointer t.     *)
(* ------------------------------------------------------------------------- *)

let kpm_fb_acts = [Ks(1,10); Kx; Kc("ss",11); Ks(12,17); Kx; Kc("rr",18); Ks(19,20); Kr 4864; Ks(21,33); Kx; Kc("rr",34); Ks(35,45); Kc("vadd",46); Ks(47,51); Kx; Kc("rr",52); Ks(53,57); Kx; Kc("ss",58); Ks(59,64); Kc("vsub",65); Ks(66,67); Kr 4704; Ks(68,77); Kr 4784; Ks(78,90); Kx; Kc("rr",91); Ks(92,102); Kc("vsub",103); Ks(104,109); Kx; Kc("ss",110); Ks(111,116); Kx; Kc("rr",117); Ks(118,119); Kr 4864; Ks(120,132); Kx; Kc("rr",133); Ks(134,144); Kc("vsub",145); Ks(146,150); Kx; Kc("rr",151); Ks(152,156); Kx; Kc("ss",157); Ks(158,163); Kc("vsub",164); Ks(165,166); Kr 4704; Ks(167,176); Kr 4784; Ks(177,189); Kx; Kc("rr",190); Ks(191,201); Kc("vsub",202)];;

let kpm_fb_goal =
 `!pc sp t q l a bb lam x mp np.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    nonoverlapping (t,720) (sp,6720) /\
    nonoverlapping (word pc,0x2d60) (t,720) /\
    p521_hyb_carried q /\ p521_hyb_carried l /\ p521_hyb_carried a /\
    p521_hyb_carried bb /\ p521_hyb_carried lam /\ p521_hyb_carried x
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x1f60) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = t /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q l /\
          read (memory :> bytes(word_add sp (word 4944),80)) s = a /\
          read (memory :> bytes(word_add sp (word 4704),80)) s = bb /\
          read (memory :> bytes(word_add sp (word 5024),80)) s = lam /\
          read (memory :> bytes(t,80)) s = x /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2240) /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add t (word 320) /\
          ?n1 m1 l1 x1 q2 n2 m2 a2 bb2 l2 x2 lam2.
            read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q2 l2 /\
            read (memory :> bytes(word_add t (word 80),80)) s = n1 /\
            read (memory :> bytes(word_add t (word 160),80)) s = m1 /\
            read (memory :> bytes(word_add t (word 240),80)) s = l1 /\
            read (memory :> bytes(word_add t (word 320),80)) s = x1 /\
            read (memory :> bytes(word_add t (word 400),80)) s = n2 /\
            read (memory :> bytes(word_add t (word 480),80)) s = m2 /\
            read (memory :> bytes(word_add t (word 560),80)) s = l2 /\
            read (memory :> bytes(word_add t (word 640),80)) s = x2 /\
            read (memory :> bytes(word_add sp (word 4864),80)) s = q2 /\
            read (memory :> bytes(word_add sp (word 4944),80)) s = a2 /\
            read (memory :> bytes(word_add sp (word 4704),80)) s = bb2 /\
            read (memory :> bytes(word_add sp (word 5024),80)) s = lam2 /\
            p521_hyb_carried n1 /\ p521_hyb_carried m1 /\ p521_hyb_carried l1 /\
            p521_hyb_carried x1 /\ p521_hyb_carried q2 /\ p521_hyb_carried n2 /\
            p521_hyb_carried m2 /\ p521_hyb_carried a2 /\ p521_hyb_carried bb2 /\
            p521_hyb_carried l2 /\ p521_hyb_carried x2 /\ p521_hyb_carried lam2 /\
            p521_kp_fn (p521_kp_tstep_p
              (&(p521_hyb_val q) rem &p_521,mp,np,&(p521_hyb_val a) rem &p_521,
               &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l) rem &p_521,
               &(p521_hyb_val x) rem &p_521,&(p521_hyb_val lam) rem &p_521)) =
            &(p521_hyb_val n1) rem &p_521 /\
            p521_kp_fm (p521_kp_tstep_p
              (&(p521_hyb_val q) rem &p_521,mp,np,&(p521_hyb_val a) rem &p_521,
               &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l) rem &p_521,
               &(p521_hyb_val x) rem &p_521,&(p521_hyb_val lam) rem &p_521)) =
            &(p521_hyb_val m1) rem &p_521 /\
            p521_kp_fl (p521_kp_tstep_p
              (&(p521_hyb_val q) rem &p_521,mp,np,&(p521_hyb_val a) rem &p_521,
               &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l) rem &p_521,
               &(p521_hyb_val x) rem &p_521,&(p521_hyb_val lam) rem &p_521)) =
            &(p521_hyb_val l1) rem &p_521 /\
            p521_kp_fx (p521_kp_tstep_p
              (&(p521_hyb_val q) rem &p_521,mp,np,&(p521_hyb_val a) rem &p_521,
               &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l) rem &p_521,
               &(p521_hyb_val x) rem &p_521,&(p521_hyb_val lam) rem &p_521)) =
            &(p521_hyb_val x1) rem &p_521 /\
            p521_kp_tstep_m (p521_kp_tstep_p
              (&(p521_hyb_val q) rem &p_521,mp,np,&(p521_hyb_val a) rem &p_521,
               &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l) rem &p_521,
               &(p521_hyb_val x) rem &p_521,&(p521_hyb_val lam) rem &p_521)) =
            (&(p521_hyb_val q2) rem &p_521,&(p521_hyb_val m2) rem &p_521,
             &(p521_hyb_val n2) rem &p_521,&(p521_hyb_val a2) rem &p_521,
             &(p521_hyb_val bb2) rem &p_521,&(p521_hyb_val l2) rem &p_521,
             &(p521_hyb_val x2) rem &p_521,&(p521_hyb_val lam2) rem &p_521))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 4704),400);
                 memory :> bytes(word_add t (word 80),640)])`;;

let KPM_FWD_BODY = prove
 (kpm_fb_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN
  KPM_ACTS_TAC kpm_fb_acts THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tstep_p] THEN
  REWRITE_TAC[p521_kp_fn; p521_kp_fm; p521_kp_fl; p521_kp_fx] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tstep_m]);;

(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

let kpm_fwd_goal =
 `!pc sp Xi Yi Zi x0 n0 m0 l0 x1 q a bb lam.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    p521_hyb_carried x0 /\ p521_hyb_carried n0 /\ p521_hyb_carried m0 /\
    p521_hyb_carried l0 /\ p521_hyb_carried x1 /\ p521_hyb_carried q /\
    p521_hyb_carried a /\ p521_hyb_carried bb /\ p521_hyb_carried lam /\
    &(p521_hyb_val x0) rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi 0) /\
    (&(p521_hyb_val q) rem &p_521,&(p521_hyb_val m0) rem &p_521,
     &(p521_hyb_val n0) rem &p_521,&(p521_hyb_val a) rem &p_521,
     &(p521_hyb_val bb) rem &p_521,&(p521_hyb_val l0) rem &p_521,
     &(p521_hyb_val x1) rem &p_521,&(p521_hyb_val lam) rem &p_521) =
    p521_kp_fwd Xi Yi Zi 0
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x1f60) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 7040) /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q l0 /\
          read (memory :> bytes(word_add sp (word 6720),80)) s = x0 /\
          read (memory :> bytes(word_add sp (word 6800),80)) s = n0 /\
          read (memory :> bytes(word_add sp (word 6880),80)) s = m0 /\
          read (memory :> bytes(word_add sp (word 6960),80)) s = l0 /\
          read (memory :> bytes(word_add sp (word 7040),80)) s = x1 /\
          read (memory :> bytes(word_add sp (word 4864),80)) s = q /\
          read (memory :> bytes(word_add sp (word 4944),80)) s = a /\
          read (memory :> bytes(word_add sp (word 4704),80)) s = bb /\
          read (memory :> bytes(word_add sp (word 5024),80)) s = lam /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2254) /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 16640) /\
          kpm_tabpre Xi Yi Zi 30 (read (memory :> bytes(word_add sp (word 6720),9600)) s) /\
          ?x30 n30 m30 l30 x31 q' a' bb' lam'.
            read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q' l30 /\
            read (memory :> bytes(word_add sp (word 16320),80)) s = x30 /\
            read (memory :> bytes(word_add sp (word 16400),80)) s = n30 /\
            read (memory :> bytes(word_add sp (word 16480),80)) s = m30 /\
            read (memory :> bytes(word_add sp (word 16560),80)) s = l30 /\
            read (memory :> bytes(word_add sp (word 16640),80)) s = x31 /\
            read (memory :> bytes(word_add sp (word 4864),80)) s = q' /\
            read (memory :> bytes(word_add sp (word 4944),80)) s = a' /\
            read (memory :> bytes(word_add sp (word 4704),80)) s = bb' /\
            read (memory :> bytes(word_add sp (word 5024),80)) s = lam' /\
            p521_hyb_carried x30 /\ p521_hyb_carried n30 /\ p521_hyb_carried m30 /\
            p521_hyb_carried l30 /\ p521_hyb_carried x31 /\ p521_hyb_carried q' /\
            p521_hyb_carried a' /\ p521_hyb_carried bb' /\ p521_hyb_carried lam' /\
            &(p521_hyb_val x30) rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi 30) /\
            (&(p521_hyb_val q') rem &p_521,&(p521_hyb_val m30) rem &p_521,
             &(p521_hyb_val n30) rem &p_521,&(p521_hyb_val a') rem &p_521,
             &(p521_hyb_val bb') rem &p_521,&(p521_hyb_val l30) rem &p_521,
             &(p521_hyb_val x31) rem &p_521,&(p521_hyb_val lam') rem &p_521) =
            p521_kp_fwd Xi Yi Zi 30)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 4704),400);
                 memory :> bytes(word_add sp (word 7120),9600)])`;;

let kpm_fwd_inv =
 `\i s. (read SP s = sp /\
         read X2 s = word_add sp (word 368) /\
         read X28 s = word_add sp (word (7040 + 640 * i)) /\
         (~read ZF s \/ i = 15) /\
         read (memory :> bytes(word_add sp (word 1024),720)) s =
         p521_kp_room (read (memory :> bytes(word_add sp (word 4864),80)) s)
                      (read (memory :> bytes(word_add sp (word (6960 + 640 * i)),80)) s) /\
         kpm_tabpre Xi Yi Zi (2 * i)
           (read (memory :> bytes(word_add sp (word 6720),640 * i)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word (6720 + 640 * i)),80)) s) /\
         &(p521_hyb_val (read (memory :> bytes(word_add sp (word (6720 + 640 * i)),80)) s))
           rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi (2 * i)) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 4864),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word (6880 + 640 * i)),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word (6800 + 640 * i)),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 4944),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 4704),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word (6960 + 640 * i)),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word (7040 + 640 * i)),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 5024),80)) s) /\
         (&(p521_hyb_val (read (memory :> bytes(word_add sp (word 4864),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word (6880 + 640 * i)),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word (6800 + 640 * i)),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 4944),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 4704),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word (6960 + 640 * i)),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word (7040 + 640 * i)),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 5024),80)) s)) rem &p_521) =
         p521_kp_fwd Xi Yi Zi (2 * i) /\
         read Q23 s = word 18446744073709551610 /\
         read Q24 s = word 1 /\
         read Q25 s = word 0 /\
         read Q26 s = word 287113247089541828547222325020554428416 /\
         read Q27 s = word 106338239662793269469134290871270768620 /\
         read Q28 s = word 340282366920938462430356939304033320902 /\
         read Q29 s = word 288230376151711743 /\
         read Q30 s = word 2658455991569831727649100423002849279 /\
         read Q31 s = word 5316911983139663473456714543563538431) /\
        (read ZF s <=> i = 15)`;;

let kpm_fwd_body_tac : tactic =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `tp:num` `read (memory :> bytes(word_add sp (word 6720),640 * i))` THEN
  GHOST_INTRO_TAC `xe:num` `read (memory :> bytes(word_add sp (word (6720 + 640 * i)),80))` THEN
  GHOST_INTRO_TAC `ne:num` `read (memory :> bytes(word_add sp (word (6800 + 640 * i)),80))` THEN
  GHOST_INTRO_TAC `me:num` `read (memory :> bytes(word_add sp (word (6880 + 640 * i)),80))` THEN
  GHOST_INTRO_TAC `le:num` `read (memory :> bytes(word_add sp (word (6960 + 640 * i)),80))` THEN
  GHOST_INTRO_TAC `xo:num` `read (memory :> bytes(word_add sp (word (7040 + 640 * i)),80))` THEN
  GHOST_INTRO_TAC `fq:num` `read (memory :> bytes(word_add sp (word 4864),80))` THEN
  GHOST_INTRO_TAC `fa:num` `read (memory :> bytes(word_add sp (word 4944),80))` THEN
  GHOST_INTRO_TAC `fb:num` `read (memory :> bytes(word_add sp (word 4704),80))` THEN
  GHOST_INTRO_TAC `fl:num` `read (memory :> bytes(word_add sp (word 5024),80))` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (ARITH_RULE `i < 15 ==> ~(i = 15)`)
                                       (ASSUME `i < 15`)]) THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word (7040 + 640 * i)):int64,720) (sp,6720) /\
                nonoverlapping (word pc,0x2d60) (word_add sp (word (7040 + 640 * i)):int64,720)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  KPM_BIGSTEP_TAC
   (SPECL [`pc:num`; `sp:int64`; `word_add sp (word (7040 + 640 * i)):int64`;
           `fq:num`; `le:num`; `fa:num`; `fb:num`; `fl:num`; `xo:num`;
           `&(p521_hyb_val me) rem &p_521`; `&(p521_hyb_val ne) rem &p_521`]
          KPM_FWD_BODY) "s1" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (2--5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[KPM_FWD_X28]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPM_FWD_ZF (ASSUME `i < 15`)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[
     ARITH_RULE `(7040 + 640 * i) + 320 = 6720 + 640 * (i + 1)`;
     ARITH_RULE `(7040 + 640 * i) + 400 = 6800 + 640 * (i + 1)`;
     ARITH_RULE `(7040 + 640 * i) + 480 = 6880 + 640 * (i + 1)`;
     ARITH_RULE `(7040 + 640 * i) + 560 = 6960 + 640 * (i + 1)`;
     ARITH_RULE `(7040 + 640 * i) + 640 = 7040 + 640 * (i + 1)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[
     ARITH_RULE `(7040 + 640 * i) + 80 = 7120 + 640 * i`;
     ARITH_RULE `(7040 + 640 * i) + 160 = 7200 + 640 * i`;
     ARITH_RULE `(7040 + 640 * i) + 240 = 7280 + 640 * i`]) THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC TAUT;
    REWRITE_TAC[ARITH_RULE `640 * (i + 1) = 640 * i + 640`; KPM_BYTES_APPEND] THEN
    ASM_REWRITE_TAC[ARITH_RULE `8 * 640 * i = 5120 * i`] THEN
    MATCH_MP_TAC KPM_TABPRE_EXTEND THEN
    CONJ_TAC THENL
     [EXPAND_TAC "tp" THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `5120 * i = 8 * 640 * i`;
                  READ_BYTES_BOUND];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[KPM_SLOT_READ; ARITH] THEN REWRITE_TAC[KPM_ADDR3] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `i:num`; `xe:num`; `ne:num`;
                  `me:num`; `le:num`; `xo:num`; `n1:num`; `m1:num`; `l1:num`;
                  `fq:num`; `fa:num`; `fb:num`; `fl:num`] KPM_FWD_ENTOK) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[KPM_PRE_X; ARITH_RULE `i < 15 ==> 0 < 2 * (i + 1) /\ 2 * (i + 1) < 31`;
                 ARITH_RULE `2 * (i + 1) - 1 = 2 * i + 1`] THEN
    REWRITE_TAC[KPM_FWD_2STEP] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[KPM_FWD_2STEP] THEN ASM_REWRITE_TAC[]];;

let kpm_fwd_exit_tac : tactic =
  CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV))) THEN
  GHOST_INTRO_TAC `x30:num` `read (memory :> bytes(word_add sp (word 16320),80))` THEN
  GHOST_INTRO_TAC `n30:num` `read (memory :> bytes(word_add sp (word 16400),80))` THEN
  GHOST_INTRO_TAC `m30:num` `read (memory :> bytes(word_add sp (word 16480),80))` THEN
  GHOST_INTRO_TAC `l30:num` `read (memory :> bytes(word_add sp (word 16560),80))` THEN
  GHOST_INTRO_TAC `x31:num` `read (memory :> bytes(word_add sp (word 16640),80))` THEN
  GHOST_INTRO_TAC `q':num` `read (memory :> bytes(word_add sp (word 4864),80))` THEN
  GHOST_INTRO_TAC `a':num` `read (memory :> bytes(word_add sp (word 4944),80))` THEN
  GHOST_INTRO_TAC `bb':num` `read (memory :> bytes(word_add sp (word 4704),80))` THEN
  GHOST_INTRO_TAC `lam':num` `read (memory :> bytes(word_add sp (word 5024),80))` THEN
  GHOST_INTRO_TAC `tp:num` `read (memory :> bytes(word_add sp (word 6720),9600))` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[];;

let KPM_FWD_LOOP = prove
 (kpm_fwd_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `15` `pc + 0x1f60` `pc + 0x2250` kpm_fwd_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[kpm_tabpre; LT];
    kpm_fwd_body_tac;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(i = 15)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    kpm_fwd_exit_tac]);;

(* ========================================================================= *)
(* The table middle and the backward loop (pc + 0x2254 .. 0x235c). The       *)
(* middle (2 leaf calls) gives n of entry 31 (p521_kp_tmid); then 32         *)
(* backward steps p521_kp_tback from entry 31 down to entry 0 rescale the x  *)
(* and n slots: afterwards entry j is p521_kp_ent 31 Xi Yi Zi j.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The middle.                                                               *)
(* ------------------------------------------------------------------------- *)

let KPM_CARRIED_8 = prove
 (`p521_hyb_carried 8`,
  REWRITE_TAC[KPM_CARRIED_EXPAND; bigdigit] THEN CONV_TAC NUM_REDUCE_CONV);;

let KPM_VAL_8 = prove
 (`p521_hyb_val 8 = 1`,
  REWRITE_TAC[KPM_VAL_EXPAND; bigdigit] THEN CONV_TAC NUM_REDUCE_CONV);;

let kpm_tmid_acts = [Ks(1,13); Kx; Kc("rr",14); Ks(15,16); Kr 4864; Ks(17,29); Kx; Kc("rr",30); Ks(31,33)];;

let kpm_tmid_goal =
 `!pc sp q l a lam mp np bb x.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    p521_hyb_carried q /\ p521_hyb_carried l /\ p521_hyb_carried a /\
    p521_hyb_carried lam
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x2254) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 16640) /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room q l /\
          read (memory :> bytes(word_add sp (word 4944),80)) s = a /\
          read (memory :> bytes(word_add sp (word 5024),80)) s = lam /\
          read (memory :> bytes(word_add sp (word 5104),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 16800),80)) s = 8 /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x22d0) /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 16640) /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room 8 8 /\
          ?q2 n31.
            read (memory :> bytes(word_add sp (word 4864),80)) s = q2 /\
            read (memory :> bytes(word_add sp (word 16720),80)) s = n31 /\
            p521_hyb_carried q2 /\ p521_hyb_carried n31 /\
            p521_kp_tmid (&(p521_hyb_val q) rem &p_521,mp,np,
                          &(p521_hyb_val a) rem &p_521,bb,
                          &(p521_hyb_val l) rem &p_521,x,
                          &(p521_hyb_val lam) rem &p_521) =
            &(p521_hyb_val n31) rem &p_521)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 4864),80);
                 memory :> bytes(word_add sp (word 16720),80)])`;;

let KPM_TMID = prove
 (kpm_tmid_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN
  KPM_ACTS_TAC kpm_tmid_acts THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tmid]);;

(* ------------------------------------------------------------------------- *)
(* One backward step (pc + 0x22d0 .. pc + 0x2348), generic entry pointer t. *)
(* ------------------------------------------------------------------------- *)

let kpm_bb_acts = [Ks(1,11); Kx; Kc("rr",12); Ks(13,20); Kx; Kc("rrt",21); Ks(22,27); Kx; Kc("rr",28); Ks(29,33); Kx; Kc("rr",34)];;

let kpm_bb_goal =
 `!pc sp t m2p me m3p le xe ne mprev.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    nonoverlapping (t,160) (sp,6720) /\
    nonoverlapping (word_sub t (word 160),80) (sp,5344) /\
    nonoverlapping (word_sub t (word 160),80) (t,160) /\
    nonoverlapping (word pc,0x2d60) (t,160) /\
    p521_hyb_carried m2p /\ p521_hyb_carried me /\
    p521_hyb_carried m3p /\ p521_hyb_carried le /\
    p521_hyb_carried xe /\ p521_hyb_carried ne
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x22d0) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = t /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room m2p me /\
          read (memory :> bytes(word_add sp (word 5184),80)) s = m3p /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(t,80)) s = xe /\
          read (memory :> bytes(word_add t (word 80),80)) s = ne /\
          read (memory :> bytes(word_add t (word 240),80)) s = le /\
          read (memory :> bytes(word_sub t (word 160),80)) s = mprev /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2348) /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = t /\
          ?m2 m3 m3x2 x1 n1.
            read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room m2 mprev /\
            read (memory :> bytes(word_add sp (word 5104),80)) s = m2 /\
            read (memory :> bytes(word_add sp (word 5184),80)) s = m3 /\
            read (memory :> bytes(word_add sp (word 5264),80)) s = m3x2 /\
            read (memory :> bytes(t,80)) s = x1 /\
            read (memory :> bytes(word_add t (word 80),80)) s = n1 /\
            p521_hyb_carried m2 /\ p521_hyb_carried m3 /\ p521_hyb_carried m3x2 /\
            p521_hyb_carried x1 /\ p521_hyb_carried n1 /\
            p521_kp_tback (&(p521_hyb_val m2p) rem &p_521,&(p521_hyb_val m3p) rem &p_521)
                          (&(p521_hyb_val xe) rem &p_521,&(p521_hyb_val ne) rem &p_521,
                           &(p521_hyb_val me) rem &p_521,&(p521_hyb_val le) rem &p_521) =
            ((&(p521_hyb_val m2) rem &p_521,&(p521_hyb_val m3) rem &p_521),
             (&(p521_hyb_val x1) rem &p_521,&(p521_hyb_val n1) rem &p_521)))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 5104),240);
                 memory :> bytes(t,160)])`;;

let KPM_BWD_BODY = prove
 (kpm_bb_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN
  KPM_ACTS_TAC kpm_bb_acts THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tback]);;

let kpm_tabfin = new_definition
 `kpm_tabfin Xi Yi Zi i tp <=>
    !j. i <= j /\ j < 32
        ==> p521_hyb_carried (kpm_slot tp (4 * (j - i))) /\
            p521_hyb_carried (kpm_slot tp (4 * (j - i) + 1)) /\
            &(p521_hyb_val (kpm_slot tp (4 * (j - i)))) rem &p_521 =
            FST(p521_kp_ent 31 Xi Yi Zi j) /\
            &(p521_hyb_val (kpm_slot tp (4 * (j - i) + 1))) rem &p_521 =
            SND(p521_kp_ent 31 Xi Yi Zi j)`;;

let KPM_ADDR2 = prove
 (`!(sp:int64) a b. word_add (word_add sp (word a)) (word b) = word_add sp (word (a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let KPM_BWD_TM160 = prove
 (`!(sp:int64) i. word_sub (word_add sp (word (6720 + 320 * i))) (word 160) =
                  word_add sp (word (6560 + 320 * i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `6720 + 320 * i = (6560 + 320 * i) + 160`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPM_BWD_X28 = prove
 (`!(sp:int64) i. word_sub (word_add sp (word (6720 + 320 * i))) (word 320) =
                  word_add sp (word (6400 + 320 * i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `6720 + 320 * i = (6400 + 320 * i) + 320`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPM_BWD_ZF = prove
 (`!(sp:int64) i. i < 32
     ==> (val(word_sub (word_add sp (word (6400 + 320 * i)))
                       (word_add sp (word 6400))) = 0 <=> i = 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add sp a) (word_add sp b):int64 = word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SUBGOAL_THEN `6400 + 320 * i < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; ARITH_RULE `6400 < 2 EXP 64`] THEN
  ARITH_TAC);;

let KPM_BWD_STEP = prove
 (`!Xi Yi Zi i M2p M3p x n m l M2 M3 x1 n1.
     i < 32 /\
     (M2p,M3p) = p521_kp_bwd 31 Xi Yi Zi (31 - i) /\
     (x,n,m,l) = p521_kp_pre 31 Xi Yi Zi i /\
     p521_kp_tback (M2p,M3p) (x,n,m,l) = ((M2,M3),(x1,n1))
     ==> (M2,M3) = p521_kp_bwd 31 Xi Yi Zi (32 - i) /\
         x1 = FST(p521_kp_ent 31 Xi Yi Zi i) /\
         n1 = SND(p521_kp_ent 31 Xi Yi Zi i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `32 - i = SUC(31 - i) /\ 31 - (31 - i) = i` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[p521_kp_bwd; p521_kp_ent] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
     (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "p521_kp_tback"
      with Failure _ -> false) then MP_TAC th else NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_pair(lhs(concl th))
                       then SUBST1_TAC(SYM th) else NO_TAC)) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let KPM_SLOT_HI0 = prove
 (`!tp w k. tp < 2 EXP (640 * k)
            ==> kpm_slot (tp + 2 EXP (640 * k) * w) k = kpm_slot w 0`,
  MESON_TAC[KPM_SLOT_HI; ADD_CLAUSES]);;

let KPM_TABPRE_SPLIT1 = prove
 (`!Xi Yi Zi i lo w.
     lo < 2 EXP (2560 * i) /\
     kpm_tabpre Xi Yi Zi (i + 1) (lo + 2 EXP (2560 * i) * w)
     ==> kpm_tabpre Xi Yi Zi i lo /\
         kpm_entok Xi Yi Zi i (kpm_slot w 0) (kpm_slot w 1)
                   (kpm_slot w 2) (kpm_slot w 3)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `2560 * i = 640 * (4 * i)`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[kpm_tabpre]) THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[kpm_tabpre] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `j < i ==> j < i + 1`; KPM_SLOT_LO; ARITH_RULE
     `j < i ==> 4 * j < 4 * i /\ 4 * j + 1 < 4 * i /\
                4 * j + 2 < 4 * i /\ 4 * j + 3 < 4 * i`];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ARITH_RULE `i < i + 1`] THEN
    ASM_SIMP_TAC[KPM_SLOT_HI; KPM_SLOT_HI0]]);;

let KPM_TABFIN_EXTEND1 = prove
 (`!Xi Yi Zi i w up.
     w < 2 EXP 2560 /\ kpm_tabfin Xi Yi Zi (i + 1) up /\
     p521_hyb_carried (kpm_slot w 0) /\ p521_hyb_carried (kpm_slot w 1) /\
     &(p521_hyb_val (kpm_slot w 0)) rem &p_521 = FST(p521_kp_ent 31 Xi Yi Zi i) /\
     &(p521_hyb_val (kpm_slot w 1)) rem &p_521 = SND(p521_kp_ent 31 Xi Yi Zi i)
     ==> kpm_tabfin Xi Yi Zi i (w + 2 EXP 2560 * up)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2560 = 640 * 4`] THEN STRIP_TAC THEN
  REWRITE_TAC[kpm_tabfin] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[SUB_REFL; MULT_CLAUSES; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[KPM_SLOT_LO; ARITH_RULE `0 < 4 /\ 1 < 4`];
    SUBGOAL_THEN `4 * (j - i) = 4 + 4 * (j - (i + 1))` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[KPM_SLOT_HI; GSYM ADD_ASSOC] THEN
    UNDISCH_TAC `kpm_tabfin Xi Yi Zi (i + 1) up` THEN REWRITE_TAC[kpm_tabfin] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; SIMP_TAC[]]]);;

let KPM_TABFIN_32 = prove
 (`!Xi Yi Zi tp. kpm_tabfin Xi Yi Zi 32 tp`,
  REWRITE_TAC[kpm_tabfin] THEN ARITH_TAC);;

let KPM_ONE_REM = prove
 (`&1 rem &p_521 = &1`,
  REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The backward loop: ENSURES_WHILE_PDOWN, i = the number of entries still  *)
(* to be rescaled; entries below i are as before (kpm_tabpre), entries from *)
(* i on are final (kpm_tabfin).                                              *)
(* ------------------------------------------------------------------------- *)

let kpm_bwd_goal =
 `!pc sp Xi Yi Zi.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x22d0) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read X28 s = word_add sp (word 16640) /\
          read ZF s = F /\
          read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
          read (memory :> bytes(word_add sp (word 1024),720)) s = p521_kp_room 8 8 /\
          read (memory :> bytes(word_add sp (word 5104),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 5184),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 16800),80)) s = 8 /\
          kpm_tabpre Xi Yi Zi 32
            (read (memory :> bytes(word_add sp (word 6720),10240)) s) /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x235c) /\
          read X2 s = word_add sp (word 368) /\
          kpm_tabfin Xi Yi Zi 0
            (read (memory :> bytes(word_add sp (word 6720),10240)) s) /\
          ?m2 m3.
            read (memory :> bytes(word_add sp (word 5104),80)) s = m2 /\
            read (memory :> bytes(word_add sp (word 5184),80)) s = m3 /\
            p521_hyb_carried m2 /\ p521_hyb_carried m3 /\
            (&(p521_hyb_val m2) rem &p_521,&(p521_hyb_val m3) rem &p_521) =
            p521_kp_bwd 31 Xi Yi Zi 32)
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 5104),240);
                 memory :> bytes(word_add sp (word 6720),10240)])`;;

let kpm_bwd_inv =
 `\i s. (read SP s = sp /\
         read X2 s = word_add sp (word 368) /\
         read X28 s = word_add sp (word (6400 + 320 * i)) /\
         (~read ZF s \/ i = 0) /\
         read (memory :> bytes(word_add sp (word 816),80)) s = 0 /\
         read (memory :> bytes(word_add sp (word 1024),720)) s =
         p521_kp_room (read (memory :> bytes(word_add sp (word 5104),80)) s)
                      (read (memory :> bytes(word_add sp (word (6560 + 320 * i)),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 5104),80)) s) /\
         p521_hyb_carried (read (memory :> bytes(word_add sp (word 5184),80)) s) /\
         (&(p521_hyb_val (read (memory :> bytes(word_add sp (word 5104),80)) s)) rem &p_521,
          &(p521_hyb_val (read (memory :> bytes(word_add sp (word 5184),80)) s)) rem &p_521) =
         p521_kp_bwd 31 Xi Yi Zi (32 - i) /\
         kpm_tabpre Xi Yi Zi i
           (read (memory :> bytes(word_add sp (word 6720),320 * i)) s) /\
         kpm_tabfin Xi Yi Zi i
           (read (memory :> bytes(word_add sp (word (6720 + 320 * i)),320 * (32 - i))) s) /\
         read Q23 s = word 18446744073709551610 /\
         read Q24 s = word 1 /\
         read Q25 s = word 0 /\
         read Q26 s = word 287113247089541828547222325020554428416 /\
         read Q27 s = word 106338239662793269469134290871270768620 /\
         read Q28 s = word 340282366920938462430356939304033320902 /\
         read Q29 s = word 288230376151711743 /\
         read Q30 s = word 2658455991569831727649100423002849279 /\
         read Q31 s = word 5316911983139663473456714543563538431) /\
        (read ZF s <=> i = 0)`;;

let kpm_bwd_arith =
  [ARITH_RULE `(6720 + 320 * i) + 0 = 6720 + 320 * i`;
   ARITH_RULE `(6720 + 320 * i) + 80 = 6800 + 320 * i`;
   ARITH_RULE `(6720 + 320 * i) + 160 = 6880 + 320 * i`;
   ARITH_RULE `(6720 + 320 * i) + 240 = 6960 + 320 * i`;
   ARITH_RULE `(6720 + 320 * i) + 320 = 7040 + 320 * i`];;

let kpm_bwd_body_tac : tactic =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(REWRITE_CONV[
     ARITH_RULE `6400 + 320 * (i + 1) = 6720 + 320 * i`;
     ARITH_RULE `6560 + 320 * (i + 1) = 6880 + 320 * i`;
     ARITH_RULE `6720 + 320 * (i + 1) = 7040 + 320 * i`;
     ARITH_RULE `32 - (i + 1) = 31 - i`;
     ARITH_RULE `~(i + 1 = 0)`])))) THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(word_add sp (word 6720),320 * i))` THEN
  GHOST_INTRO_TAC `xe:num` `read (memory :> bytes(word_add sp (word (6720 + 320 * i)),80))` THEN
  GHOST_INTRO_TAC `ne:num` `read (memory :> bytes(word_add sp (word (6800 + 320 * i)),80))` THEN
  GHOST_INTRO_TAC `me:num` `read (memory :> bytes(word_add sp (word (6880 + 320 * i)),80))` THEN
  GHOST_INTRO_TAC `le:num` `read (memory :> bytes(word_add sp (word (6960 + 320 * i)),80))` THEN
  GHOST_INTRO_TAC `up:num` `read (memory :> bytes(word_add sp (word (7040 + 320 * i)),320 * (31 - i)))` THEN
  GHOST_INTRO_TAC `m2p:num` `read (memory :> bytes(word_add sp (word 5104),80))` THEN
  GHOST_INTRO_TAC `m3p:num` `read (memory :> bytes(word_add sp (word 5184),80))` THEN
  GHOST_INTRO_TAC `mprev:num` `read (memory :> bytes(word_add sp (word (6560 + 320 * i)),80))` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `kpm_tabpre Xi Yi Zi i lo /\ kpm_entok Xi Yi Zi i xe ne me le` MP_TAC THENL
   [UNDISCH_TAC `kpm_tabpre Xi Yi Zi (i + 1)
       (read (memory :> bytes(word_add sp (word 6720),320 * (i + 1))) s0)` THEN
    REWRITE_TAC[ARITH_RULE `320 * (i + 1) = 320 * i + 320`; KPM_BYTES_APPEND; KPM_ADDR2] THEN
    ASM_REWRITE_TAC[ARITH_RULE `8 * 320 * i = 2560 * i`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `i:num`; `lo:num`;
                  `read (memory :> bytes(word_add sp (word (6720 + 320 * i)),320)) s0`]
           KPM_TABPRE_SPLIT1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "lo" THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `2560 * i = 8 * 320 * i`;
                  READ_BYTES_BOUND];
      ALL_TAC] THEN
    SIMP_TAC[KPM_SLOT_READ; ARITH] THEN REWRITE_TAC[KPM_ADDR2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC kpm_bwd_arith THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[KPM_ENTOK_ALT] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add sp (word (6720 + 320 * i)):int64,160) (sp,6720) /\
    nonoverlapping (word_add sp (word (6560 + 320 * i)):int64,80) (sp,5344) /\
    nonoverlapping (word_add sp (word (6560 + 320 * i)):int64,80)
                   (word_add sp (word (6720 + 320 * i)),160) /\
    nonoverlapping (word pc,0x2d60) (word_add sp (word (6720 + 320 * i)):int64,160)`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  KPM_BIGSTEP_TAC
   (REWRITE_RULE(KPM_BWD_TM160 :: KPM_ADDR2 :: kpm_bwd_arith)
     (SPECL [`pc:num`; `sp:int64`; `word_add sp (word (6720 + 320 * i)):int64`;
             `m2p:num`; `me:num`; `m3p:num`; `le:num`; `xe:num`; `ne:num`; `mprev:num`]
            KPM_BWD_BODY)) "s1" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (2--5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[KPM_BWD_X28]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPM_BWD_ZF (ASSUME `i < 32`)]) THEN
  SUBGOAL_THEN `(&(p521_hyb_val xe) rem &p_521,&(p521_hyb_val ne) rem &p_521,
                 &(p521_hyb_val me) rem &p_521,&(p521_hyb_val le) rem &p_521) =
                p521_kp_pre 31 Xi Yi Zi i` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[KPM_PAIR_EQ_SPLIT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `i:num`;
                `&(p521_hyb_val m2p) rem &p_521`; `&(p521_hyb_val m3p) rem &p_521`;
                `&(p521_hyb_val xe) rem &p_521`; `&(p521_hyb_val ne) rem &p_521`;
                `&(p521_hyb_val me) rem &p_521`; `&(p521_hyb_val le) rem &p_521`;
                `&(p521_hyb_val m2) rem &p_521`; `&(p521_hyb_val m3) rem &p_521`;
                `&(p521_hyb_val x1) rem &p_521`; `&(p521_hyb_val n1) rem &p_521`]
               KPM_BWD_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC TAUT; ALL_TAC] THEN
  SUBGOAL_THEN `320 * (32 - i) = 320 + 320 * (31 - i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[KPM_BYTES_APPEND; KPM_ADDR2] THEN REWRITE_TAC kpm_bwd_arith THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 320 = 2560`] THEN
  MATCH_MP_TAC KPM_TABFIN_EXTEND1 THEN
  CONJ_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `2560 = 8 * 320`; READ_BYTES_BOUND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[KPM_SLOT_READ; ARITH] THEN REWRITE_TAC[KPM_ADDR2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC kpm_bwd_arith THEN ASM_REWRITE_TAC[];;

let kpm_bwd_exit_tac : tactic =
  CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV))) THEN
  GHOST_INTRO_TAC `m2:num` `read (memory :> bytes(word_add sp (word 5104),80))` THEN
  GHOST_INTRO_TAC `m3:num` `read (memory :> bytes(word_add sp (word 5184),80))` THEN
  GHOST_INTRO_TAC `tab:num` `read (memory :> bytes(word_add sp (word 6720),10240))` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[];;

let KPM_BWD_LOOP = prove
 (kpm_bwd_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PDOWN_TAC `32` `pc + 0x22d0` `pc + 0x2358` kpm_bwd_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[KPM_CARRIED_8; KPM_VAL_8; KPM_ONE_REM; p521_kp_bwd; KPM_TABFIN_32];
    kpm_bwd_body_tac;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    kpm_bwd_exit_tac]);;

(* ========================================================================= *)
(* After the table (pc + 0x235c .. pc + 0x2580): the lookup of digit 0, a    *)
(* junk leaf finish, then p521_kp_tpost: the start state (tx,tn,1,U,V,f) at  *)
(* sp + 1744.. and the scales at sp + 5744/5824/6064, and the window loop's  *)
(* pointers and counter at sp + 736/744/752.                                 *)
(* ========================================================================= *)

let KPM_RFORM_BOUND = prove
 (`!q a s. read (memory :> bytes(q,80)) s = a ==> a < 2 EXP 640`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `640 = 8 * 80`; READ_BYTES_BOUND]);;

let KPM_RFORM_OF64 = prove
 (`!p a s. a < 2 EXP 640 /\
           read (memory :> bytes64 p) s = word(bigdigit a 0) /\
           read (memory :> bytes64 (word_add p (word 8))) s = word(bigdigit a 1) /\
           read (memory :> bytes64 (word_add p (word 16))) s = word(bigdigit a 2) /\
           read (memory :> bytes64 (word_add p (word 24))) s = word(bigdigit a 3) /\
           read (memory :> bytes64 (word_add p (word 32))) s = word(bigdigit a 4) /\
           read (memory :> bytes64 (word_add p (word 40))) s = word(bigdigit a 5) /\
           read (memory :> bytes64 (word_add p (word 48))) s = word(bigdigit a 6) /\
           read (memory :> bytes64 (word_add p (word 56))) s = word(bigdigit a 7) /\
           read (memory :> bytes64 (word_add p (word 64))) s = word(bigdigit a 8) /\
           read (memory :> bytes64 (word_add p (word 72))) s = word(bigdigit a 9)
           ==> read (memory :> bytes(p,80)) s = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD_BIGDIGIT] THEN
  MP_TAC(SPECL [`a:num`; `10`] BIGDIGITSUM_WORKS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `64 * 10 = 640`] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let KPM_SRC64_TAC src : tactic = fun (asl,w) ->
  let comp = kpm_bytes_comp (kpm_spoff src) 80 in
  let srcth = find (fun th -> let c = concl th in
                      is_eq c && kpm_is_read_comp comp (lhs c)) (map snd asl) in
  STRIP_ASSUME_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
      (MATCH_MP KPM_RFORM_BYTES64 srcth)) (asl,w);;

let KPM_COPY_TAC src dst : tactic = fun (asl,w) ->
  let comp = kpm_bytes_comp (kpm_spoff src) 80 in
  let srcth = find (fun th -> let c = concl th in
                      is_eq c && kpm_is_read_comp comp (lhs c)) (map snd asl) in
  let s = rand(lhs(concl srcth)) and a = rhs(concl srcth) in
  let bth = MATCH_MP KPM_RFORM_BOUND srcth in
  let th = SPECL [kpm_spoff dst; a; s] KPM_RFORM_OF64 in
  (MP_TAC th THEN ANTS_TAC THENL
    [CONJ_TAC THENL [ACCEPT_TAC bth; ALL_TAC] THEN
     CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
     ASM_REWRITE_TAC[];
     DISCH_TAC]) (asl,w);;

let KPM_TABHYP0_TAC : tactic =
  MP_TAC(SPECL [`sc:num`; `0`] P521_KP_IDX_RANGE) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                  can (find_term ((=) `kpm_tabn tab`)) (concl th) &&
                  not(can (find_term (fun t -> match t with
                        Comb(Comb(Const("read",_),_),Var(_,ty)) -> ty = `:armstate`
                      | _ -> false)) (concl th))
               then MP_TAC(SPEC `p521_kp_idx sc 0` th) else NO_TAC) THEN
  MESON_TAC[];;

let kpm_tpost_acts1 = [Ks(11,22); Kx; Kc("rrj",23); Ks(24,29); Kx; Kc("rr",30); Ks(31,37); Kx; Kc("rr",38); Ks(39,45); Kx; Kc("rr",46); Ks(47,52); Kc("uv0",53); Ks(54,58); Kc("v24",59); Ks(60,64); Kx; Kc("rr",65); Ks(66,71); Kx; Kc("rr",72)];;
let kpm_tpost_acts2 = [Ks(109,117); Kx; Kc("ss",118); Ks(119,123); Kc("v24",124); Ks(125,148)];;

let kpm_tpost_goal =
 `!pc sp Xi Yi Zi sc dig tab z2 e4 y2y zi m2 m3.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    (!j. j < 32
         ==> p521_hyb_carried (kpm_tabx tab j) /\
             p521_hyb_carried (kpm_tabn tab j) /\
             &(p521_hyb_val (kpm_tabx tab j)) rem &p_521 =
             FST(p521_kp_ent 31 Xi Yi Zi j) /\
             &(p521_hyb_val (kpm_tabn tab j)) rem &p_521 =
             SND(p521_kp_ent 31 Xi Yi Zi j)) /\
    (!w. w < 87
         ==> (dig DIV 2 EXP (16 * w)) MOD 256 = p521_kp_idx sc w /\
             (dig DIV 2 EXP (16 * w + 8)) MOD 256 =
             (if p521_kp_neg sc w then 1 else 0)) /\
    p521_hyb_carried z2 /\ p521_hyb_carried e4 /\ p521_hyb_carried y2y /\
    p521_hyb_carried zi /\ p521_hyb_carried m2 /\ p521_hyb_carried m3
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x235c) /\
          read SP s = sp /\
          read X2 s = word_add sp (word 368) /\
          read (memory :> bytes(word_add sp (word 6544),174)) s = dig /\
          read (memory :> bytes(word_add sp (word 6720),10240)) s = tab /\
          read (memory :> bytes(word_add sp (word 3824),80)) s = 8 /\
          read (memory :> bytes(word_add sp (word 4064),80)) s = zi /\
          read (memory :> bytes(word_add sp (word 4144),80)) s = z2 /\
          read (memory :> bytes(word_add sp (word 4544),80)) s = e4 /\
          read (memory :> bytes(word_add sp (word 5504),80)) s = y2y /\
          read (memory :> bytes(word_add sp (word 5104),80)) s = m2 /\
          read (memory :> bytes(word_add sp (word 5184),80)) s = m3 /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 287113247089541828547222325020554428416 /\
          read Q27 s = word 106338239662793269469134290871270768620 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = word(pc + 0x2580) /\
          read X2 s = word_add sp (word 1392) /\
          read (memory :> bytes64 (word_add sp (word 736))) s =
            word_add sp (word 6720) /\
          read (memory :> bytes64 (word_add sp (word 744))) s =
            word_add sp (word 6546) /\
          read (memory :> bytes64 (word_add sp (word 752))) s = word 86 /\
          ?x n z u v f f2 f4 f4c.
            read (memory :> bytes(sp,720)) s = p521_kp_room n n /\
            read (memory :> bytes(word_add sp (word 1744),80)) s = x /\
            read (memory :> bytes(word_add sp (word 1824),80)) s = f /\
            read (memory :> bytes(word_add sp (word 1904),80)) s = n /\
            read (memory :> bytes(word_add sp (word 1984),80)) s = z /\
            read (memory :> bytes(word_add sp (word 2064),80)) s = u /\
            read (memory :> bytes(word_add sp (word 2144),80)) s = v /\
            read (memory :> bytes(word_add sp (word 5744),80)) s = f2 /\
            read (memory :> bytes(word_add sp (word 5824),80)) s = f4 /\
            read (memory :> bytes(word_add sp (word 6064),80)) s = f4c /\
            p521_hyb_carried x /\ p521_hyb_carried n /\ p521_hyb_carried z /\
            p521_hyb_carried u /\ p521_hyb_carried v /\ p521_hyb_carried f /\
            p521_hyb_carried f2 /\ p521_hyb_carried f4 /\ p521_hyb_carried f4c /\
            p521_kp_tpost (&(p521_hyb_val z2) rem &p_521,&(p521_hyb_val e4) rem &p_521,
                           &(p521_hyb_val y2y) rem &p_521)
                          (&(p521_hyb_val zi))
                          (&(p521_hyb_val m2) rem &p_521,&(p521_hyb_val m3) rem &p_521)
                          (p521_kp_lk Xi Yi Zi sc 0) =
            ((&(p521_hyb_val x) rem &p_521,&(p521_hyb_val n) rem &p_521,
              &(p521_hyb_val z) rem &p_521,&(p521_hyb_val u) rem &p_521,
              &(p521_hyb_val v) rem &p_521,&(p521_hyb_val f) rem &p_521),
             (&(p521_hyb_val f2) rem &p_521,&(p521_hyb_val f4) rem &p_521,
              &(p521_hyb_val f4c) rem &p_521)))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,720);
                 memory :> bytes(word_add sp (word 736),24);
                 memory :> bytes(word_add sp (word 896),80);
                 memory :> bytes(word_add sp (word 1024),720);
                 memory :> bytes(word_add sp (word 1744),480);
                 memory :> bytes(word_add sp (word 3664),160);
                 memory :> bytes(word_add sp (word 5344),160);
                 memory :> bytes(word_add sp (word 5664),560)])`;;

let KPM_TPOST = prove
 (kpm_tpost_goal,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUME_TAC KPM_CARRIED_0 THEN ASSUME_TAC KPM_VAL_0 THEN ASSUME_TAC KPM_CARRIED_8 THEN
  MP_TAC(SPECL [`word_add sp (word 6544):int64`; `dig:num`; `s0:armstate`;
                `sc:num`; `0`] KPM_DIG_FACTS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 87`] THEN
  CONV_TAC(LAND_CONV(NUM_REDUCE_CONV THENC
                     ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KPM_TABLE_SLICES o
    check (fun th -> is_eq(concl th) &&
                     kpm_is_read_comp (kpm_bytes_comp (kpm_spoff 6720) 10240)
                                      (lhs(concl th)))) THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--9) THEN
  FIRST_ASSUM(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> t = `s9:armstate`)) (concl th))) THEN
  KPM_CALL_TAC "lk" 10 THENL
   [REWRITE_TAC[KPM_DIGIT_VALS2; P521_KP_IDX_RANGE; KPM_BIT_LT2] THEN
    KPM_TABHYP0_TAC;
    ALL_TAC] THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[KPM_DIGIT_VALS2]) THEN
  SUBGOAL_THEN `p521_hyb_carried (kpm_tabx tab (p521_kp_idx sc 0))`
  ASSUME_TAC THENL [KPM_TABHYP0_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p521_kp_lk Xi Yi Zi sc 0 =
    (&(p521_hyb_val (kpm_tabx tab (p521_kp_idx sc 0))) rem &p_521,
     &(p521_hyb_val n) rem &p_521)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KPM_LK_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  KPM_ACTS_TAC kpm_tpost_acts1 THEN
  MAP_EVERY KPM_SRC64_TAC [3664; 3744; 3824] THEN
  KPM_ACTS_TAC [Ks(73,108)] THEN
  KPM_COPY_TAC 3664 1744 THEN KPM_COPY_TAC 3744 1904 THEN KPM_COPY_TAC 3824 1984 THEN
  KPM_ACTS_TAC kpm_tpost_acts2 THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN KPM_EXISTS_TAC THEN ASM_REWRITE_TAC[] THEN
  KPM_CHAIN_SUB_TAC [p521_kp_tpost] THEN REWRITE_TAC[KPM_VAL_8; KPM_ONE_REM]);;

(* ========================================================================= *)
(* The input conversion (pc + 0x17fc .. pc + 0x1954): the result pointer to  *)
(* sp + 720, and each input coordinate (9 words, ANY values) to an R-form at *)
(* sp + 3904 / 3984 / 4064 by extr / ubfiz: limb k = bits 58 k .. 58 k + 57, *)
(* limb 8 = bits 464 .. 520. The R-form is carried and its value is the      *)
(* coordinate mod 2^521. (The VT kP of                                       *)
(* arm/proofs/p521_jscalarmuldouble_VARIABLE_TIME_alt.ml has the same        *)
(* conversion code.)                                                         *)
(* ========================================================================= *)

let KPM_CONV_VAL0 = prove
 (`!x:int64. val(word_shl (word_subword x (0,58):int64) 3) =
             8 * (val x MOD 2 EXP 58)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_SUBWORD; DIMINDEX_64] THEN
  REWRITE_TAC[EXP; DIV_1; ARITH_RULE `MIN 58 64 = 58`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 58`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let KPM_CONV_VALJ = prove
 (`!(h:int64) (l:int64) s b.
     b <= 61
     ==> val(word_shl (word_subword (word_subword (word_join h l:int128) (s,64):int64)
                                    (0,b):int64) 3) =
         8 * (((2 EXP 64 * val h + val l) DIV 2 EXP s) MOD 2 EXP b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_join (h:int64) (l:int64):int128) = 2 EXP 64 * val h + val l`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `l:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_SUBWORD; DIMINDEX_64] THEN
  REWRITE_TAC[EXP; DIV_1; MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `b <= 61 ==> MIN b 64 = b /\ MIN 64 b = b`;
               ARITH_RULE `MIN 64 64 = 64`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`] THEN MATCH_MP_TAC MOD_LT THEN
  TRANS_TAC LTE_TRANS `8 * 2 EXP b` THEN CONJ_TAC THENL
   [REWRITE_TAC[LT_MULT_LCANCEL; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    REWRITE_TAC[ARITH_RULE `8 = 2 EXP 3`; GSYM EXP_ADD; LE_EXP] THEN
    ASM_ARITH_TAC]);;

let KPM_DIGIT_PAIR = prove
 (`!l h r s b.
     s + b <= 128
     ==> ((l + 2 EXP 64 * (h + 2 EXP 64 * r)) DIV 2 EXP s) MOD 2 EXP b =
         ((2 EXP 64 * h + l) DIV 2 EXP s) MOD 2 EXP b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD; GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `2 EXP 128 = 2 EXP (128 - (s + b)) * 2 EXP (s + b)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `l + 2 EXP 64 * (h + 2 EXP 64 * r) =
    (2 EXP (128 - (s + b)) * r) * 2 EXP (s + b) + (2 EXP 64 * h + l)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM MULT_ASSOC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `x * y * z = x * z * y`] THEN
    REWRITE_TAC[MULT_ASSOC; GSYM(ASSUME `2 EXP 128 = 2 EXP (128 - (s + b)) * 2 EXP (s + b)`)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP 64 * 2 EXP 64`] THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let KPM_DIGIT_PAIR_CONV tm =
  let th = PART_MATCH (lhand o rand) KPM_DIGIT_PAIR tm in
  MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))));;

let KPM_DIGITS58 = prove
 (`!n. n MOD 2 EXP 58 + 2 EXP 58 * (n DIV 2 EXP 58) MOD 2 EXP 58 +
       2 EXP 116 * (n DIV 2 EXP 116) MOD 2 EXP 58 +
       2 EXP 174 * (n DIV 2 EXP 174) MOD 2 EXP 58 +
       2 EXP 232 * (n DIV 2 EXP 232) MOD 2 EXP 58 +
       2 EXP 290 * (n DIV 2 EXP 290) MOD 2 EXP 58 +
       2 EXP 348 * (n DIV 2 EXP 348) MOD 2 EXP 58 +
       2 EXP 406 * (n DIV 2 EXP 406) MOD 2 EXP 58 +
       2 EXP 464 * (n DIV 2 EXP 464) MOD 2 EXP 57 = n MOD 2 EXP 521`,
  GEN_TAC THEN
  let mm a b =
    let th = SPECL [`n:num`; mk_comb(mk_comb(`(EXP):num->num->num`, `2`), mk_small_numeral a);
                    mk_comb(mk_comb(`(EXP):num->num->num`, `2`), mk_small_numeral b)]
                   MOD_MULT_MOD in
    CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(GSYM EXP_ADD) THENC
                                   RAND_CONV NUM_ADD_CONV))) th in
  REWRITE_TAC[mm 464 57; mm 406 58; mm 348 58; mm 290 58; mm 232 58;
              mm 174 58; mm 116 58; mm 58 58] THEN
  ARITH_TAC);;

let KPM_MOD_LT = prove
 (`!x n c. ~(n = 0) /\ n <= c ==> x MOD n < c`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `n:num` THEN
  ASM_REWRITE_TAC[MOD_LT_EQ]);;

let KPM_MOD58_LOW = prove
 (`!w ws. bignum_of_wordlist (CONS w ws) MOD 2 EXP 58 = val w MOD 2 EXP 58`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  SUBGOAL_THEN `val(w:int64) + 2 EXP 64 * bignum_of_wordlist ws =
                (2 EXP 6 * bignum_of_wordlist ws) * 2 EXP 58 + val w`
  SUBST1_TAC THENL [ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]]);;

let KPM_BIGDIGIT_WL10 = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9:int64.
     let l = [w0;w1;w2;w3;w4;w5;w6;w7;w8;w9] in
     bigdigit (bignum_of_wordlist l) 0 = val w0 /\
     bigdigit (bignum_of_wordlist l) 1 = val w1 /\
     bigdigit (bignum_of_wordlist l) 2 = val w2 /\
     bigdigit (bignum_of_wordlist l) 3 = val w3 /\
     bigdigit (bignum_of_wordlist l) 4 = val w4 /\
     bigdigit (bignum_of_wordlist l) 5 = val w5 /\
     bigdigit (bignum_of_wordlist l) 6 = val w6 /\
     bigdigit (bignum_of_wordlist l) 7 = val w7 /\
     bigdigit (bignum_of_wordlist l) 8 = val w8 /\
     bigdigit (bignum_of_wordlist l) 9 = val w9`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let KPM_CONV_RFORM = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7 x8:int64 m.
     m = bignum_of_wordlist
      [word_shl (word_subword x0 (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x5 x4:int128) (34,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x1 x0:int128) (58,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x6 x5:int128) (28,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x2 x1:int128) (52,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x7 x6:int128) (22,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x3 x2:int128) (46,64):int64) (0,58)) 3;
       word_shl (word_subword (word_subword (word_join x8 x7:int128) (16,64):int64) (0,57)) 3;
       word_shl (word_subword (word_subword (word_join x4 x3:int128) (40,64):int64) (0,58)) 3;
       word 0]
     ==> p521_hyb_carried m /\
         p521_hyb_val m = bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8] MOD 2 EXP 521`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[KPM_CARRIED_EXPAND; KPM_VAL_EXPAND] THEN
  REWRITE_TAC[CONV_RULE(TOP_DEPTH_CONV let_CONV) KPM_BIGDIGIT_WL10] THEN
  SIMP_TAC[KPM_CONV_VAL0; KPM_CONV_VALJ; ARITH_RULE `58 <= 61 /\ 57 <= 61`] THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC KPM_MOD_LT THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8]` KPM_DIGITS58) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[KPM_MOD58_LOW] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(ONCE_DEPTH_CONV KPM_DIGIT_PAIR_CONV) THEN
  REWRITE_TAC[EXP; DIV_1]);;

let kpm_input_goal =
 `!pc sp res point x y z.
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    nonoverlapping (point,216) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x17fc) /\
          read SP s = sp /\
          read X0 s = res /\
          read X2 s = point /\
          bignum_from_memory (point,9) s = x /\
          bignum_from_memory (word_add point (word 72),9) s = y /\
          bignum_from_memory (word_add point (word 144),9) s = z)
     (\s. read PC s = word(pc + 0x1954) /\
          read (memory :> bytes64 (word_add sp (word 720))) s = res /\
          ?xr yr zr.
            read (memory :> bytes(word_add sp (word 3904),80)) s = xr /\
            read (memory :> bytes(word_add sp (word 3984),80)) s = yr /\
            read (memory :> bytes(word_add sp (word 4064),80)) s = zr /\
            p521_hyb_carried xr /\ p521_hyb_carried yr /\ p521_hyb_carried zr /\
            p521_hyb_val xr = x MOD 2 EXP 521 /\
            p521_hyb_val yr = y MOD 2 EXP 521 /\
            p521_hyb_val zr = z MOD 2 EXP 521)
     (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15] ,,
      MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 720),8);
                 memory :> bytes(word_add sp (word 3904),240)])`;;

let KPM_CONV_RFORM_EQ =
  let th = SPEC_ALL KPM_CONV_RFORM in
  let r = rhs(lhand(concl th)) in
  let th' = MP (INST [r,`m:num`] th) (REFL r) in
  GEN_ALL (CONJ (EQT_INTRO (CONJUNCT1 th')) (CONJUNCT2 th'));;

let KPM_INPUT = prove
 (kpm_input_goal,
  MAP_EVERY X_GEN_TAC [`pc:num`; `sp:int64`; `res:int64`; `point:int64`;
                       `x:num`; `y:num`; `z:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (point,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add point (word 72),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes (word_add point (word 144),8 * 9)) s0` THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--86) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`read (memory :> bytes(word_add sp (word 3904),80)) s86`;
    `read (memory :> bytes(word_add sp (word 3984),80)) s86`;
    `read (memory :> bytes(word_add sp (word 4064),80)) s86`] THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[KPM_CONV_RFORM_EQ]);;

(* ========================================================================= *)
(* The composition. P521_JSCALARMUL_ALT_CORRECT (pc + 0x17fc .. pc + 0x2d30, *)
(* SP = the 2048-aligned frame base sp) from the segment theorems, and the   *)
(* final mathematics by P521_KP_RESULT.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Table and chain lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

let KPM_TABFIN_TABLE = prove
 (`!Xi Yi Zi tab.
     kpm_tabfin Xi Yi Zi 0 tab
     ==> !j. j < 32
             ==> p521_hyb_carried (kpm_tabx tab j) /\
                 p521_hyb_carried (kpm_tabn tab j) /\
                 &(p521_hyb_val (kpm_tabx tab j)) rem &p_521 =
                 FST(p521_kp_ent 31 Xi Yi Zi j) /\
                 &(p521_hyb_val (kpm_tabn tab j)) rem &p_521 =
                 SND(p521_kp_ent 31 Xi Yi Zi j)`,
  REWRITE_TAC[kpm_tabfin; LE_0; SUB_0; kpm_tabx; kpm_tabn; kpm_slot] THEN
  REWRITE_TAC[ARITH_RULE `640 * 4 * j = 2560 * j /\
                          640 * (4 * j + 1) = 2560 * j + 640`]);;

(* The table before the backward pass: entries 0 .. 29 from the forward     *)
(* loop, entry 30 from its last step, entry 31 = (x31, n31, 1, 1) with n31   *)
(* from the middle part. The hypotheses are ordered for KPM_MP_ASM_TAC.     *)

let KPM_TAB32 = prove
 (`!Xi Yi Zi (sp:int64) (s:armstate) tp x30 n30 m30 l30 x31 n31 q' a' bb' lam'.
     (&(p521_hyb_val q') rem &p_521,&(p521_hyb_val m30) rem &p_521,
      &(p521_hyb_val n30) rem &p_521,&(p521_hyb_val a') rem &p_521,
      &(p521_hyb_val bb') rem &p_521,&(p521_hyb_val l30) rem &p_521,
      &(p521_hyb_val x31) rem &p_521,&(p521_hyb_val lam') rem &p_521) =
     p521_kp_fwd Xi Yi Zi 30 /\
     p521_kp_tmid
      (&(p521_hyb_val q') rem &p_521,&(p521_hyb_val m30) rem &p_521,
       &(p521_hyb_val n30) rem &p_521,&(p521_hyb_val a') rem &p_521,
       &(p521_hyb_val bb') rem &p_521,&(p521_hyb_val l30) rem &p_521,
       &(p521_hyb_val x31) rem &p_521,&(p521_hyb_val lam') rem &p_521) =
     &(p521_hyb_val n31) rem &p_521 /\
     &(p521_hyb_val x30) rem &p_521 = FST(p521_kp_pre 31 Xi Yi Zi 30) /\
     read (memory :> bytes(word_add sp (word 6720),9600)) s = tp /\
     kpm_tabpre Xi Yi Zi 30 tp /\
     read (memory :> bytes(word_add sp (word 16320),80)) s = x30 /\
     read (memory :> bytes(word_add sp (word 16400),80)) s = n30 /\
     read (memory :> bytes(word_add sp (word 16480),80)) s = m30 /\
     read (memory :> bytes(word_add sp (word 16560),80)) s = l30 /\
     read (memory :> bytes(word_add sp (word 16640),80)) s = x31 /\
     read (memory :> bytes(word_add sp (word 16720),80)) s = n31 /\
     read (memory :> bytes(word_add sp (word 16800),80)) s = 8 /\
     read (memory :> bytes(word_add sp (word 16880),80)) s = 8 /\
     p521_hyb_carried x30 /\ p521_hyb_carried n30 /\ p521_hyb_carried m30 /\
     p521_hyb_carried l30 /\ p521_hyb_carried x31 /\ p521_hyb_carried n31
     ==> kpm_tabpre Xi Yi Zi 32
           (read (memory :> bytes(word_add sp (word 6720),10240)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `10240 = 9600 + 640`; KPM_BYTES_APPEND; KPM_ADDR2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `15`; `tp:num`;
                `read (memory :> bytes(word_add sp (word 16320),640)) s`]
               KPM_TABPRE_EXTEND) THEN
  REWRITE_TAC[ARITH_RULE `5120 * 15 = 8 * 9600 /\ 2 * 15 = 30 /\
                          2 * 15 + 1 = 31 /\ 2 * (15 + 1) = 32`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `read (memory :> bytes(word_add sp (word 6720),9600)) s = tp` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC] THEN
  SIMP_TAC[KPM_SLOT_READ; ARITH] THEN REWRITE_TAC[KPM_ADDR2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[KPM_ENTOK_ALT] THEN ASM_REWRITE_TAC[KPM_CARRIED_8] THEN
  REWRITE_TAC[KPM_VAL_8; KPM_ONE_REM] THEN
  ASM_SIMP_TAC[KPM_PRE_SND; ARITH_RULE `30 < 31`] THEN
  REWRITE_TAC[p521_kp_pre] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `p521_kp_fwd Xi Yi Zi 30`)) THEN
  ASM_REWRITE_TAC[p521_kp_fx; p521_kp_fn; p521_kp_fm; p521_kp_fl]);;

(* The start state from the table init, the backward pass and the post-     *)
(* table part.                                                              *)

let KPM_START_EQ = prove
 (`!Xi Yi Zi z2 e4 y2y m2 m3 e r.
     FST(p521_kp_tinit (Xi,Yi,Zi)) = (z2,e4,y2y) /\
     (m2,m3) = p521_kp_bwd 31 Xi Yi Zi 32 /\
     p521_kp_tpost (z2,e4,y2y) Zi (m2,m3) e = r
     ==> p521_kp_start 31 Xi Yi Zi e = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_kp_start; ARITH_RULE `SUC 31 = 32`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_pair o lhs o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* The final mathematics: the output (X,Y,Z) represents n * P.              *)

let KPM_FINAL_MATH = prove
 (`!P px py pz nsc xr yr zr st0 f2 f4 f4c x n z u v f X Y Z.
     (&X,&Y,&Z) = p521_kp_flipy (p521_kp_flip nsc)
                   (p521_kp_final (x,n,z,u,v,f) (f2,f4,f4c)) /\
     (x,n,z,u,v,f) =
     p521_kp_st (&(p521_hyb_val xr)) (&(p521_hyb_val yr))
                (&(p521_hyb_val zr)) nsc 86 /\
     p521_kp_start 31 (&(p521_hyb_val xr)) (&(p521_hyb_val yr))
                      (&(p521_hyb_val zr))
       (p521_kp_lk (&(p521_hyb_val xr)) (&(p521_hyb_val yr))
                   (&(p521_hyb_val zr)) nsc 0) = (st0,(f2,f4,f4c)) /\
     X < p_521 /\ Y < p_521 /\ Z < p_521 /\
     represents_p521 P (px,py,pz) /\
     P IN group_carrier p521_group /\
     px MOD 2 EXP 521 = p521_hyb_val xr /\
     py MOD 2 EXP 521 = p521_hyb_val yr /\
     pz MOD 2 EXP 521 = p521_hyb_val zr
     ==> represents_p521 (group_pow p521_group P nsc) (X,Y,Z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&X:int,&Y:int,&Z:int) =
    p521_kp_result (&(p521_hyb_val xr)) (&(p521_hyb_val yr))
                   (&(p521_hyb_val zr)) nsc`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p521_kp_result]; ALL_TAC] THEN
  UNDISCH_TAC `represents_p521 P (px,py,pz)` THEN
  REWRITE_TAC[represents_p521; tripled; modular_decode] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p521_hyb_val xr = px /\ p521_hyb_val yr = py /\
                p521_hyb_val zr = pz` STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> is_eq(concl th) && is_comb(rhs(concl th)) &&
                       rator(rhs(concl th)) = `p521_hyb_val` &&
                       not(is_var(lhs(concl th)))))) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    W(fun (asl,w) -> UNDISCH_TAC
       (mk_comb(mk_comb(`(<):num->num->bool`, lhand w), `p_521`))) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC P521_KP_RESULT THEN
  MAP_EVERY EXISTS_TAC [`&(p521_hyb_val xr):int`; `&(p521_hyb_val yr):int`;
                        `&(p521_hyb_val zr):int`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `(&X:int,&Y:int,&Z:int)`)) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Composition tactics.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Forward chaining with a lemma `!vs. c1 /\ .. /\ cn ==> c`: each ci in turn *)
(* is matched against the first assumption that fits; adds c.               *)

let rec kpm_chain_rule th asms =
  if not (is_imp(snd(strip_forall(concl th)))) then th else
  let a = try find (fun a -> can (MATCH_MP th) a) asms
          with Failure _ ->
            failwith ("kpm_chain_rule: no match for " ^
                      string_of_term(lhand(snd(strip_forall(concl th))))) in
  kpm_chain_rule (MATCH_MP th a) asms;;

let KPM_MP_ASM_TAC th : tactic = fun (asl,w) ->
  ASSUME_TAC (kpm_chain_rule (REWRITE_RULE[IMP_CONJ] th) (map snd asl)) (asl,w);;

let kpm_rem_tm t = vsubst [t,`t:num`] `&(p521_hyb_val t) rem &p_521`;;
let kpm_int_tm t = vsubst [t,`t:num`] `&(p521_hyb_val t):int`;;

let kc t = fun (_:(string*thm) list) -> t;;
let km off = fun asl -> kpm_mem_value asl (kpm_spoff off) 80;;
let kmr off = fun asl -> kpm_rem_tm (km off asl);;
let kmi off = fun asl -> kpm_int_tm (km off asl);;
let kpm_xyz = ["Xi", kmi 3904; "Yi", kmi 3984; "Zi", kmi 4064];;

(* A segment theorem as a big step: its variables from the list (pc, sp     *)
(* fixed), its antecedent by `ants`.                                        *)

let KPM_SEG_TAC th name insts ants : tactic = fun (asl,w) ->
  let vs = fst(strip_forall(concl th)) in
  let inst v =
    let nm = fst(dest_var v) in
    if nm = "pc" then `pc:num` else if nm = "sp" then kpm_sp else
    try (assoc nm insts) asl
    with Failure _ -> failwith ("KPM_SEG_TAC: no instance for " ^ nm) in
  let th' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                     (SPECL (map inst vs) th) in
  (MP_TAC th' THEN ANTS_TAC THENL [ants; ALL_TAC] THEN
   REWRITE_TAC[SOME_FLAGS] THEN
   ARM_BIGSTEP_TAC P521_JSCALARMUL_ALT_EXEC name) (asl,w);;

let KPM_ANTS_TAC : tactic =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The main body: pc + 0x17fc (after the frame alignment) .. pc + 0x2d30     *)
(* (mov sp, x29), SP = the 2048-aligned frame base sp, frame [sp, sp +      *)
(* 16960).                                                                   *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMUL_ALT_CORRECT = prove
 (`!res scalar point n xyz pc sp.
    aligned 2048 sp /\
    nonoverlapping (word pc,0x2d60) (sp,16960) /\
    nonoverlapping (res,216) (word pc,0x2d60) /\
    nonoverlapping (res,216) (sp,16960) /\
    nonoverlapping (scalar,72) (sp,16960) /\
    nonoverlapping (point,216) (sp,16960)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x17fc) /\
          read SP s = sp /\
          C_ARGUMENTS [res;scalar;point] s /\
          bignum_from_memory (scalar,9) s = n /\
          bignum_triple_from_memory (point,9) s = xyz)
     (\s. read PC s = word(pc + 0x2d30) /\
          !P. P IN group_carrier p521_group /\
              represents_p521 P xyz
              ==> represents_p521 (group_pow p521_group P n)
                    (bignum_triple_from_memory(res,9) s))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(res,216);
                 memory :> bytes(sp,16960)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`res:int64`; `scalar:int64`; `point:int64`; `nsc:num`;
                       `px:num`; `py:num`; `pz:num`; `pc:num`; `sp:int64`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bignum_triple_from_memory; PAIR_EQ; SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* Input conversion, scalar, recoding *)
  KPM_SEG_TAC KPM_INPUT "s1"
   ["res", kc `res:int64`; "point", kc `point:int64`;
    "x", kc `px:num`; "y", kc `py:num`; "z", kc `pz:num`] KPM_ANTS_TAC THEN
  RULE_ASSUM_TAC(fun th -> let c = concl th in
     if is_eq c && is_comb(lhs c) && rator(lhs c) = `p521_hyb_val`
     then SYM th else th) THEN
  KPM_SEG_TAC KPM_SCAL "s2" ["scalar", kc `scalar:int64`; "n", kc `nsc:num`]
   KPM_ANTS_TAC THEN
  KPM_SEG_TAC KPM_RECODE "s3" ["sc", kc `nsc:num`] KPM_ANTS_TAC THEN
  (* Table *)
  KPM_SEG_TAC KPM_TINIT "s4" ["xi", km 3904; "yi", km 3984; "zi", km 4064]
   KPM_ANTS_TAC THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  KPM_SEG_TAC KPM_FWD_LOOP "s5"
   (kpm_xyz @ ["x0", km 6720; "n0", km 6800; "m0", km 6880; "l0", km 6960;
               "x1", km 7040; "q", km 4864; "a", km 4944; "bb", km 4704;
               "lam", km 5024])
   (KPM_ANTS_TAC THEN REWRITE_TAC[p521_kp_pre; p521_kp_fwd] THEN
    ASM_REWRITE_TAC[]) THEN
  ABBREV_TAC `tp30 = read (memory :> bytes(word_add sp (word 6720),9600)) s5` THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  KPM_SEG_TAC KPM_TMID "s6"
   ["q", km 4864; "l", km 16560; "a", km 4944; "lam", km 5024;
    "mp", kmr 16480; "np", kmr 16400; "bb", kmr 4704; "x", kmr 16640]
   KPM_ANTS_TAC THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  KPM_MP_ASM_TAC KPM_TAB32 THEN
  KPM_SEG_TAC KPM_BWD_LOOP "s7" kpm_xyz KPM_ANTS_TAC THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  ABBREV_TAC `tab = read (memory :> bytes(word_add sp (word 6720),10240)) s7` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KPM_TABFIN_TABLE) THEN
  ASSUME_TAC(SPECL [`nsc:num`; `87`] KPM_DIGS_DIGIT) THEN
  KPM_SEG_TAC KPM_TPOST "s8"
   (kpm_xyz @ ["sc", kc `nsc:num`; "dig", kc `kpm_digs nsc 87`;
               "tab", kc `tab:num`; "z2", km 4144; "e4", km 4544;
               "y2y", km 5504; "zi", km 4064; "m2", km 5104; "m3", km 5184])
   KPM_ANTS_TAC THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN KPM_MP_ASM_TAC KPM_START_EQ THEN
  (* Window loop and final part *)
  KPM_SEG_TAC KPM_WIN_LOOP "s9"
   (kpm_xyz @ ["sc", kc `nsc:num`; "dig", kc `kpm_digs nsc 87`;
               "tab", kc `tab:num`; "x", km 1744; "n", km 1904; "z", km 1984;
               "u", km 2064; "v", km 2144; "f", km 1824])
   (KPM_ANTS_TAC THEN REWRITE_TAC[p521_kp_st] THEN ASM_REWRITE_TAC[]) THEN
  KPM_COMPACT_MAYCHANGE_TAC THEN
  KPM_SEG_TAC KPM_FINAL "s10"
   ["res", kc `res:int64`; "b", kc `p521_kp_flip nsc`;
    "x", km 1744; "n", km 1904; "z", km 1984;
    "f2", km 5744; "f4", km 5824; "f4c", km 6064;
    "U", kmr 2064; "V", kmr 2144; "F", kmr 1824]
   KPM_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  KPM_MP_ASM_TAC KPM_FINAL_MATH THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The subroutine wrapper. Entry stub `b 17c0`, prologue (saves of x19..x30  *)
(* and d8..d15 at stackpointer - 160, x29 := stackpointer - 160, sp :=       *)
(* (stackpointer - 17120) AND NOT 2047), the main body as one big step       *)
(* (P521_JSCALARMUL_ALT_CORRECT), epilogue (mov sp, x29, restores, ret). The *)
(* frame [sp, sp + 16960) lies in [stackpointer - 19152, stackpointer -      *)
(* 160): stack bound 19152.                                                  *)
(* ========================================================================= *)

let kpm_spframe_tm =
 `word_and (word_sub (word_sub (word_sub stackpointer (word 160)) (word 16384))
                     (word 576))
           (word 18446744073709549568):int64`;;

let KPM_ALIGNED_MASK = prove
 (`!x:int64. (aligned 16 x <=> word_and x (word 15) = word 0) /\
             (aligned 2048 x <=> word_and x (word 2047) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_64; GSYM VAL_EQ_0] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 4 - 1`);
              SYM(NUM_REDUCE_CONV `2 EXP 11 - 1`); VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let KPM_SPFRAME_BITS = prove
 (`!sp:int64.
     word_and sp (word 15) = word 0
     ==> word_and (word_and (word_sub (word_sub (word_sub sp (word 160))
                   (word 16384)) (word 576)) (word 18446744073709549568))
                  (word 2047) = word 0 /\
         word_ule (word_sub (word_and (word_sub (word_sub (word_sub sp
                   (word 160)) (word 16384)) (word 576))
                   (word 18446744073709549568)) (word_sub sp (word 19152)))
                  (word 2032)`,
  GEN_TAC THEN CONV_TAC BITBLAST_RULE);;

let KPM_SPFRAME = prove
 (`!sp:int64.
     aligned 16 sp
     ==> aligned 2048 (word_and (word_sub (word_sub (word_sub sp (word 160))
                       (word 16384)) (word 576)) (word 18446744073709549568)) /\
         contained (word_and (word_sub (word_sub (word_sub sp (word 160))
                    (word 16384)) (word 576)) (word 18446744073709549568),16960)
                   (word_sub sp (word 19152),18992)`,
  GEN_TAC THEN REWRITE_TAC[KPM_ALIGNED_MASK] THEN
  DISCH_THEN(MP_TAC o MATCH_MP KPM_SPFRAME_BITS) THEN
  SPEC_TAC(`word_and (word_sub (word_sub (word_sub sp (word 160)) (word 16384))
             (word 576)) (word 18446744073709549568):int64`, `sp2:int64`) THEN
  SPEC_TAC(`word_sub sp (word 19152):int64`, `b:int64`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sp2:int64 = word_add b (word_sub sp2 b)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[contained; VAL_WORD_ADD; CONTAINED_MODULO_LMOD] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN
  UNDISCH_TAC `word_ule (word_sub sp2 b) (word 2032:int64)` THEN
  REWRITE_TAC[WORD_ULE; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let KPM_NONOV_CONTAINED = prove
 (`!(a:int64) l b m c k.
     nonoverlapping (b,m) (a,l) /\ contained (c,k) (b,m)
     ==> nonoverlapping (a,l) (c,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `l:num`; `b:int64`; `m:num`] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let KPM_ENSURES_FRAME = prove
 (`!(step:A->A->bool) P Q C C'.
     ensures step P Q C ==> C subsumed C' ==> ensures step P Q C'`,
  MESON_TAC[ENSURES_FRAME_SUBSUMED]);;

(* The main body with its frame inside the stack window.                    *)

let KPM_CORE2 = prove
 (`!res scalar point n xyz pc stackpointer sp.
    aligned 2048 sp /\
    contained (sp,16960) (word_sub stackpointer (word 19152),18992) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (word pc,0x2d60) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (res,216) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (scalar,72) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (point,216) /\
    nonoverlapping (res,216) (word pc,0x2d60)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x17fc) /\
          read SP s = sp /\
          C_ARGUMENTS [res;scalar;point] s /\
          bignum_from_memory (scalar,9) s = n /\
          bignum_triple_from_memory (point,9) s = xyz)
     (\s. read PC s = word(pc + 0x2d30) /\
          !P. P IN group_carrier p521_group /\
              represents_p521 P xyz
              ==> represents_p521 (group_pow p521_group P n)
                    (bignum_triple_from_memory(res,9) s))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(res,216);
                 memory :> bytes(word_sub stackpointer (word 19152),18992)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (sp:int64,16960) (word_sub stackpointer (word 19152),19152)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `contained (sp:int64,16960) (word_sub stackpointer (word 19152),18992)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`res:int64`; `scalar:int64`; `point:int64`; `n:num`;
                `xyz:num#num#num`; `pc:num`; `sp:int64`]
               P521_JSCALARMUL_ALT_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC KPM_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word 19152):int64`; `19152`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP KPM_ENSURES_FRAME) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[contained]) THEN ASM_REWRITE_TAC[]);;

let KPM_DQD = WORD_BLAST `(word_zx:int128->int64)(word_zx(x:int64)) = x`;;

(* The save stores of the prologue, bytes64 at stackpointer - 160 + k,     *)
(* rewritten relative to the window base so that the MAYCHANGE check sees   *)
(* them inside bytes(stackpointer - 19152, 19152).                         *)

let kpm_save_canon_conv t =
  match t with
    Comb(Const("bytes64",_),a) ->
      let b160 = `word_sub stackpointer (word 160):int64` in
      let k =
        (match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),kn))
            when b = b160 -> dest_numeral kn
        | _ -> if a = b160 then num 0 else failwith "kpm_save_canon_conv") in
      let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                               `word_sub stackpointer (word 19152):int64`),
                       mk_comb(`word:num->int64`, mk_numeral (k +/ num 18992))) in
      RAND_CONV (K (WORD_RULE (mk_eq(a,a')))) t
  | _ -> failwith "kpm_save_canon_conv";;

let KPM_SAVE_FRAME_TAC =
  FIRST_X_ASSUM(fun th ->
    if maychange_term(concl th) then
      ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV kpm_save_canon_conv) th)
    else failwith "KPM_SAVE_FRAME_TAC") THEN
  MONOTONE_MAYCHANGE_TAC;;

let P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT = prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 19152),19152))
            [(word pc,0x2d60); (res,216); (scalar,72); (point,216)] /\
        nonoverlapping (res,216) (word pc,0x2d60)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read PC s = returnaddress /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                  memory :> bytes(word_sub stackpointer (word 19152),19152)])`,
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`; `D8`; `D9`; `D10`; `D11`; `D12`; `D13`; `D14`; `D15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KPM_SPFRAME) THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--16) THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS; C_ARGUMENTS]
   (SPECL [`res:int64`; `scalar:int64`; `point:int64`; `n:num`;
           `xyz:num#num#num`; `pc:num`; `stackpointer:int64`; kpm_spframe_tm]
          KPM_CORE2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMUL_ALT_EXEC "s17" THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (18--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[KPM_DQD] THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; KPM_SAVE_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant time and memory safety.                                          *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* Tools for the constant-time / memory-safety proof of the main body of     *)
(* p521_jscalarmul_alt.                                                      *)
(*                                                                           *)
(* Method. Every segment of the main body gets a theorem                     *)
(*   exists f. forall e <public vars>. A ==> ensures arm                     *)
(*     (\s. ... /\ read events s = e)                                        *)
(*     (\s. ... /\ exists e2. read events s = APPEND e2 e /\                 *)
(*                 e2 = f <public vars> /\ memaccess_inbounds e2 R W) C      *)
(* with the region lists R = [scalar,72; point,216; res,216; sp,16960] and W *)
(* = [res,216; sp,16960] of the main body, and the existential is then       *)
(* turned into a constant by new_specification (p521_kp_ev_<segment>). The   *)
(* callee SAFE theorems are turned into constants in the same way, so the    *)
(* event list of every segment is an explicit term over the public values    *)
(* (pc, the frame base sp, res, scalar, point, the loop index).              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The callee SAFE theorems with constants for their event functions.        *)
(* ------------------------------------------------------------------------- *)

let KPS_RR_SAFE =
  new_specification ["p521_kp_ev_rr"] P521_HYB_KP_LEAF_RR_SUBR_SAFE;;
let KPS_RRT_SAFE =
  new_specification ["p521_kp_ev_rrt"] P521_HYB_KP_LEAF_RR_TAIL_SUBR_SAFE;;
let KPS_SS_SAFE =
  new_specification ["p521_kp_ev_ss"] P521_HYB_KP_LEAF_SS_SUBR_SAFE;;
let KPS_SST_SAFE =
  new_specification ["p521_kp_ev_sst"] P521_HYB_KP_LEAF_SS_TAIL_SUBR_SAFE;;
let KPS_LUV_SAFE =
  new_specification ["p521_kp_ev_luv"] P521_HYB_KP_LIN_UV_SAFE;;
let KPS_LA_SAFE = new_specification ["p521_kp_ev_la"] P521_HYB_KP_LINA_SAFE;;
let KPS_LB_SAFE = new_specification ["p521_kp_ev_lb"] P521_HYB_KP_LINB_SAFE;;
let KPS_VSUB_SAFE =
  new_specification ["p521_kp_ev_vsub"] P521_HYB_KP_VLIN_SUB_SAFE;;
let KPS_VADD_SAFE =
  new_specification ["p521_kp_ev_vadd"] P521_HYB_KP_VLIN_ADD_SAFE;;
let KPS_UV0_SAFE =
  new_specification ["p521_kp_ev_uv0"] P521_HYB_KP_VLIN_UV0_SAFE;;
let KPS_V24_SAFE =
  new_specification ["p521_kp_ev_v24"] P521_HYB_KP_VLIN_24_SAFE;;
let KPS_LK_SAFE = new_specification ["p521_kp_ev_lk"] P521_HYB_KP_LOOKUP_SAFE;;

let kps_callee kind =
  match kind with
    "rr" -> 0x40, p521_hyb_kp_leaf_rr_mc, KPS_RR_SAFE
  | "rrt" -> 0x40, p521_hyb_kp_leaf_rr_mc, KPS_RRT_SAFE
  | "ss" -> 0x680, p521_hyb_kp_leaf_ss_mc, KPS_SS_SAFE
  | "sst" -> 0x680, p521_hyb_kp_leaf_ss_mc, KPS_SST_SAFE
  | "luv" -> 0xc40, p521_hyb_kp_lin_uv_mc, KPS_LUV_SAFE
  | "lA" -> 0xd80, p521_hyb_kp_linA_mc, KPS_LA_SAFE
  | "lB" -> 0x1040, p521_hyb_kp_linB_mc, KPS_LB_SAFE
  | "vsub" -> 0x1200, p521_hyb_kp_vlin_sub_mc, KPS_VSUB_SAFE
  | "vadd" -> 0x12c0, p521_hyb_kp_vlin_add_mc, KPS_VADD_SAFE
  | "uv0" -> 0x1380, p521_hyb_kp_vlin_uv0_mc, KPS_UV0_SAFE
  | "v24" -> 0x1540, p521_hyb_kp_vlin_24_mc, KPS_V24_SAFE
  | "lk" -> 0x1680, p521_hyb_kp_lookup_mc, KPS_LK_SAFE
  | _ -> failwith ("kps_callee: " ^ kind);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let KPS_SP_NE1 = prove
 (`!sp:int64. aligned 2048 sp
     ==> ~(word_sub sp (word 1) = word 0) /\ ~(val(word_sub sp (word 1)) = 0) /\
         ~(sp = word 1) /\ ~(val sp = 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(sp:int64) = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `aligned 2048 (sp:int64)` THEN
    ASM_REWRITE_TAC[aligned] THEN
    CONV_TAC(DEPTH_CONV(DIVIDES_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sp:int64 = word 1)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_1]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let KPS_CM_OFF = prove
 (`!(b:int64) k l m.
     k + l <= m
     ==> contained_modulo (2 EXP 64) (val(word_add b (word k)),l) (val b,m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[CONTAINED_MODULO_LMOD] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_REWRITE_TAC[]);;

let KPS_CM_BASE = prove
 (`!(b:int64) l m.
     l <= m ==> contained_modulo (2 EXP 64) (val b,l) (val b,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `0`; `l:num`; `m:num`] KPS_CM_OFF) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]);;

let KPS_CONTAINED_OFF = prove
 (`!(b:int64) k l m. k + l <= m ==> contained (word_add b (word k),l) (b,m)`,
  REWRITE_TAC[contained; DIMINDEX_64; KPS_CM_OFF]);;

let KPS_CONTAINED_BASE = prove
 (`!(b:int64) l m. l <= m ==> contained (b,l) (b,m)`,
  REWRITE_TAC[contained; DIMINDEX_64; KPS_CM_BASE]);;

(* memaccess_inbounds of single events and of the empty list. *)

let KPS_MI_NIL = prove
 (`memaccess_inbounds ([]:uarch_event list) rr wr <=> T`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

let KPS_MI_LOAD = prove
 (`memaccess_inbounds [EventLoad(a,n)] rr wr <=>
   EX (\range. contained_modulo (2 EXP 64) (val a,n) (val (FST range),SND range)) rr`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

let KPS_MI_STORE = prove
 (`memaccess_inbounds [EventStore(a,n)] rr wr <=>
   EX (\range. contained_modulo (2 EXP 64) (val a,n) (val (FST range),SND range)) wr`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

let KPS_MI_JUMP = prove
 (`memaccess_inbounds [EventJump j] rr wr <=> T`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

(* ------------------------------------------------------------------------- *)
(* Terms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let kps_sp = `sp:int64`;;

let kps_spoff k =
  if k = 0 then kps_sp
  else mk_comb(mk_comb(`word_add:int64->int64->int64`, kps_sp),
               mk_comb(`word:num->int64`, mk_small_numeral k));;

let kps_is_read_comp comp tm =
  match tm with
    Comb(Comb(Const("read",_),c),_) -> c = comp
  | _ -> false;;

let kps_reg_value (asl:(string*thm) list) reg =
  let th = find (fun th -> let c = concl th in
                  is_eq c && kps_is_read_comp reg (lhs c)) (map snd asl) in
  rhs(concl th);;

let kps_read_tm reg =
  mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`, reg),
          `s:armstate`);;

(* The two rooms of a leaf call from X2 = rn + 368: rn and the other room   *)
(* (sp <-> sp + 1024).                                                      *)

let kps_rooms asl =
  let x2 = kps_reg_value asl `X2` in
  let r = if x2 = kps_spoff 368 then kps_sp
          else if x2 = kps_spoff 1392 then kps_spoff 1024
          else failwith ("kps_rooms: " ^ string_of_term x2) in
  if r = kps_sp then kps_sp, kps_spoff 1024 else kps_spoff 1024, kps_sp;;

(* The instantiation of a callee's quantified variables from the state.     *)

let kps_ilist kind offset asl th =
  let vs = fst(strip_forall(concl th)) in
  let pcoff = if offset = 0 then `pc:num` else
    mk_comb(mk_comb(`(+):num->num->num`, `pc:num`), mk_small_numeral offset) in
  let rooms = lazy (kps_rooms asl) in
  map (fun v ->
        match fst(dest_var v) with
          "e" -> `read events s`
        | "pc" -> pcoff
        | "returnaddress" -> kps_read_tm `X30`
        | "stackpointer" -> kps_read_tm `SP`
        | "rn" -> fst(Lazy.force rooms)
        | "ro" -> snd(Lazy.force rooms)
        | "pa" | "pd" -> kps_read_tm `X0`
        | "pb" | "pn" -> kps_read_tm `X1`
        | "pl" -> kps_read_tm `X3`
        | "pz" -> if kind = "lk" then kps_read_tm `X14` else kps_read_tm `X4`
        | "pu" -> kps_read_tm `X4`
        | "pv" -> kps_read_tm `X5`
        | "pg" | "pt" -> kps_read_tm `X27`
        | "ptab" -> kps_read_tm `X9`
        | n -> failwith ("kps_ilist: " ^ kind ^ " " ^ n)) vs;;

(* ------------------------------------------------------------------------- *)
(* Steps and calls.                                                          *)
(* ------------------------------------------------------------------------- *)

(* After a call, the post of the callee gives                               *)
(*   read events s = APPEND e2 E, e2 = p521_kp_ev_x args,                   *)
(*   memaccess_inbounds e2 ..                                               *)
(* for a fresh variable e2: substitute it away.                             *)

let KPS_SUBST_E2_TAC : tactic = fun (asl,w) ->
  let is_e2_def th =
    let c = concl th in
    is_eq c && is_var(lhs c) &&
    (let nm = fst(dest_var(lhs c)) in
     String.length nm >= 2 && String.sub nm 0 2 = "e2") &&
    not (vfree_in (lhs c) (rhs c)) in
  (REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check is_e2_def))) (asl,w);;

(* The trace and the register values normalized as ARM_SUBROUTINE_SIM_TAC  *)
(* normalizes the callee precondition, so that the preconditions match.    *)

let KPS_NORM_EVENTS_TAC : tactic =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Const(_,_)),_) -> true
        | _ -> false)
    then CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) th
    else th);;

let KPS_CALL_TAC kind n : tactic = fun (asl,w) ->
  let offset, submc, subth = kps_callee kind in
  let ilist = kps_ilist kind offset asl subth in
  (KPS_NORM_EVENTS_TAC THEN
   ARM_SUBROUTINE_SIM_TAC
    (p521_jscalarmul_alt_mc, P521_JSCALARMUL_ALT_EXEC, offset, submc, subth)
    ilist n THEN
   KPS_SUBST_E2_TAC) (asl,w);;

(* ZF after cmp sp, #1 (the frame base is 2048-aligned).                    *)

let KPS_TIDY_TAC : tactic = fun (asl,w) ->
  let alth = try Some(MATCH_MP KPS_SP_NE1
                   (find (fun th -> concl th = `aligned 2048 (sp:int64)`) (map snd asl)))
             with Failure _ -> None in
  match alth with
    None -> ALL_TAC (asl,w)
  | Some th -> RULE_ASSUM_TAC(fun t ->
        let c = concl t in
        if (is_eq c && kps_is_read_comp `ZF` (lhs c)) ||
           (is_neg c && kps_is_read_comp `ZF` (rand c)) ||
           kps_is_read_comp `ZF` c
        then REWRITE_RULE[th] t else t) (asl,w);;

type kps_act = Ss of int * int | Sc of string * int;;

let KPS_ACT_TAC act =
  match act with
    Ss(a,b) -> ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (a--b) THEN KPS_TIDY_TAC
  | Sc(k,n) -> KPS_CALL_TAC k n;;

let KPS_ACTS_TAC acts = MAP_EVERY KPS_ACT_TAC acts;;

(* ------------------------------------------------------------------------- *)
(* The events postcondition.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The trace T of `read events s = T` with the initial e replaced by [].    *)

let rec kps_prefix e t =
  if t = e then mk_const("NIL",[hd(snd(dest_type(type_of e))), mk_vartype "A"]) else
  match t with
    Comb(Comb(Const("CONS",_) as c,h),tl) -> mk_comb(mk_comb(c,h),kps_prefix e tl)
  | Comb(Comb(Const("APPEND",_) as c,a),b) -> mk_comb(mk_comb(c,a),kps_prefix e b)
  | _ -> failwith ("kps_prefix: " ^ string_of_term t);;

(* Split memaccess_inbounds over APPEND and CONS into atomic conjuncts.     *)

let KPS_MI_SPLIT_CONV =
  let app = SPEC_ALL MEMACCESS_INBOUNDS_APPEND
  and cons = SPEC_ALL MEMACCESS_INBOUNDS_CONS in
  let rec conv tm =
    let l = lhand(rator tm) in
    match l with
      Comb(Comb(Const("APPEND",_),_),_) ->
        (PART_MATCH lhs app THENC BINOP_CONV conv) tm
    | Comb(Comb(Const("CONS",_),_),Const("NIL",_)) -> REFL tm
    | Comb(Comb(Const("CONS",_),_),_) ->
        (PART_MATCH lhs cons THENC RAND_CONV conv) tm
    | _ -> REFL tm in
  conv;;

(* An address term as (base, offset): word_add b (word k) or b itself.    *)

let kps_dest_off a =
  match a with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) -> b, Some k
  | _ -> a, None;;

(* Arithmetic side conditions, with the num bounds of the assumptions.     *)

let KPS_ARITH_TAC : tactic =
  CONV_TAC NUM_REDUCE_CONV THEN
  (fun (asl,w) ->
     if w = `T` then ACCEPT_TAC TRUTH (asl,w) else
     let bnds = filter (fun (_,th) -> let c = concl th in
                        (is_binary "<" c || is_binary "<=" c) &&
                        type_of(lhand c) = `:num` &&
                        is_var(lhand c)) asl in
     (MAP_EVERY (MP_TAC o snd) bnds THEN ARITH_TAC) (asl,w));;

(* contained_modulo (2 EXP 64) (val a,n) (val b,m) with a = b or b + k.    *)

let KPS_CM_TAC : tactic = fun (asl,w) ->
  let r1, r2 = dest_comb w in
  let a, n = dest_pair(rand r1) and b, m = dest_pair r2 in
  let a = rand a and b = rand b in
  let base, k = kps_dest_off a in
  if a = b then
    (MATCH_MP_TAC(ISPECL [b; n; m] KPS_CM_BASE) THEN KPS_ARITH_TAC) (asl,w)
  else if base = b then
    (match k with
       Some k -> (MATCH_MP_TAC(ISPECL [b; k; n; m] KPS_CM_OFF) THEN
                  KPS_ARITH_TAC) (asl,w)
     | None -> failwith "KPS_CM_TAC")
  else failwith "KPS_CM_TAC: base";;

(* contained (a,n) (b,m), the same with the contained predicate.          *)

let KPS_CONTAINED_TAC : tactic = fun (asl,w) ->
  let r1, r2 = dest_comb w in
  let a, n = dest_pair(rand r1) and b, m = dest_pair r2 in
  let base, k = kps_dest_off a in
  if a = b then
    (MATCH_MP_TAC(ISPECL [b; n; m] KPS_CONTAINED_BASE) THEN KPS_ARITH_TAC) (asl,w)
  else if base = b then
    (match k with
       Some k -> (MATCH_MP_TAC(ISPECL [b; k; n; m] KPS_CONTAINED_OFF) THEN
                  KPS_ARITH_TAC) (asl,w)
     | None -> failwith "KPS_CONTAINED_TAC")
  else failwith "KPS_CONTAINED_TAC: base";;

(* A disjunction over the regions: the disjunct with the matching base.    *)

let rec KPS_DISJ_TAC (side:tactic) : tactic = fun (asl,w) ->
  if is_disj w then
    ((DISJ1_TAC THEN side) ORELSE (DISJ2_TAC THEN KPS_DISJ_TAC side)) (asl,w)
  else side (asl,w);;

(* A single literal event, or a callee trace with its memaccess fact.      *)

let KPS_MI_ONE_TAC : tactic =
  let callee_tac : tactic = fun (asl,w) ->
    let tr = lhand(rator w) in
    let th = find (fun th -> let c = concl th in
                    is_comb c &&
                    (match strip_comb c with
                       Const("memaccess_inbounds",_),[t;_;_] -> t = tr
                     | _ -> false)) (map snd asl) in
    if concl th = w then ACCEPT_TAC th (asl,w) else
    (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
     REWRITE_TAC[ALL; EX] THEN REPEAT CONJ_TAC THEN
     KPS_DISJ_TAC KPS_CONTAINED_TAC) (asl,w) in
  fun (asl,w) ->
    match lhand(rator w) with
      Comb(Comb(Const("CONS",_),_),Const("NIL",_)) ->
        (REWRITE_TAC[memaccess_inbounds; ALL; EX] THEN
         (fun (asl,w) -> if w = `T` then ACCEPT_TAC TRUTH (asl,w)
                         else KPS_DISJ_TAC KPS_CM_TAC (asl,w))) (asl,w)
    | Const("NIL",_) -> REWRITE_TAC[memaccess_inbounds; ALL] (asl,w)
    | _ -> callee_tac (asl,w);;

let KPS_MEMACCESS_TAC : tactic =
  CONV_TAC KPS_MI_SPLIT_CONV THEN REPEAT CONJ_TAC THEN KPS_MI_ONE_TAC;;

(* The events existential of a segment post:                                *)
(*   exists e2. read events s = APPEND e2 e /\ e2 = f vars /\ mi e2 R W      *)
(* with f a metavariable, from the assumption read events s = T.            *)

let KPS_EVENTS_TAC : tactic = fun (asl,w) ->
  let ex = find_term (fun t -> is_exists t &&
             fst(dest_var(fst(dest_exists t))) = "e2") w in
  let _, bod = dest_exists ex in
  let c1 = hd(conjuncts bod) in
  let ev = lhand c1 and e = rand(rand c1) in
  let t = if kps_is_read_comp `events` ev then
            rhs(concl(find (fun th -> let c = concl th in is_eq c && lhs c = ev)
                           (map snd asl)))
          else ev in
  let t' = kps_prefix e t in
  (EXISTS_TAC t' THEN
   CONJ_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
     CONJ_TAC THENL [UNIFY_REFL_TAC; KPS_MEMACCESS_TAC]]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Segment goals and proofs.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The region lists of the main body (the frame base sp, 16960 bytes).     *)

let kps_regions =
  "[scalar,72; point,216; res,216; sp,16960] [res,216; sp,16960]";;

(* exists f. forall e pc sp res scalar point IDX.                           *)
(*   HYPS ==> ensures arm (PRE at pc + PC0, events = e)                     *)
(*                        (PC = PC1 /\ POST /\ events existential) FRAME    *)
(* (idx: empty or a space and the index; pre/post: conjunctions, each    *)
(* conjunct followed by a conjunction sign).                              *)

let kps_seg_goal idx hyps pc0 pre pc1 post frame =
  parse_term
   ("exists f. forall e pc sp res scalar point" ^ idx ^ ". " ^ hyps ^
    " ==> ensures arm (\\s. aligned_bytes_loaded s (word pc) " ^
    "p521_jscalarmul_alt_mc /\\ read PC s = word(pc + " ^ pc0 ^ ") /\\ " ^
    "read SP s = sp /\\ " ^ pre ^ " read events s = e) " ^
    "(\\s. read PC s = " ^ pc1 ^ " /\\ " ^ post ^
    " (exists e2. read events s = APPEND e2 e /\\ " ^
    "e2 = f pc sp res scalar point" ^ idx ^ " /\\ " ^
    "memaccess_inbounds e2 " ^ kps_regions ^ ")) (" ^ frame ^ ")");;

(* Frames.                                                                   *)

let kps_frame_x = "MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X30]";;
let kps_frame_x_no28 = "MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27; X30]";;
let kps_frame_q17 = "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17]";;
let kps_frame_q21 = "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21]";;
let kps_frame_q31 = "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31]";;

let kps_frame regs qs mem =
  regs ^ " ,, " ^ qs ^ " ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, " ^
  "MAYCHANGE [" ^ mem ^ "]";;

(* The proof of a straight-line segment from its action list; `pre_tac`    *)
(* runs after the initial state, `post_tac` before the events existential. *)

let KPS_SEG_TAC pre_tac acts post_tac =
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN pre_tac THEN
  KPS_ACTS_TAC acts THEN post_tac THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN (KPS_EVENTS_TAC ORELSE ASM_ARITH_TAC ORELSE ALL_TAC);;

let kps_seg_prove goal tac = prove(goal, tac);;

(* The action lists of the segments (steps and calls), from the code. *)

let kps_input_acts = [Ss(1,86)];;
(* kps_input_acts: 86 steps *)
let kps_scal_acts = [Ss(1,127)];;
(* kps_scal_acts: 127 steps *)
let kps_recode_acts = [Ss(1,24)];;
(* kps_recode_acts: 24 steps *)
let kps_tinit_acts = [Ss(1,62); Sc("ss",63); Ss(64,67); Sc("ss",68); Ss(69,76); Sc("uv0",77); Ss(78,84); Sc("rr",85); Ss(86,90); Sc("v24",91); Ss(92,95); Sc("v24",96); Ss(97,102); Sc("rr",103); Ss(104,108); Sc("ss",109); Ss(110,131); Sc("rr",132); Ss(133,144); Sc("vsub",145); Ss(146,150); Sc("ss",151); Ss(152,158); Sc("rr",159); Ss(160,176); Sc("rr",177); Ss(178,189); Sc("vsub",190); Ss(191,197); Sc("rr",198); Ss(199,203); Sc("ss",204); Ss(205,211); Sc("vsub",212); Ss(213,239); Sc("rr",240); Ss(241,252); Sc("vsub",253); Ss(254,255)];;
(* kps_tinit_acts: 255 steps *)
let kps_fwd_acts = [Ss(1,10); Sc("ss",11); Ss(12,17); Sc("rr",18); Ss(19,33); Sc("rr",34); Ss(35,45); Sc("vadd",46); Ss(47,51); Sc("rr",52); Ss(53,57); Sc("ss",58); Ss(59,64); Sc("vsub",65); Ss(66,90); Sc("rr",91); Ss(92,102); Sc("vsub",103); Ss(104,109); Sc("ss",110); Ss(111,116); Sc("rr",117); Ss(118,132); Sc("rr",133); Ss(134,144); Sc("vsub",145); Ss(146,150); Sc("rr",151); Ss(152,156); Sc("ss",157); Ss(158,163); Sc("vsub",164); Ss(165,189); Sc("rr",190); Ss(191,201); Sc("vsub",202)];;
(* kps_fwd_acts: 202 steps *)
let kps_tmid_acts = [Ss(1,13); Sc("rr",14); Ss(15,29); Sc("rr",30); Ss(31,33)];;
(* kps_tmid_acts: 33 steps *)
let kps_bwd_acts = [Ss(1,11); Sc("rr",12); Ss(13,20); Sc("rrt",21); Ss(22,27); Sc("rr",28); Ss(29,33); Sc("rr",34)];;
(* kps_bwd_acts: 34 steps *)
let kps_tpost_acts = [Ss(1,9); Sc("lk",10); Ss(11,22); Sc("rr",23); Ss(24,29); Sc("rr",30); Ss(31,37); Sc("rr",38); Ss(39,45); Sc("rr",46); Ss(47,52); Sc("uv0",53); Ss(54,58); Sc("v24",59); Ss(60,64); Sc("rr",65); Ss(66,71); Sc("rr",72); Ss(73,117); Sc("ss",118); Ss(119,123); Sc("v24",124); Ss(125,148)];;
(* kps_tpost_acts: 148 steps *)
let kps_winhead_acts = [Ss(1,9); Sc("lk",10); Ss(11,13)];;
(* kps_winhead_acts: 13 steps *)
let kps_dbl_acts = [Ss(1,9); Sc("rr",10); Ss(11,27); Sc("rr",28); Ss(29,36); Sc("ss",37); Ss(38,61); Sc("sst",62); Ss(63,72); Sc("rr",73); Ss(74,79); Sc("rrt",80); Ss(81,84); Sc("ss",85); Ss(86,91); Sc("luv",92)];;
(* kps_dbl_acts: 92 steps *)
let kps_dbladd_acts = [Ss(1,5); Sc("rr",6); Ss(7,23); Sc("rr",24); Ss(25,32); Sc("ss",33); Ss(34,57); Sc("sst",58); Ss(59,68); Sc("rr",69); Ss(70,73); Sc("rr",74); Ss(75,80); Sc("rrt",81); Ss(82,86); Sc("rr",87); Ss(88,91); Sc("rr",92); Ss(93,107); Sc("rrt",108); Ss(109,121); Sc("ss",122); Ss(123,130); Sc("ss",131); Ss(132,135); Sc("rr",136); Ss(137,140); Sc("rr",141); Ss(142,145); Sc("rr",146); Ss(147,147); Sc("lA",148); Ss(149,152); Sc("rr",153); Ss(154,163); Sc("rrt",164); Ss(165,166); Sc("lB",167); Ss(168,176); Sc("rr",177); Ss(178,180); Sc("ss",181)];;
(* kps_dbladd_acts: 181 steps *)
let kps_final_acts = [Ss(1,11); Sc("rr",12); Ss(13,18); Sc("rr",19); Ss(20,25); Sc("rr",26); Ss(27,31); Sc("rr",32); Ss(33,233)];;
(* kps_final_acts: 233 steps *)

(* ========================================================================= *)
(* The straight-line segments of the main body (with local calls), each as   *)
(* exists f. forall e pc sp res scalar point. ... e2 = f ... turned into a   *)
(* constant p521_kp_ev_<seg> by new_specification.                           *)
(* ========================================================================= *)

let kps_hyp0 = "aligned 2048 sp /\\ nonoverlapping (word pc,0x2d60) (sp,16960)";;

(* Input conversion (pc + 0x17fc .. 0x1954): point -> sp + 3904; res -> [720]. *)

let kps_input_goal = kps_seg_goal ""
  "nonoverlapping (word pc,0x2d60) (sp,16960)"
  "0x17fc" "read X0 s = res /\\ read X2 s = point /\\"
  "word(pc + 0x1954)"
  "read (memory :> bytes64 (word_add sp (word 720))) s = res /\\"
  "MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15] ,, \
   MAYCHANGE [events] ,, \
   MAYCHANGE [memory :> bytes(word_add sp (word 720),8); \
              memory :> bytes(word_add sp (word 3904),240)]";;

let KPS_INPUT_EX = kps_seg_prove kps_input_goal
  (KPS_SEG_TAC ALL_TAC kps_input_acts ALL_TAC);;
let KPS_INPUT = new_specification ["p521_kp_ev_input"] KPS_INPUT_EX;;

(* The scalar (pc + 0x1954 .. 0x1b50): to sp + 6464 and the flip at [760]. *)

let kps_scal_goal = kps_seg_goal ""
  "nonoverlapping (word pc,0x2d60) (sp,16960)"
  "0x1954" "read X1 s = scalar /\\"
  "word(pc + 0x1b50)"
  "read X3 s = word 516 /\\ read X5 s = word_add sp (word 6544) /\\ \
   read X6 s = word_add sp (word 6464) /\\"
  "MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; \
              X13; X14; X15; X16; X17] ,, \
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, \
   MAYCHANGE [memory :> bytes(word_add sp (word 760),8); \
              memory :> bytes(word_add sp (word 6464),80)]";;

let KPS_SCAL_EX = kps_seg_prove kps_scal_goal
  (KPS_SEG_TAC ALL_TAC kps_scal_acts ALL_TAC);;
let KPS_SCAL = new_specification ["p521_kp_ev_scal"] KPS_SCAL_EX;;

(* Table init (pc + 0x1bb0 .. 0x1f60): entries 0, 1 and the forward state. *)

let kps_tinit_goal = kps_seg_goal "" kps_hyp0
  "0x1bb0" ""
  "word(pc + 0x1f60)"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word 7040) /\\ read ZF s = F /\\"
  (kps_frame kps_frame_x kps_frame_q31
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 816),208); \
     memory :> bytes(word_add sp (word 1024),720); \
     memory :> bytes(word_add sp (word 3824),80); \
     memory :> bytes(word_add sp (word 4144),1520); \
     memory :> bytes(word_add sp (word 6720),400); \
     memory :> bytes(word_add sp (word 16800),160)");;

let KPS_TINIT_EX = kps_seg_prove kps_tinit_goal
  (KPS_SEG_TAC ALL_TAC kps_tinit_acts ALL_TAC);;
let KPS_TINIT = new_specification ["p521_kp_ev_tinit"] KPS_TINIT_EX;;

(* The table middle (pc + 0x2254 .. 0x22d0). *)

let kps_tmid_goal = kps_seg_goal "" kps_hyp0
  "0x2254"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word 16640) /\\"
  "word(pc + 0x22d0)"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word 16640) /\\ read ZF s = F /\\"
  (kps_frame kps_frame_x kps_frame_q17
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 1024),720); \
     memory :> bytes(word_add sp (word 4864),80); \
     memory :> bytes(word_add sp (word 16720),80)");;

let KPS_TMID_EX = kps_seg_prove kps_tmid_goal
  (KPS_SEG_TAC ALL_TAC kps_tmid_acts ALL_TAC);;
let KPS_TMID = new_specification ["p521_kp_ev_tmid"] KPS_TMID_EX;;

(* After the table (pc + 0x235c .. 0x2580): window state, digit 0 lookup. *)

let kps_tpost_goal = kps_seg_goal "" kps_hyp0
  "0x235c" "read X2 s = word_add sp (word 368) /\\"
  "word(pc + 0x2580)"
  "read X2 s = word_add sp (word 1392) /\\ \
   read (memory :> bytes64 (word_add sp (word 736))) s = \
     word_add sp (word 6720) /\\ \
   read (memory :> bytes64 (word_add sp (word 744))) s = \
     word_add sp (word 6546) /\\ \
   read (memory :> bytes64 (word_add sp (word 752))) s = word 86 /\\"
  (kps_frame kps_frame_x kps_frame_q21
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 736),24); \
     memory :> bytes(word_add sp (word 896),80); \
     memory :> bytes(word_add sp (word 1024),720); \
     memory :> bytes(word_add sp (word 1744),480); \
     memory :> bytes(word_add sp (word 3664),160); \
     memory :> bytes(word_add sp (word 5344),160); \
     memory :> bytes(word_add sp (word 5664),560)");;

let KPS_TPOST_EX = kps_seg_prove kps_tpost_goal
  (KPS_SEG_TAC ALL_TAC kps_tpost_acts ALL_TAC);;
let KPS_TPOST = new_specification ["p521_kp_ev_tpost"] KPS_TPOST_EX;;

(* The last doubling and the addition of a window (pc + 0x2708 .. 0x2988). *)

let kps_dbladd_goal = kps_seg_goal "" kps_hyp0
  "0x2708" "read X2 s = word_add sp (word 368) /\\"
  "word(pc + 0x2988)"
  "read X2 s = word_add sp (word 1392) /\\"
  (kps_frame kps_frame_x_no28 kps_frame_q21
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 1024),2800)");;

let KPS_DBLADD_EX = kps_seg_prove kps_dbladd_goal
  (KPS_SEG_TAC ALL_TAC kps_dbladd_acts ALL_TAC);;
let KPS_DBLADD = new_specification ["p521_kp_ev_dbladd"] KPS_DBLADD_EX;;

(* The final part (pc + 0x299c .. 0x2d30): to affine-free output at res.   *)

let kps_final_goal = kps_seg_goal ""
  (kps_hyp0 ^ " /\\ nonoverlapping (res,216) (word pc,0x2d60) /\\ \
   nonoverlapping (res,216) (sp,16960)")
  "0x299c"
  "read X2 s = word_add sp (word 1392) /\\ \
   read (memory :> bytes64 (word_add sp (word 720))) s = res /\\"
  "word(pc + 0x2d30)" ""
  (kps_frame kps_frame_x kps_frame_q21
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 896),80); \
     memory :> bytes(word_add sp (word 1024),720); \
     memory :> bytes(word_add sp (word 6224),240); \
     memory :> bytes(res,216)");;

let KPS_FINAL_EX = kps_seg_prove kps_final_goal
  (KPS_SEG_TAC ALL_TAC kps_final_acts ALL_TAC);;
let KPS_FINAL = new_specification ["p521_kp_ev_final"] KPS_FINAL_EX;;

(* ========================================================================= *)
(* The loops of the main body. A loop body (one iteration with its back      *)
(* edge) is a segment with an index; the loop theorem has the events         *)
(* ENUMERATEL k of the body events (ENSURES_WHILE_UP2_TAC).                  *)
(* ========================================================================= *)

let KPS_WORD_SUB1 = prove
 (`!i. word_sub (word (i + 1)) (word 1):int64 = word i`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPS_WORD_EQ0_SMALL = prove
 (`!i. i < 2 EXP 64 ==> (word i:int64 = word 0 <=> i = 0) /\
                        (val(word i:int64) = 0 <=> i = 0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; MOD_LT; VAL_WORD_0]);;

(* A down counter k - j (j < k): decrement, and its zero test.              *)

let KPS_CTR = prove
 (`!k j. j < k /\ k < 2 EXP 64
     ==> word_sub (word (k - j)) (word 1):int64 = word (k - (j + 1)) /\
         (val(word (k - (j + 1)):int64) = 0 <=> ~(j + 1 < k)) /\
         (word (k - (j + 1)):int64 = word 0 <=> ~(j + 1 < k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k - j = (k - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[KPS_WORD_SUB1]] THEN
  SUBGOAL_THEN `k - (j + 1) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[KPS_WORD_EQ0_SMALL] THEN ASM_ARITH_TAC);;

let kps_ctr_rule k j =
  let th = SPECL [mk_small_numeral k; j] KPS_CTR in
  let ant = lhand(concl th) in
  fun (asl:(string*thm) list) ->
    MP th (TAC_PROOF((asl,ant), CONJ_TAC THENL
            [FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]));;

let KPS_ADDR2 = prove
 (`!(b:int64) m n. word_add (word_add b (word m)) (word n) = word_add b (word (m + n))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* The conditional PC of a back edge, as word(if c then a else b).          *)

let KPS_COND_WORD = prove
 (`!b x y. (if b then word x else word y):int64 = word(if b then x else y)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let KPS_PC_COND_TAC : tactic =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && kps_is_read_comp `PC` (lhs c) && is_cond(rhs c)
    then GEN_REWRITE_RULE RAND_CONV [KPS_COND_WORD]
          (GEN_REWRITE_RULE (RAND_CONV o TRY_CONV) [COND_SWAP] th)
    else th);;

(* Use a segment theorem in constant form as a big step: e := the current  *)
(* trace, pc sp res scalar point themselves, other variables from insts.   *)

let KPS_BIGSTEP_TAC th insts : tactic = fun (asl,w) ->
  let sv = rand w in
  let sn = fst(dest_var sv) in
  let n = int_of_string(String.sub sn 1 (String.length sn - 1)) in
  let sname' = "s" ^ string_of_int(n+1) in
  let vs = fst(strip_forall(concl th)) in
  let inst v =
    let nm = fst(dest_var v) in
    if nm = "e" then mk_comb(`read events`, sv)
    else if mem nm ["pc";"sp";"res";"scalar";"point"] then v
    else try assoc nm insts
         with Failure _ -> failwith ("KPS_BIGSTEP_TAC: no instance for " ^ nm) in
  let th' = SPECL (map inst vs) th in
  (MP_TAC th' THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
   CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
   ASM_REWRITE_TAC[] THEN
   ARM_BIGSTEP_TAC P521_JSCALARMUL_ALT_EXEC sname' THEN
   KPS_SUBST_E2_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The kp_dbl loop body (pc + 0x25b0 .. the b.ne at pc + 0x2704) for         *)
(* iteration j < 5 (X28 = 5 - j), in its two room phases: X2 = sp + 1392   *)
(* (even j) or sp + 368 (odd j) at the start.                               *)
(* ------------------------------------------------------------------------- *)

let kps_dbl_goal x2a x2b = kps_seg_goal " j"
  ("j < 5 /\\ " ^ kps_hyp0) "0x25b0"
  ("read ZF s = F /\\ read X28 s = word (5 - j) /\\ \
    read X2 s = word_add sp (word " ^ x2a ^ ") /\\")
  "word(if j + 1 < 5 then pc + 0x25b0 else pc + 0x2708)"
  ("read X28 s = word (5 - (j + 1)) /\\ (read ZF s <=> ~(j + 1 < 5)) /\\ \
    read X2 s = word_add sp (word " ^ x2b ^ ") /\\")
  (kps_frame kps_frame_x kps_frame_q21
    "memory :> bytes(sp,720); \
     memory :> bytes(word_add sp (word 1024),2640)");;

let KPS_BACKEDGE_TAC k : tactic = fun (asl,w) ->
  let iv = find (fun t -> is_var t && type_of t = `:num` &&
                          mem (fst(dest_var t)) ["i";"j"]) (frees w) in
  let cth = kps_ctr_rule k iv asl in
  (RULE_ASSUM_TAC(REWRITE_RULE[cth]) THEN KPS_PC_COND_TAC) (asl,w);;

let KPS_DBL0_EX = kps_seg_prove (kps_dbl_goal "1392" "368")
  (KPS_SEG_TAC ALL_TAC (kps_dbl_acts @ [Ss(93,94)]) (KPS_BACKEDGE_TAC 5));;
let KPS_DBL0 = new_specification ["p521_kp_ev_dbl0"] KPS_DBL0_EX;;

let KPS_DBL1_EX = kps_seg_prove (kps_dbl_goal "368" "1392")
  (KPS_SEG_TAC ALL_TAC (kps_dbl_acts @ [Ss(93,94)]) (KPS_BACKEDGE_TAC 5));;
let KPS_DBL1 = new_specification ["p521_kp_ev_dbl1"] KPS_DBL1_EX;;

(* ------------------------------------------------------------------------- *)
(* Loop theorems with ENSURES_WHILE_UP2_TAC.                                 *)
(* ------------------------------------------------------------------------- *)

let KPS_STRIP_EX_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) then STRIP_ASSUME_TAC th else NO_TAC));;

(* The witness of `exists e2. .. /\ e2 = t /\ ..` is t.                     *)

let KPS_E2_WITNESS_TAC : tactic = fun (asl,w) ->
  let v, bod = dest_exists w in
  let c2 = el 1 (conjuncts bod) in
  EXISTS_TAC (rhs c2) (asl,w);;

(* loop goal: forall e pc sp res scalar point. A ==> ensures .. ENUMERATEL. *)
(* inv: the invariant; body_th: the body theorem (index i); pre_fix and    *)
(* post_fix: rewrites before the body big step / before the final state.   *)

let KPS_UP2_TAC k pc1 pc2 inv body_th pre_fix post_fix : tactic =
  REWRITE_TAC[SOME_FLAGS] THEN
  X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC k pc1 pc2 inv THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[WORD_SUB_0] THEN REPEAT CONJ_TAC THEN
    TRY(KPS_E2_WITNESS_TAC THEN
        REWRITE_TAC[ENUMERATEL; APPEND; KPS_MI_NIL] THEN ASM_REWRITE_TAC[]);

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    KPS_STRIP_EX_TAC THEN KPS_SUBST_E2_TAC THEN pre_fix THEN
    KPS_BIGSTEP_TAC body_th ["i", `i:num`] THEN
    ENSURES_FINAL_STATE_TAC THEN post_fix THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(KPS_E2_WITNESS_TAC THEN
        REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;
                    MEMACCESS_INBOUNDS_APPEND] THEN
        ASM_REWRITE_TAC[]) THEN
    TRY ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN KPS_STRIP_EX_TAC THEN KPS_SUBST_E2_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(KPS_E2_WITNESS_TAC THEN ASM_REWRITE_TAC[])];;

let kps_loop_goal hyps pc0 pre pc1 post evs frame =
  parse_term
   ("forall e pc sp res scalar point. " ^ hyps ^
    " ==> ensures arm (\\s. aligned_bytes_loaded s (word pc) " ^
    "p521_jscalarmul_alt_mc /\\ read PC s = word(pc + " ^ pc0 ^ ") /\\ " ^
    "read SP s = sp /\\ " ^ pre ^ " read events s = e) " ^
    "(\\s. read PC s = word(pc + " ^ pc1 ^ ") /\\ " ^ post ^
    " (exists e2. read events s = APPEND e2 e /\\ e2 = " ^ evs ^ " /\\ " ^
    "memaccess_inbounds e2 " ^ kps_regions ^ ")) (" ^ frame ^ ")");;

let kps_inv state evs =
  parse_term
   ("\\i s. read SP s = sp /\\ " ^ state ^
    " (exists e2. read events s = APPEND e2 e /\\ e2 = " ^ evs ^ " /\\ " ^
    "memaccess_inbounds e2 " ^ kps_regions ^ ")");;

(* ------------------------------------------------------------------------- *)
(* One window (pc + 0x2580 .. the b.ne at pc + 0x2998), window index i:     *)
(* the digit at [744] = sp + 6546 + 2 i, the counter [752] = 86 - i.       *)
(* ------------------------------------------------------------------------- *)

let kps_win_frame = kps_frame kps_frame_x kps_frame_q21
  "memory :> bytes(sp,720); \
   memory :> bytes(word_add sp (word 744),16); \
   memory :> bytes(word_add sp (word 1024),2800)";;

let kps_win_body_goal = kps_seg_goal " i"
  ("i < 86 /\\ " ^ kps_hyp0) "0x2580"
  "read X2 s = word_add sp (word 1392) /\\ \
   read (memory :> bytes64 (word_add sp (word 736))) s = \
     word_add sp (word 6720) /\\ \
   read (memory :> bytes64 (word_add sp (word 744))) s = \
     word_add sp (word (6546 + 2 * i)) /\\ \
   read (memory :> bytes64 (word_add sp (word 752))) s = word (86 - i) /\\"
  "word(if i + 1 < 86 then pc + 0x2580 else pc + 0x299c)"
  "read X2 s = word_add sp (word 1392) /\\ \
   read (memory :> bytes64 (word_add sp (word 744))) s = \
     word_add sp (word (6546 + 2 * (i + 1))) /\\ \
   read (memory :> bytes64 (word_add sp (word 752))) s = \
     word (86 - (i + 1)) /\\"
  kps_win_frame;;

let KPS_WIN_BODY_EX = kps_seg_prove kps_win_body_goal
  (META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
   X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN
   KPS_ACTS_TAC kps_winhead_acts THEN
   KPS_BIGSTEP_TAC KPS_DBL0 ["j",`0`] THEN
   KPS_BIGSTEP_TAC KPS_DBL1 ["j",`1`] THEN
   KPS_BIGSTEP_TAC KPS_DBL0 ["j",`2`] THEN
   KPS_BIGSTEP_TAC KPS_DBL1 ["j",`3`] THEN
   KPS_BIGSTEP_TAC KPS_DBL0 ["j",`4`] THEN
   KPS_BIGSTEP_TAC KPS_DBLADD [] THEN
   ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (20--24) THEN
   KPS_BACKEDGE_TAC 86 THEN
   RULE_ASSUM_TAC(REWRITE_RULE[KPS_ADDR2;
     ARITH_RULE `(6546 + 2 * i) + 2 = 6546 + 2 * (i + 1)`]) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (KPS_EVENTS_TAC ORELSE ASM_ARITH_TAC ORELSE ALL_TAC));;
let KPS_WIN_BODY = new_specification ["p521_kp_ev_win"] KPS_WIN_BODY_EX;;

(* The window loop: 86 windows, pc + 0x2580 .. pc + 0x299c.                 *)

let kps_win_state =
  "read X2 s = word_add sp (word 1392) /\\ \
   read (memory :> bytes64 (word_add sp (word 736))) s = \
     word_add sp (word 6720) /\\ \
   read (memory :> bytes64 (word_add sp (word 744))) s = \
     word_add sp (word (6546 + 2 * i)) /\\ \
   read (memory :> bytes64 (word_add sp (word 752))) s = word (86 - i) /\\";;

let KPS_WIN_LOOP = kps_seg_prove
  (kps_loop_goal kps_hyp0 "0x2580"
    "read X2 s = word_add sp (word 1392) /\\ \
     read (memory :> bytes64 (word_add sp (word 736))) s = \
       word_add sp (word 6720) /\\ \
     read (memory :> bytes64 (word_add sp (word 744))) s = \
       word_add sp (word 6546) /\\ \
     read (memory :> bytes64 (word_add sp (word 752))) s = word 86 /\\"
    "0x299c" "read X2 s = word_add sp (word 1392) /\\"
    "ENUMERATEL 86 (p521_kp_ev_win pc sp res scalar point)" kps_win_frame)
  (KPS_UP2_TAC `86` `pc + 0x2580` `pc + 0x299c`
     (kps_inv kps_win_state "ENUMERATEL i (p521_kp_ev_win pc sp res scalar point)")
     KPS_WIN_BODY ALL_TAC ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The recoding loop: digit i < 87 (pc + 0x1b50 .. the b.pl at pc + 0x1bac); *)
(* X3 = 516 - 6 i is the bit position, the word pair read is at             *)
(* sp + 6464 + 8 ((516 - 6 i) DIV 64), the bytes written at sp + 6544 + 2 i. *)
(* ------------------------------------------------------------------------- *)

let KPS_SHL_USHR = prove
 (`!t. t < 2 EXP 64
       ==> word_shl (word_ushr (word t:int64) 6) 3 = word (8 * (t DIV 64))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[word_shl; word_ushr] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `t < 2 EXP 64 ==> t DIV 2 EXP 6 < 2 EXP 64`] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let KPS_RECODE_X3PRE = prove
 (`!i. i < 87 ==> word_sub (word 516) (word (6 * i)):int64 = word (516 - 6 * i)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WORD_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let KPS_RECODE_NF = prove
 (`!i. i < 87
       ==> (ival(word_sub (word (516 - 6 * i)) (word 6):int64) < &0 <=>
            ~(i + 1 < 87))`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let KPS_RECODE_X3 = prove
 (`!i. i < 87
       ==> word_sub (word (516 - 6 * i)) (word 6):int64 =
           word_sub (word 516) (word (6 * (i + 1)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM KPS_RECODE_X3PRE] THEN CONV_TAC WORD_RULE);;

let kps_recode_frame =
  "MAYCHANGE [PC; X3; X5; X7; X8; X9; X10; X11; X12; X13; X14; X15] ,, \
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, \
   MAYCHANGE [memory :> bytes(word_add sp (word 6544),174)]";;

let kps_recode_state =
  "read X3 s = word_sub (word 516) (word (6 * i)) /\\ \
   read X5 s = word_add sp (word (6544 + 2 * i)) /\\ \
   read X6 s = word_add sp (word 6464) /\\";;

let kps_recode_body_goal = kps_seg_goal " i"
  ("i < 87 /\\ " ^ kps_hyp0) "0x1b50"
  kps_recode_state
  "word(if i + 1 < 87 then pc + 0x1b50 else pc + 0x1bb0)"
  "read X3 s = word_sub (word 516) (word (6 * (i + 1))) /\\ \
   read X5 s = word_add sp (word (6544 + 2 * (i + 1))) /\\ \
   read X6 s = word_add sp (word 6464) /\\"
  kps_recode_frame;;

let KPS_RECODE_BODY_EX = kps_seg_prove kps_recode_body_goal
  (META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
   X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_RECODE_X3PRE (ASSUME `i < 87`)]) THEN
   ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--3) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_SHL_USHR
     (MP (ARITH_RULE `i < 87 ==> 516 - 6 * i < 2 EXP 64`) (ASSUME `i < 87`));
     KPS_ADDR2]) THEN
   ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (4--24) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_RECODE_NF (ASSUME `i < 87`)]) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_RECODE_X3 (ASSUME `i < 87`)]) THEN
   KPS_PC_COND_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[KPS_ADDR2;
     ARITH_RULE `(6544 + 2 * i) + 2 = 6544 + 2 * (i + 1)`]) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (KPS_EVENTS_TAC ORELSE ASM_ARITH_TAC ORELSE ALL_TAC));;
let KPS_RECODE_BODY =
  new_specification ["p521_kp_ev_recode"] KPS_RECODE_BODY_EX;;

let KPS_RECODE_LOOP = kps_seg_prove
  (kps_loop_goal kps_hyp0 "0x1b50"
    "read X3 s = word 516 /\\ read X5 s = word_add sp (word 6544) /\\ \
     read X6 s = word_add sp (word 6464) /\\"
    "0x1bb0" ""
    "ENUMERATEL 87 (p521_kp_ev_recode pc sp res scalar point)" kps_recode_frame)
  (KPS_UP2_TAC `87` `pc + 0x1b50` `pc + 0x1bb0`
     (kps_inv kps_recode_state
        "ENUMERATEL i (p521_kp_ev_recode pc sp res scalar point)")
     KPS_RECODE_BODY ALL_TAC ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The forward loop: 15 iterations (pc + 0x1f60 .. the b.ne at pc + 0x2250), *)
(* X28 = sp + 7040 + 640 i.                                                  *)
(* ------------------------------------------------------------------------- *)

let KPS_FWD_X28 = prove
 (`!(sp:int64) i.
     word_add (word_add sp (word ((7040 + 640 * i) + 320))) (word 320) =
     word_add sp (word (7040 + 640 * (i + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let KPS_FWD_ZF = prove
 (`!(sp:int64) i. i < 15
     ==> (val(word_sub (word_add sp (word (7040 + 640 * (i + 1))))
                       (word_add sp (word 16640))) = 0 <=> ~(i + 1 < 15))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add sp a) (word_add sp b):int64 = word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SUBGOAL_THEN `7040 + 640 * (i + 1) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; ARITH_RULE `16640 < 2 EXP 64`] THEN
  ASM_ARITH_TAC);;

let kps_fwd_frame = kps_frame kps_frame_x kps_frame_q17
  "memory :> bytes(sp,720); \
   memory :> bytes(word_add sp (word 1024),720); \
   memory :> bytes(word_add sp (word 4704),400); \
   memory :> bytes(word_add sp (word 7120),9600)";;

let kps_fwd_body_goal = kps_seg_goal " i"
  ("i < 15 /\\ " ^ kps_hyp0) "0x1f60"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word (7040 + 640 * i)) /\\ read ZF s = F /\\"
  "word(if i + 1 < 15 then pc + 0x1f60 else pc + 0x2254)"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word (7040 + 640 * (i + 1))) /\\ \
   (read ZF s <=> ~(i + 1 < 15)) /\\"
  kps_fwd_frame;;

let KPS_FWD_BODY_EX = kps_seg_prove kps_fwd_body_goal
  (KPS_SEG_TAC ALL_TAC (kps_fwd_acts @ [Ss(203,207)])
    (RULE_ASSUM_TAC(REWRITE_RULE[KPS_FWD_X28]) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_FWD_ZF (ASSUME `i < 15`)]) THEN
     KPS_PC_COND_TAC THEN
     RULE_ASSUM_TAC(REWRITE_RULE[KPS_ADDR2])));;
let KPS_FWD_BODY = new_specification ["p521_kp_ev_fwd"] KPS_FWD_BODY_EX;;

let KPS_FWD_LOOP = kps_seg_prove
  (kps_loop_goal kps_hyp0 "0x1f60"
    "read X2 s = word_add sp (word 368) /\\ \
     read X28 s = word_add sp (word 7040) /\\ read ZF s = F /\\"
    "0x2254"
    "read X2 s = word_add sp (word 368) /\\ \
     read X28 s = word_add sp (word 16640) /\\"
    "ENUMERATEL 15 (p521_kp_ev_fwd pc sp res scalar point)" kps_fwd_frame)
  (KPS_UP2_TAC `15` `pc + 0x1f60` `pc + 0x2254`
     (kps_inv
       "read X2 s = word_add sp (word 368) /\\ \
        read X28 s = word_add sp (word (7040 + 640 * i)) /\\ \
        (read ZF s <=> ~(i < 15)) /\\"
       "ENUMERATEL i (p521_kp_ev_fwd pc sp res scalar point)")
     KPS_FWD_BODY ALL_TAC ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The backward loop: 32 iterations (pc + 0x22d0 .. the b.ne at pc + 0x2358),*)
(* entry 31 - i, X28 = sp + 6720 + 320 (31 - i) at the start.               *)
(* ------------------------------------------------------------------------- *)

let KPS_BWD_TM160 = prove
 (`!(sp:int64) j. word_sub (word_add sp (word (6720 + 320 * j))) (word 160) =
                  word_add sp (word (6560 + 320 * j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `6720 + 320 * j = (6560 + 320 * j) + 160`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPS_BWD_X28 = prove
 (`!(sp:int64) j. word_sub (word_add sp (word (6720 + 320 * j))) (word 320) =
                  word_add sp (word (6400 + 320 * j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `6720 + 320 * j = (6400 + 320 * j) + 320`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let KPS_BWD_ZF = prove
 (`!(sp:int64) i. i < 32
     ==> (val(word_sub (word_add sp (word (6400 + 320 * (31 - i))))
                       (word_add sp (word 6400))) = 0 <=> ~(i + 1 < 32))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add sp a) (word_add sp b):int64 = word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SUBGOAL_THEN `6400 + 320 * (31 - i) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; ARITH_RULE `6400 < 2 EXP 64`] THEN
  ASM_ARITH_TAC);;

let kps_bwd_frame = kps_frame kps_frame_x kps_frame_q17
  "memory :> bytes(sp,720); \
   memory :> bytes(word_add sp (word 1024),720); \
   memory :> bytes(word_add sp (word 5104),240); \
   memory :> bytes(word_add sp (word 6720),10240)";;

let kps_bwd_body_goal = kps_seg_goal " i"
  ("i < 32 /\\ " ^ kps_hyp0) "0x22d0"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word (6720 + 320 * (31 - i))) /\\ \
   read ZF s = F /\\"
  "word(if i + 1 < 32 then pc + 0x22d0 else pc + 0x235c)"
  "read X2 s = word_add sp (word 368) /\\ \
   read X28 s = word_add sp (word (6400 + 320 * (31 - i))) /\\ \
   (read ZF s <=> ~(i + 1 < 32)) /\\"
  kps_bwd_frame;;

let KPS_BWD_BODY_EX = kps_seg_prove kps_bwd_body_goal
  (META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
   X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN
   KPS_ACTS_TAC [Ss(1,11); Sc("rr",12); Ss(13,20); Sc("rrt",21);
                 Ss(22,27); Sc("rr",28); Ss(29,33)] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[KPS_BWD_TM160]) THEN
   KPS_ACTS_TAC [Sc("rr",34); Ss(35,39)] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[KPS_BWD_X28]) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KPS_BWD_ZF (ASSUME `i < 32`)]) THEN
   KPS_PC_COND_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[KPS_ADDR2]) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (KPS_EVENTS_TAC ORELSE ASM_ARITH_TAC ORELSE ALL_TAC));;
let KPS_BWD_BODY = new_specification ["p521_kp_ev_bwd"] KPS_BWD_BODY_EX;;

let KPS_BWD_LOOP = kps_seg_prove
  (kps_loop_goal kps_hyp0 "0x22d0"
    "read X2 s = word_add sp (word 368) /\\ \
     read X28 s = word_add sp (word 16640) /\\ read ZF s = F /\\"
    "0x235c" "read X2 s = word_add sp (word 368) /\\"
    "ENUMERATEL 32 (p521_kp_ev_bwd pc sp res scalar point)" kps_bwd_frame)
  (KPS_UP2_TAC `32` `pc + 0x22d0` `pc + 0x235c`
     (kps_inv
       "read X2 s = word_add sp (word 368) /\\ \
        read X28 s = word_add sp (word (6400 + 320 * (32 - i))) /\\ \
        (read ZF s <=> ~(i < 32)) /\\"
       "ENUMERATEL i (p521_kp_ev_bwd pc sp res scalar point)")
     KPS_BWD_BODY
     (RULE_ASSUM_TAC(REWRITE_RULE[MP (ARITH_RULE
        `i < 32 ==> 6400 + 320 * (32 - i) = 6720 + 320 * (31 - i)`)
        (ASSUME `i < 32`)]))
     (REWRITE_TAC[ARITH_RULE `32 - (i + 1) = 31 - i`]));;

(* ========================================================================= *)
(* The main body (pc + 0x17fc .. pc + 0x2d30) as one SAFE-style theorem      *)
(* (event constant p521_kp_ev_core), lifted to the stack window of the       *)
(* subroutine, and the SAFE theorem of the subroutine itself.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The main body: the segments and loops in sequence.                        *)
(* ------------------------------------------------------------------------- *)

let kps_core_frame = kps_frame kps_frame_x kps_frame_q31
  "memory :> bytes(res,216); memory :> bytes(sp,16960)";;

let kps_core_goal = kps_seg_goal ""
  (kps_hyp0 ^ " /\\ nonoverlapping (res,216) (word pc,0x2d60) /\\ \
   nonoverlapping (res,216) (sp,16960)")
  "0x17fc" "read X0 s = res /\\ read X1 s = scalar /\\ read X2 s = point /\\"
  "word(pc + 0x2d30)" "" kps_core_frame;;

let KPS_CORE_EX = kps_seg_prove kps_core_goal
  (META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
   X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN
   KPS_BIGSTEP_TAC KPS_INPUT [] THEN
   KPS_BIGSTEP_TAC KPS_SCAL [] THEN
   KPS_BIGSTEP_TAC KPS_RECODE_LOOP [] THEN
   KPS_BIGSTEP_TAC KPS_TINIT [] THEN
   KPS_BIGSTEP_TAC KPS_FWD_LOOP [] THEN
   KPS_BIGSTEP_TAC KPS_TMID [] THEN
   KPS_BIGSTEP_TAC KPS_BWD_LOOP [] THEN
   KPS_BIGSTEP_TAC KPS_TPOST [] THEN
   KPS_BIGSTEP_TAC KPS_WIN_LOOP [] THEN
   KPS_BIGSTEP_TAC KPS_FINAL [] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (KPS_EVENTS_TAC ORELSE ASM_ARITH_TAC ORELSE ALL_TAC));;
let KPS_CORE = new_specification ["p521_kp_ev_core"] KPS_CORE_EX;;

(* ------------------------------------------------------------------------- *)
(* The main body with its accesses and frame inside the stack window         *)
(* [stackpointer - 19152, stackpointer) (the frame [sp, sp + 16960) lies in  *)
(* [stackpointer - 19152, stackpointer - 160), see KPM_SPFRAME).              *)
(* ------------------------------------------------------------------------- *)

let KPS_ENSURES_WEAKEN = prove
 (`!(step:A->A->bool) P Q C.
     ensures step P Q C
     ==> !Q' C'. (!s. Q s ==> Q' s) /\ C subsumed C'
                 ==> ensures step P Q' C'`,
  MESON_TAC[ENSURES_POSTCONDITION_THM; ENSURES_FRAME_SUBSUMED]);;

let KPS_CORE2 = prove
 (`!e res scalar point pc stackpointer sp.
    aligned 2048 sp /\
    contained (sp,16960) (word_sub stackpointer (word 19152),18992) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (word pc,0x2d60) /\
    nonoverlapping (word_sub stackpointer (word 19152),19152) (res,216) /\
    nonoverlapping (res,216) (word pc,0x2d60)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
          read PC s = word(pc + 0x17fc) /\
          read SP s = sp /\
          read X0 s = res /\ read X1 s = scalar /\ read X2 s = point /\
          read events s = e)
     (\s. read PC s = word(pc + 0x2d30) /\
          (exists e2.
             read events s = APPEND e2 e /\
             e2 = p521_kp_ev_core pc sp res scalar point /\
             memaccess_inbounds e2
              [scalar,72; point,216; res,216;
               word_sub stackpointer (word 19152),19152]
              [res,216; word_sub stackpointer (word 19152),19152]))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                 X28; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(res,216);
                 memory :> bytes(word_sub stackpointer (word 19152),18992)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `contained (sp:int64,16960) (word_sub stackpointer (word 19152),19152)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `contained (sp:int64,16960) (word_sub stackpointer (word 19152),18992)` THEN
    REWRITE_TAC[contained] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTAINED_MODULO_TRANS)) THEN
    REWRITE_TAC[CONTAINED_MODULO_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:uarch_event list`; `pc:num`; `sp:int64`; `res:int64`;
                `scalar:int64`; `point:int64`] KPS_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC KPM_NONOV_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word 19152):int64`; `19152`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP KPS_ENSURES_WEAKEN) THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p521_kp_ev_core pc sp res scalar point` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `memaccess_inbounds (e2:uarch_event list)
                  [scalar,72; point,216; res,216; sp,16960]
                  [res,216; sp,16960]` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
    REWRITE_TAC[ALL; EX] THEN REPEAT CONJ_TAC THEN
    KPS_DISJ_TAC (FIRST_ASSUM ACCEPT_TAC ORELSE KPS_CONTAINED_TAC);
    REWRITE_TAC[MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    RULE_ASSUM_TAC(REWRITE_RULE[contained]) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The subroutine: entry stub `b 17c0`, prologue (saves at stackpointer -    *)
(* 160, frame realignment), the main body (KPS_CORE2), epilogue, ret.        *)
(* ------------------------------------------------------------------------- *)

let kps_safe_goal =
 `exists f_events. forall e res scalar point pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 19152),19152))
            [(word pc,0x2d60); (res,216); (scalar,72); (point,216)] /\
        nonoverlapping (res,216) (word pc,0x2d60)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p521_jscalarmul_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar point res pc
                            (word_sub stackpointer (word 19152))
                            returnaddress /\
                         memaccess_inbounds e2
                         [scalar,72; point,216; res,216;
                            (word_sub stackpointer (word 19152)),19152]
                         [res,216;
                            (word_sub stackpointer (word 19152)),19152]))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                  memory :> bytes(word_sub stackpointer (word 19152),19152)])`;;

(* The events of the subroutine: the prologue stores and epilogue loads are *)
(* at stackpointer - 160 + k, i.e. at (stackpointer - 19152) + 18992 + k.   *)

let kps_wrap_base = `word_sub stackpointer (word 19152):int64`;;

let rec kps_wrap_off t =
  if t = `stackpointer:int64` then num 0 else
  match t with
    Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k)) ->
      kps_wrap_off x +/ dest_numeral k
  | Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),k)) ->
      kps_wrap_off x -/ dest_numeral k
  | _ -> failwith "kps_wrap_off";;

(* contained_modulo (2 EXP 64) (val a,n) (val (stackpointer - 19152),m).    *)

let KPS_WRAP_CM_TAC : tactic = fun (asl,w) ->
  let r1, r2 = dest_comb w in
  let a, n = dest_pair(rand r1) and b, m = dest_pair r2 in
  let a = rand a and b = rand b in
  if b <> kps_wrap_base then failwith "KPS_WRAP_CM_TAC" else
  let kt = mk_numeral(kps_wrap_off a +/ num 19152) in
  let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`, b),
                   mk_comb(`word:num->int64`, kt)) in
  let eqth = WORD_RULE (mk_eq(a, a')) in
  (GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV o RAND_CONV) [eqth] THEN
   MATCH_MP_TAC(ISPECL [b; kt; n; m] KPS_CM_OFF) THEN
   CONV_TAC NUM_REDUCE_CONV) (asl,w);;

let KPS_WRAP_MI_ONE_TAC : tactic = fun (asl,w) ->
  match lhand(rator w) with
    Comb(Comb(Const("CONS",_),_),Const("NIL",_)) ->
      (REWRITE_TAC[memaccess_inbounds; ALL; EX] THEN
       KPS_DISJ_TAC KPS_WRAP_CM_TAC) (asl,w)
  | Const("NIL",_) -> REWRITE_TAC[memaccess_inbounds; ALL] (asl,w)
  | _ -> FIRST_ASSUM ACCEPT_TAC (asl,w);;

(* e2 = f_events scalar point res pc (stackpointer - 19152) returnaddress:  *)
(* f_events is the trace with stackpointer written as b + 19152.            *)

let KPS_WORD_SUB_ADD = WORD_RULE `word_add (word_sub x y) y:int64 = x`;;

let KPS_WRAP_F_TAC : tactic = fun (asl,w) ->
  let l, r = dest_eq w in
  let f, args = strip_comb r in
  let bv = `kps_wrap_b:int64` in
  let body = subst [mk_comb(mk_comb(`word_add:int64->int64->int64`, bv),
                            `word 19152:int64`), `stackpointer:int64`] l in
  let lam = list_mk_abs([`scalar:int64`; `point:int64`; `res:int64`; `pc:num`;
                         bv; `returnaddress:int64`], body) in
  let th = prove(mk_eq(l, list_mk_comb(lam, args)),
                 CONV_TAC(RAND_CONV(DEPTH_CONV BETA_CONV)) THEN
                 REWRITE_TAC[KPS_WORD_SUB_ADD]) in
  UNIFY_ACCEPT_TAC [f] th (asl,w);;

let KPS_WRAP_EVENTS_TAC : tactic = fun (asl,w) ->
  let _, bod = dest_exists w in
  let c1 = hd(conjuncts bod) in
  let ev = lhand c1 and e = rand(rand c1) in
  let t = if kps_is_read_comp `events` ev then
            rhs(concl(find (fun th -> let c = concl th in is_eq c && lhs c = ev)
                           (map snd asl)))
          else ev in
  (EXISTS_TAC (kps_prefix e t) THEN
   CONJ_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
     CONJ_TAC THENL
      [KPS_WRAP_F_TAC;
       CONV_TAC KPS_MI_SPLIT_CONV THEN REPEAT CONJ_TAC THEN
       KPS_WRAP_MI_ONE_TAC]]) (asl,w);;

(* The statement is the one that mk_safety_spec generates from the           *)
(* signature and the correctness theorem, checked by ASSERT_CONCL_TAC.       *)

needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p521_jscalarmul_alt" subroutine_signatures)
    P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT
    P521_JSCALARMUL_ALT_EXEC;;

let P521_JSCALARMUL_ALT_SUBROUTINE_SAFE = time prove
 (kps_safe_goal,
  ASSERT_CONCL_TAC full_spec THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  X_GEN_TAC `e:uarch_event list` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`; `D8`; `D9`; `D10`; `D11`; `D12`; `D13`; `D14`; `D15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KPM_SPFRAME) THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (1--16) THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
   (SPECL [`read events s16`; `res:int64`; `scalar:int64`; `point:int64`;
           `pc:num`; `stackpointer:int64`; kpm_spframe_tm] KPS_CORE2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMUL_ALT_EXEC "s17" THEN KPS_SUBST_E2_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMUL_ALT_EXEC (18--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[KPM_DQD] THEN
  REPEAT CONJ_TAC THEN
  FIRST [KPS_WRAP_EVENTS_TAC; CONV_TAC WORD_RULE THEN NO_TAC;
         KPM_SAVE_FRAME_TAC]);;
