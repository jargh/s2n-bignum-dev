(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kP leaves kp_leaf_rr and kp_leaf_ss (the field multiplications of the *)
(* variable-point scalar multiplications p521_jscalarmul_alt and             *)
(* p521_jscalarmuldouble_VARIABLE_TIME_alt), each about its own literal      *)
(* machine code at any pc, with their correctness and safety theorems, and   *)
(* the machine-independent mathematics of the two scalar multiplications:    *)
(* the field-operation chains of the code as exact functions, the matching   *)
(* of the callee facts against them, the windowed signed-digit recoding and  *)
(* the group-level results P521_KP_RESULT and P521_KPVT_RESULT.              *)
(* ========================================================================= *)

needs "arm/proofs/utils/p521_hybrid_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The kp leaves.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The machine code of the kp leaves.                                        *)
(* ------------------------------------------------------------------------- *)

(* Machine code of the kp leaves as literal byte lists (from 32-bit words). *)

let p521_kp_define_mc name (ops:int list) =
  let n = List.length ops in
  let bs = Bytes.create (4 * n) in
  List.iteri (fun i op ->
      for j = 0 to 3 do
        Bytes.set bs (4 * i + j) (Char.chr ((op lsr (8 * j)) land 255))
      done) ops;
  define_word_list name (term_of_bytes bs);;

(* p521_hyb_kp_leaf_rr_mc: 398 instructions (1592 bytes) at .text 0x40 of p521_jscalarmul_alt.o *)
(* and 0x7c0 of p521_jscalarmuldouble_VARIABLE_TIME_alt.o (checked identical). *)

let p521_hyb_kp_leaf_rr_mc = p521_kp_define_mc "p521_hyb_kp_leaf_rr_mc"
[
  0xd2760043;      (* eor x3, x2, #0x400 *)
  0xa9401825;      (* ldp x5, x6, [x1] *)
  0xad749865;      (* ldp q5, q6, [x3, #-368] *)
  0xa9412027;      (* ldp x7, x8, [x1, #16] *)
  0xa9422829;      (* ldp x9, x10, [x1, #32] *)
  0xad75a067;      (* ldp q7, q8, [x3, #-336] *)
  0xa943302b;      (* ldp x11, x12, [x1, #48] *)
  0xf9402021;      (* ldr x1, [x1, #64] *)
  0xad76a869;      (* ldp q9, q10, [x3, #-304] *)
  0xa940380d;      (* ldp x13, x14, [x0] *)
  0xa941400f;      (* ldp x15, x16, [x0, #16] *)
  0xad77b06b;      (* ldp q11, q12, [x3, #-272] *)
  0xa9424c11;      (* ldp x17, x19, [x0, #32] *)
  0x3cd1006d;      (* ldur q13, [x3, #-240] *)
  0xa9435414;      (* ldp x20, x21, [x0, #48] *)
  0xf9402000;      (* ldr x0, [x0, #64] *)
  0x6f7a04a5;      (* ushr v5.2d, v5.2d, #6 *)
  0x9b057db6;      (* mul x22, x13, x5 *)
  0x9bc57db7;      (* umulh x23, x13, x5 *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x9b067dd8;      (* mul x24, x14, x6 *)
  0x9bc67dd9;      (* umulh x25, x14, x6 *)
  0x6f7a04e7;      (* ushr v7.2d, v7.2d, #6 *)
  0xa9296056;      (* stp x22, x24, [x2, #-368] *)
  0xa92a6457;      (* stp x23, x25, [x2, #-352] *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x9b077df6;      (* mul x22, x15, x7 *)
  0x9bc77df7;      (* umulh x23, x15, x7 *)
  0x6f7a0529;      (* ushr v9.2d, v9.2d, #6 *)
  0x9b087e18;      (* mul x24, x16, x8 *)
  0x9bc87e19;      (* umulh x25, x16, x8 *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0xa92b6056;      (* stp x22, x24, [x2, #-336] *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0xa92c6457;      (* stp x23, x25, [x2, #-320] *)
  0x9b097e36;      (* mul x22, x17, x9 *)
  0x4eec856b;      (* add v11.2d, v11.2d, v12.2d *)
  0x9bc97e37;      (* umulh x23, x17, x9 *)
  0x9b0a7e78;      (* mul x24, x19, x10 *)
  0x6ef745ae;      (* ushl v14.2d, v13.2d, v23.2d *)
  0x9bca7e79;      (* umulh x25, x19, x10 *)
  0xa92d6056;      (* stp x22, x24, [x2, #-304] *)
  0x4ef9bdce;      (* addp v14.2d, v14.2d, v25.2d *)
  0xa92e6457;      (* stp x23, x25, [x2, #-288] *)
  0x9b0b7e96;      (* mul x22, x20, x11 *)
  0x4ed979ad;      (* zip2 v13.2d, v13.2d, v25.2d *)
  0x9bcb7e97;      (* umulh x23, x20, x11 *)
  0x9b0c7eb8;      (* mul x24, x21, x12 *)
  0x4eee856b;      (* add v11.2d, v11.2d, v14.2d *)
  0x9bcc7eb9;      (* umulh x25, x21, x12 *)
  0xa92f6056;      (* stp x22, x24, [x2, #-272] *)
  0x4eeb852f;      (* add v15.2d, v9.2d, v11.2d *)
  0xa9306457;      (* stp x23, x25, [x2, #-256] *)
  0x4ee984e7;      (* add v7.2d, v7.2d, v9.2d *)
  0x9b017c16;      (* mul x22, x0, x1 *)
  0x9bc17c17;      (* umulh x23, x0, x1 *)
  0x4eeb84e7;      (* add v7.2d, v7.2d, v11.2d *)
  0xa9315c56;      (* stp x22, x23, [x2, #-240] *)
  0xcb0001d6;      (* sub x22, x14, x0 *)
  0x4ee784a5;      (* add v5.2d, v5.2d, v7.2d *)
  0xcb0100d7;      (* sub x23, x6, x1 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4ee5bca9;      (* addp v9.2d, v5.2d, v5.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6e1940a5;      (* ext v5.16b, v5.16b, v25.16b, #8 *)
  0xcb140237;      (* sub x23, x17, x20 *)
  0xcb0b0139;      (* sub x25, x9, x11 *)
  0x4ee58525;      (* add v5.2d, v9.2d, v5.2d *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x4efb84a5;      (* add v5.2d, v5.2d, v27.2d *)
  0xa9326858;      (* stp x24, x26, [x2, #-224] *)
  0xa9335c56;      (* stp x22, x23, [x2, #-208] *)
  0x4ee784a7;      (* add v7.2d, v5.2d, v7.2d *)
  0xcb1501f6;      (* sub x22, x15, x21 *)
  0x4ee684e6;      (* add v6.2d, v7.2d, v6.2d *)
  0xcb0c00f7;      (* sub x23, x7, x12 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4eef84a7;      (* add v7.2d, v5.2d, v15.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0xcb0001f7;      (* sub x23, x15, x0 *)
  0xcb0100f9;      (* sub x25, x7, x1 *)
  0x4eeb84a8;      (* add v8.2d, v5.2d, v11.2d *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x4eea8508;      (* add v8.2d, v8.2d, v10.2d *)
  0xa9346858;      (* stp x24, x26, [x2, #-192] *)
  0xa9355c56;      (* stp x22, x23, [x2, #-176] *)
  0x4eee84a9;      (* add v9.2d, v5.2d, v14.2d *)
  0xcb140216;      (* sub x22, x16, x20 *)
  0xcb0b0117;      (* sub x23, x8, x11 *)
  0x4eec8529;      (* add v9.2d, v9.2d, v12.2d *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4efa8529;      (* add v9.2d, v9.2d, v26.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x4ed938a5;      (* zip1 v5.2d, v5.2d, v25.2d *)
  0xcb150217;      (* sub x23, x16, x21 *)
  0xcb0c0119;      (* sub x25, x8, x12 *)
  0x4eed84a5;      (* add v5.2d, v5.2d, v13.2d *)
  0xd37ffb39;      (* lsl x25, x25, #1 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x4f7d1406;      (* ssra v6.2d, v0.2d, #3 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa9366858;      (* stp x24, x26, [x2, #-160] *)
  0x4f7d1427;      (* ssra v7.2d, v1.2d, #3 *)
  0xa9375c56;      (* stp x22, x23, [x2, #-144] *)
  0xcb130236;      (* sub x22, x17, x19 *)
  0x4f7d1448;      (* ssra v8.2d, v2.2d, #3 *)
  0xcb0a0137;      (* sub x23, x9, x10 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4f7d1469;      (* ssra v9.2d, v3.2d, #3 *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x4f7d1485;      (* ssra v5.2d, v4.2d, #3 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xcb0e01b7;      (* sub x23, x13, x14 *)
  0xad492c6a;      (* ldp q10, q11, [x3, #288] *)
  0xcb0600b9;      (* sub x25, x5, x6 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0xad4a346c;      (* ldp q12, q13, [x3, #320] *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa9386858;      (* stp x24, x26, [x2, #-128] *)
  0x6f7a054a;      (* ushr v10.2d, v10.2d, #6 *)
  0xa9395c56;      (* stp x22, x23, [x2, #-112] *)
  0xcb0f01b6;      (* sub x22, x13, x15 *)
  0x6f7a158a;      (* usra v10.2d, v12.2d, #6 *)
  0xcb0700b7;      (* sub x23, x5, x7 *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xcb150277;      (* sub x23, x19, x21 *)
  0x4eebbd4a;      (* addp v10.2d, v10.2d, v11.2d *)
  0xcb0c0159;      (* sub x25, x10, x12 *)
  0xd37ffb39;      (* lsl x25, x25, #1 *)
  0xad79306b;      (* ldp q11, q12, [x3, #-224] *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa93a6858;      (* stp x24, x26, [x2, #-96] *)
  0xad7a386d;      (* ldp q13, q14, [x3, #-192] *)
  0xa93b5c56;      (* stp x22, x23, [x2, #-80] *)
  0xcb000216;      (* sub x22, x16, x0 *)
  0x6f7a15ab;      (* usra v11.2d, v13.2d, #6 *)
  0xcb010117;      (* sub x23, x8, x1 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xad7b346b;      (* ldp q11, q13, [x3, #-160] *)
  0xcb000237;      (* sub x23, x17, x0 *)
  0xcb010139;      (* sub x25, x9, x1 *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xad7c406f;      (* ldp q15, q16, [x3, #-128] *)
  0xa93c6858;      (* stp x24, x26, [x2, #-64] *)
  0x6f7a15eb;      (* usra v11.2d, v15.2d, #6 *)
  0xa93d5c56;      (* stp x22, x23, [x2, #-48] *)
  0xcb150236;      (* sub x22, x17, x21 *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0xcb0c0137;      (* sub x23, x9, x12 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0xad7d3c6b;      (* ldp q11, q15, [x3, #-96] *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6f7a156c;      (* usra v12.2d, v11.2d, #6 *)
  0xcb1001b7;      (* sub x23, x13, x16 *)
  0xcb0800b9;      (* sub x25, x5, x8 *)
  0xad7e446b;      (* ldp q11, q17, [x3, #-64] *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x6f7a156e;      (* usra v14.2d, v11.2d, #6 *)
  0xa93e6858;      (* stp x24, x26, [x2, #-32] *)
  0xa93f5c56;      (* stp x22, x23, [x2, #-16] *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0xcb140276;      (* sub x22, x19, x20 *)
  0xcb0b0157;      (* sub x23, x10, x11 *)
  0x6eeb84e7;      (* sub v7.2d, v7.2d, v11.2d *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0xad7f306b;      (* ldp q11, q12, [x3, #-32] *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6f7a156d;      (* usra v13.2d, v11.2d, #6 *)
  0xcb0f01d7;      (* sub x23, x14, x15 *)
  0xcb0700d9;      (* sub x25, x6, x7 *)
  0xad40386b;      (* ldp q11, q14, [x3] *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x6f7a1570;      (* usra v16.2d, v11.2d, #6 *)
  0xa9006858;      (* stp x24, x26, [x2] *)
  0xa9015c56;      (* stp x22, x23, [x2, #16] *)
  0x4ef085ab;      (* add v11.2d, v13.2d, v16.2d *)
  0xcb1001d6;      (* sub x22, x14, x16 *)
  0xcb0800d7;      (* sub x23, x6, x8 *)
  0x6eeb84e7;      (* sub v7.2d, v7.2d, v11.2d *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0xad41346b;      (* ldp q11, q13, [x3, #32] *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6f7a156f;      (* usra v15.2d, v11.2d, #6 *)
  0xcb000297;      (* sub x23, x20, x0 *)
  0xcb010179;      (* sub x25, x11, x1 *)
  0xad42406b;      (* ldp q11, q16, [x3, #64] *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x6f7a1571;      (* usra v17.2d, v11.2d, #6 *)
  0xa9026858;      (* stp x24, x26, [x2, #32] *)
  0xa9035c56;      (* stp x22, x23, [x2, #48] *)
  0x4ef185eb;      (* add v11.2d, v15.2d, v17.2d *)
  0xcb1101b6;      (* sub x22, x13, x17 *)
  0xcb0900b7;      (* sub x23, x5, x9 *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xad433c6b;      (* ldp q11, q15, [x3, #96] *)
  0xcb1301b7;      (* sub x23, x13, x19 *)
  0xcb0a00b9;      (* sub x25, x5, x10 *)
  0x6f7a156c;      (* usra v12.2d, v11.2d, #6 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0xad44446b;      (* ldp q11, q17, [x3, #128] *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa9046858;      (* stp x24, x26, [x2, #64] *)
  0x6f7a156e;      (* usra v14.2d, v11.2d, #6 *)
  0xa9055c56;      (* stp x22, x23, [x2, #80] *)
  0xcb000276;      (* sub x22, x19, x0 *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0xcb010157;      (* sub x23, x10, x1 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xad45306b;      (* ldp q11, q12, [x3, #160] *)
  0xcb1101d7;      (* sub x23, x14, x17 *)
  0xcb0900d9;      (* sub x25, x6, x9 *)
  0x6f7a156d;      (* usra v13.2d, v11.2d, #6 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xad46386b;      (* ldp q11, q14, [x3, #192] *)
  0xa9066858;      (* stp x24, x26, [x2, #96] *)
  0xa9075c56;      (* stp x22, x23, [x2, #112] *)
  0x6f7a1570;      (* usra v16.2d, v11.2d, #6 *)
  0xcb150296;      (* sub x22, x20, x21 *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0xcb0c0177;      (* sub x23, x11, x12 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4ef085ac;      (* add v12.2d, v13.2d, v16.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6eec8529;      (* sub v9.2d, v9.2d, v12.2d *)
  0xcb1001f7;      (* sub x23, x15, x16 *)
  0xcb0800f9;      (* sub x25, x7, x8 *)
  0xad47346c;      (* ldp q12, q13, [x3, #224] *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x6f7a158f;      (* usra v15.2d, v12.2d, #6 *)
  0xa9086858;      (* stp x24, x26, [x2, #128] *)
  0xa9095c56;      (* stp x22, x23, [x2, #144] *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0xcb1401b6;      (* sub x22, x13, x20 *)
  0xcb0b00b7;      (* sub x23, x5, x11 *)
  0xad48346c;      (* ldp q12, q13, [x3, #256] *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x6f7a1591;      (* usra v17.2d, v12.2d, #6 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xcb1501b7;      (* sub x23, x13, x21 *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0xcb0c00b9;      (* sub x25, x5, x12 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x4ef185ec;      (* add v12.2d, v15.2d, v17.2d *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa90a6858;      (* stp x24, x26, [x2, #160] *)
  0x6eec8529;      (* sub v9.2d, v9.2d, v12.2d *)
  0xa90b5c56;      (* stp x22, x23, [x2, #176] *)
  0xcb0002b6;      (* sub x22, x21, x0 *)
  0x4eca796c;      (* zip2 v12.2d, v11.2d, v10.2d *)
  0xcb010197;      (* sub x23, x12, x1 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x6ef8458c;      (* ushl v12.2d, v12.2d, v24.2d *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x6eec84c6;      (* sub v6.2d, v6.2d, v12.2d *)
  0xcb1401d7;      (* sub x23, x14, x20 *)
  0x4eea856a;      (* add v10.2d, v11.2d, v10.2d *)
  0xcb0b00d9;      (* sub x25, x6, x11 *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0xa90c6858;      (* stp x24, x26, [x2, #192] *)
  0x4e3f1cca;      (* and v10.16b, v6.16b, v31.16b *)
  0xa90d5c56;      (* stp x22, x23, [x2, #208] *)
  0xcb1301d6;      (* sub x22, x14, x19 *)
  0x4e3f1ceb;      (* and v11.16b, v7.16b, v31.16b *)
  0xcb0a00d7;      (* sub x23, x6, x10 *)
  0xd37ffaf7;      (* lsl x23, x23, #1 *)
  0x4e3f1d0c;      (* and v12.16b, v8.16b, v31.16b *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0x4e3e1d2d;      (* and v13.16b, v9.16b, v30.16b *)
  0xcb1301f7;      (* sub x23, x15, x19 *)
  0xcb0a00f9;      (* sub x25, x7, x10 *)
  0x4e3d1cae;      (* and v14.16b, v5.16b, v29.16b *)
  0x9b197efa;      (* mul x26, x23, x25 *)
  0x9b597ef7;      (* smulh x23, x23, x25 *)
  0x6f4604c6;      (* ushr v6.2d, v6.2d, #58 *)
  0xa90e6858;      (* stp x24, x26, [x2, #224] *)
  0x6f4604e7;      (* ushr v7.2d, v7.2d, #58 *)
  0xa90f5c56;      (* stp x22, x23, [x2, #240] *)
  0xcb1101f6;      (* sub x22, x15, x17 *)
  0x6f460508;      (* ushr v8.2d, v8.2d, #58 *)
  0xcb0900f7;      (* sub x23, x7, x9 *)
  0x9b177ed8;      (* mul x24, x22, x23 *)
  0x6efc4529;      (* ushl v9.2d, v9.2d, v28.2d *)
  0x9b577ed6;      (* smulh x22, x22, x23 *)
  0xcb110211;      (* sub x17, x16, x17 *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0xcb090109;      (* sub x9, x8, x9 *)
  0x9b097e37;      (* mul x23, x17, x9 *)
  0x6e054125;      (* ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b497e29;      (* smulh x9, x17, x9 *)
  0xa9105c58;      (* stp x24, x23, [x2, #256] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0xa9112456;      (* stp x22, x9, [x2, #272] *)
  0xcb0001a0;      (* sub x0, x13, x0 *)
  0x4ee68566;      (* add v6.2d, v11.2d, v6.2d *)
  0xcb0100a1;      (* sub x1, x5, x1 *)
  0x4ee78587;      (* add v7.2d, v12.2d, v7.2d *)
  0x9b017c05;      (* mul x5, x0, x1 *)
  0x9b417c00;      (* smulh x0, x0, x1 *)
  0x4ee885a8;      (* add v8.2d, v13.2d, v8.2d *)
  0xcb1501c1;      (* sub x1, x14, x21 *)
  0xcb0c00c6;      (* sub x6, x6, x12 *)
  0x4ee985c9;      (* add v9.2d, v14.2d, v9.2d *)
  0xd37ff8c6;      (* lsl x6, x6, #1 *)
  0x9b067c29;      (* mul x9, x1, x6 *)
  0x4f4354a5;      (* shl v5.2d, v5.2d, #3 *)
  0x9b467c21;      (* smulh x1, x1, x6 *)
  0xa9122445;      (* stp x5, x9, [x2, #288] *)
  0x4f4354c6;      (* shl v6.2d, v6.2d, #3 *)
  0xa9130440;      (* stp x0, x1, [x2, #304] *)
  0xcb130200;      (* sub x0, x16, x19 *)
  0x4f4354e7;      (* shl v7.2d, v7.2d, #3 *)
  0xcb0a0101;      (* sub x1, x8, x10 *)
  0xd37ff821;      (* lsl x1, x1, #1 *)
  0x4f435508;      (* shl v8.2d, v8.2d, #3 *)
  0x9b017c05;      (* mul x5, x0, x1 *)
  0x4f435529;      (* shl v9.2d, v9.2d, #3 *)
  0x9b417c00;      (* smulh x0, x0, x1 *)
  0xcb1401e1;      (* sub x1, x15, x20 *)
  0xad001885;      (* stp q5, q6, [x4] *)
  0xcb0b00e6;      (* sub x6, x7, x11 *)
  0x9b067c27;      (* mul x7, x1, x6 *)
  0xad012087;      (* stp q7, q8, [x4, #32] *)
  0x9b467c21;      (* smulh x1, x1, x6 *)
  0xa9141c45;      (* stp x5, x7, [x2, #320] *)
  0x3d801089;      (* str q9, [x4, #64] *)
  0xa9150440;      (* stp x0, x1, [x2, #336] *)
  0x540004a1;      (* b.ne 670 *)
  0xad402f6a;      (* ldp q10, q11, [x27] *)
  0xad41376c;      (* ldp q12, q13, [x27, #32] *)
  0x3dc0136e;      (* ldr q14, [x27, #64] *)
  0x4f4154a5;      (* shl v5.2d, v5.2d, #1 *)
  0x4eea84a5;      (* add v5.2d, v5.2d, v10.2d *)
  0x4f4154c6;      (* shl v6.2d, v6.2d, #1 *)
  0x4eeb84c6;      (* add v6.2d, v6.2d, v11.2d *)
  0x4f4154e7;      (* shl v7.2d, v7.2d, #1 *)
  0x4eec84e7;      (* add v7.2d, v7.2d, v12.2d *)
  0x4f415508;      (* shl v8.2d, v8.2d, #1 *)
  0x4eed8508;      (* add v8.2d, v8.2d, v13.2d *)
  0x4f415529;      (* shl v9.2d, v9.2d, #1 *)
  0x4eee8529;      (* add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad02b485;      (* stp q5, q13, [x4, #80] *)
  0xad03ac8e;      (* stp q14, q11, [x4, #112] *)
  0x3d802487;      (* str q7, [x4, #144] *)
  0xd2760042;      (* eor x2, x2, #0x400 *)
  0xd65f03c0       (* ret  *)
];;

(* p521_hyb_kp_leaf_ss_mc: 353 instructions (1412 bytes) at .text 0x680 of p521_jscalarmul_alt.o *)
(* and 0xe00 of p521_jscalarmuldouble_VARIABLE_TIME_alt.o (checked identical). *)

let p521_hyb_kp_leaf_ss_mc = p521_kp_define_mc "p521_hyb_kp_leaf_ss_mc"
[
  0xd2760043;      (* eor x3, x2, #0x400 *)
  0xad749865;      (* ldp q5, q6, [x3, #-368] *)
  0xad75a067;      (* ldp q7, q8, [x3, #-336] *)
  0xad76a869;      (* ldp q9, q10, [x3, #-304] *)
  0xad77b06b;      (* ldp q11, q12, [x3, #-272] *)
  0x3cd1006d;      (* ldur q13, [x3, #-240] *)
  0x6f7a04a5;      (* ushr v5.2d, v5.2d, #6 *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x6f7a04e7;      (* ushr v7.2d, v7.2d, #6 *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x6f7a0529;      (* ushr v9.2d, v9.2d, #6 *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0x4eec856b;      (* add v11.2d, v11.2d, v12.2d *)
  0xa9401825;      (* ldp x5, x6, [x1] *)
  0xa9412027;      (* ldp x7, x8, [x1, #16] *)
  0x6ef745ae;      (* ushl v14.2d, v13.2d, v23.2d *)
  0xa9422829;      (* ldp x9, x10, [x1, #32] *)
  0x4ef9bdce;      (* addp v14.2d, v14.2d, v25.2d *)
  0xa943302b;      (* ldp x11, x12, [x1, #48] *)
  0xf9402021;      (* ldr x1, [x1, #64] *)
  0x4ed979ad;      (* zip2 v13.2d, v13.2d, v25.2d *)
  0x9b057cad;      (* mul x13, x5, x5 *)
  0x4eee856b;      (* add v11.2d, v11.2d, v14.2d *)
  0x9bc57cae;      (* umulh x14, x5, x5 *)
  0x9b067ccf;      (* mul x15, x6, x6 *)
  0x4eeb852f;      (* add v15.2d, v9.2d, v11.2d *)
  0x9bc67cd0;      (* umulh x16, x6, x6 *)
  0x4ee984e7;      (* add v7.2d, v7.2d, v9.2d *)
  0xa9293c4d;      (* stp x13, x15, [x2, #-368] *)
  0xa92a404e;      (* stp x14, x16, [x2, #-352] *)
  0x4eeb84e7;      (* add v7.2d, v7.2d, v11.2d *)
  0x9b077ced;      (* mul x13, x7, x7 *)
  0x4ee784a5;      (* add v5.2d, v5.2d, v7.2d *)
  0x9bc77cee;      (* umulh x14, x7, x7 *)
  0x9b087d0f;      (* mul x15, x8, x8 *)
  0x4ee5bca9;      (* addp v9.2d, v5.2d, v5.2d *)
  0x9bc87d10;      (* umulh x16, x8, x8 *)
  0x6e1940a5;      (* ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa92b3c4d;      (* stp x13, x15, [x2, #-336] *)
  0xa92c404e;      (* stp x14, x16, [x2, #-320] *)
  0x4ee58525;      (* add v5.2d, v9.2d, v5.2d *)
  0x9b097d2d;      (* mul x13, x9, x9 *)
  0x4efb84a5;      (* add v5.2d, v5.2d, v27.2d *)
  0x9bc97d2e;      (* umulh x14, x9, x9 *)
  0x9b0a7d4f;      (* mul x15, x10, x10 *)
  0x4ee784a7;      (* add v7.2d, v5.2d, v7.2d *)
  0x9bca7d50;      (* umulh x16, x10, x10 *)
  0xa92d3c4d;      (* stp x13, x15, [x2, #-304] *)
  0x4ee684e6;      (* add v6.2d, v7.2d, v6.2d *)
  0xa92e404e;      (* stp x14, x16, [x2, #-288] *)
  0x4eef84a7;      (* add v7.2d, v5.2d, v15.2d *)
  0x9b0b7d6d;      (* mul x13, x11, x11 *)
  0x9bcb7d6e;      (* umulh x14, x11, x11 *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x9b0c7d8f;      (* mul x15, x12, x12 *)
  0x4eeb84a8;      (* add v8.2d, v5.2d, v11.2d *)
  0x9bcc7d90;      (* umulh x16, x12, x12 *)
  0xa92f3c4d;      (* stp x13, x15, [x2, #-272] *)
  0x4eea8508;      (* add v8.2d, v8.2d, v10.2d *)
  0xa930404e;      (* stp x14, x16, [x2, #-256] *)
  0x4eee84a9;      (* add v9.2d, v5.2d, v14.2d *)
  0x9b017c2d;      (* mul x13, x1, x1 *)
  0x9bc17c2e;      (* umulh x14, x1, x1 *)
  0x4eec8529;      (* add v9.2d, v9.2d, v12.2d *)
  0xa931384d;      (* stp x13, x14, [x2, #-240] *)
  0x4efa8529;      (* add v9.2d, v9.2d, v26.2d *)
  0xcb0100cd;      (* sub x13, x6, x1 *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x4ed938a5;      (* zip1 v5.2d, v5.2d, v25.2d *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x4eed84a5;      (* add v5.2d, v5.2d, v13.2d *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xcb0b012e;      (* sub x14, x9, x11 *)
  0x4f7d1406;      (* ssra v6.2d, v0.2d, #3 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x4f7d1427;      (* ssra v7.2d, v1.2d, #3 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0xa932404f;      (* stp x15, x16, [x2, #-224] *)
  0x4f7d1448;      (* ssra v8.2d, v2.2d, #3 *)
  0xa933384d;      (* stp x13, x14, [x2, #-208] *)
  0x4f7d1469;      (* ssra v9.2d, v3.2d, #3 *)
  0xcb0c00ed;      (* sub x13, x7, x12 *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x4f7d1485;      (* ssra v5.2d, v4.2d, #3 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xad492c6a;      (* ldp q10, q11, [x3, #288] *)
  0xcb0100ee;      (* sub x14, x7, x1 *)
  0xad4a346c;      (* ldp q12, q13, [x3, #320] *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x6f7a054a;      (* ushr v10.2d, v10.2d, #6 *)
  0xa934404f;      (* stp x15, x16, [x2, #-192] *)
  0x6f7a158a;      (* usra v10.2d, v12.2d, #6 *)
  0xa935384d;      (* stp x13, x14, [x2, #-176] *)
  0xcb0b010d;      (* sub x13, x8, x11 *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x4eebbd4a;      (* addp v10.2d, v10.2d, v11.2d *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xad79306b;      (* ldp q11, q12, [x3, #-224] *)
  0xcb0c010e;      (* sub x14, x8, x12 *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0xd37ff9d0;      (* lsl x16, x14, #1 *)
  0x9b107dd1;      (* mul x17, x14, x16 *)
  0xad7a386d;      (* ldp q13, q14, [x3, #-192] *)
  0x9b507dce;      (* smulh x14, x14, x16 *)
  0x6f7a15ab;      (* usra v11.2d, v13.2d, #6 *)
  0xa936444f;      (* stp x15, x17, [x2, #-160] *)
  0xa937384d;      (* stp x13, x14, [x2, #-144] *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0xcb0a012d;      (* sub x13, x9, x10 *)
  0xad7b346b;      (* ldp q11, q13, [x3, #-160] *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x6f7a056b;      (* ushr v11.2d, v11.2d, #6 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xcb0600ae;      (* sub x14, x5, x6 *)
  0xad7c406f;      (* ldp q15, q16, [x3, #-128] *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x6f7a15eb;      (* usra v11.2d, v15.2d, #6 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0xa938404f;      (* stp x15, x16, [x2, #-128] *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0xa939384d;      (* stp x13, x14, [x2, #-112] *)
  0xad7d3c6b;      (* ldp q11, q15, [x3, #-96] *)
  0xcb0700ad;      (* sub x13, x5, x7 *)
  0x9b0d7dae;      (* mul x14, x13, x13 *)
  0x6f7a156c;      (* usra v12.2d, v11.2d, #6 *)
  0x9b4d7dad;      (* smulh x13, x13, x13 *)
  0xad7e446b;      (* ldp q11, q17, [x3, #-64] *)
  0xcb0c014f;      (* sub x15, x10, x12 *)
  0xd37ff9f0;      (* lsl x16, x15, #1 *)
  0x6f7a156e;      (* usra v14.2d, v11.2d, #6 *)
  0x9b107df1;      (* mul x17, x15, x16 *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0x9b507def;      (* smulh x15, x15, x16 *)
  0xa93a444e;      (* stp x14, x17, [x2, #-96] *)
  0x6eeb84e7;      (* sub v7.2d, v7.2d, v11.2d *)
  0xa93b3c4d;      (* stp x13, x15, [x2, #-80] *)
  0xad7f306b;      (* ldp q11, q12, [x3, #-32] *)
  0xcb01010d;      (* sub x13, x8, x1 *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x6f7a156d;      (* usra v13.2d, v11.2d, #6 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0xad40386b;      (* ldp q11, q14, [x3] *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xcb01012e;      (* sub x14, x9, x1 *)
  0x6f7a1570;      (* usra v16.2d, v11.2d, #6 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x4ef085ab;      (* add v11.2d, v13.2d, v16.2d *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0xa93c404f;      (* stp x15, x16, [x2, #-64] *)
  0x6eeb84e7;      (* sub v7.2d, v7.2d, v11.2d *)
  0xa93d384d;      (* stp x13, x14, [x2, #-48] *)
  0xcb0c012d;      (* sub x13, x9, x12 *)
  0xad41346b;      (* ldp q11, q13, [x3, #32] *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x6f7a156f;      (* usra v15.2d, v11.2d, #6 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xad42406b;      (* ldp q11, q16, [x3, #64] *)
  0xcb0800ae;      (* sub x14, x5, x8 *)
  0x6f7a1571;      (* usra v17.2d, v11.2d, #6 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4ef185eb;      (* add v11.2d, v15.2d, v17.2d *)
  0xa93e404f;      (* stp x15, x16, [x2, #-32] *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0xa93f384d;      (* stp x13, x14, [x2, #-16] *)
  0xcb0b014d;      (* sub x13, x10, x11 *)
  0xad433c6b;      (* ldp q11, q15, [x3, #96] *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x6f7a156c;      (* usra v12.2d, v11.2d, #6 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xad44446b;      (* ldp q11, q17, [x3, #128] *)
  0xcb0700ce;      (* sub x14, x6, x7 *)
  0x6f7a156e;      (* usra v14.2d, v11.2d, #6 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0xa900404f;      (* stp x15, x16, [x2] *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0xa901384d;      (* stp x13, x14, [x2, #16] *)
  0xcb0800cd;      (* sub x13, x6, x8 *)
  0xad45306b;      (* ldp q11, q12, [x3, #160] *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x6f7a156d;      (* usra v13.2d, v11.2d, #6 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0xad46386b;      (* ldp q11, q14, [x3, #192] *)
  0xcb01016e;      (* sub x14, x11, x1 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x6f7a1570;      (* usra v16.2d, v11.2d, #6 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4eee858b;      (* add v11.2d, v12.2d, v14.2d *)
  0xa902404f;      (* stp x15, x16, [x2, #32] *)
  0xa903384d;      (* stp x13, x14, [x2, #48] *)
  0x4ef085ac;      (* add v12.2d, v13.2d, v16.2d *)
  0xcb0900ad;      (* sub x13, x5, x9 *)
  0x6eec8529;      (* sub v9.2d, v9.2d, v12.2d *)
  0x9b0d7dae;      (* mul x14, x13, x13 *)
  0x9b4d7dad;      (* smulh x13, x13, x13 *)
  0xad47346c;      (* ldp q12, q13, [x3, #224] *)
  0xcb0a00af;      (* sub x15, x5, x10 *)
  0x6f7a158f;      (* usra v15.2d, v12.2d, #6 *)
  0x9b0f7df0;      (* mul x16, x15, x15 *)
  0x9b4f7def;      (* smulh x15, x15, x15 *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0xa904404e;      (* stp x14, x16, [x2, #64] *)
  0xad48346c;      (* ldp q12, q13, [x3, #256] *)
  0xa9053c4d;      (* stp x13, x15, [x2, #80] *)
  0xcb01014d;      (* sub x13, x10, x1 *)
  0x6f7a1591;      (* usra v17.2d, v12.2d, #6 *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x4eed856b;      (* add v11.2d, v11.2d, v13.2d *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0x4ef185ec;      (* add v12.2d, v15.2d, v17.2d *)
  0xcb0900ce;      (* sub x14, x6, x9 *)
  0x6eec8529;      (* sub v9.2d, v9.2d, v12.2d *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4eca796c;      (* zip2 v12.2d, v11.2d, v10.2d *)
  0xa906404f;      (* stp x15, x16, [x2, #96] *)
  0xa907384d;      (* stp x13, x14, [x2, #112] *)
  0x6ef8458c;      (* ushl v12.2d, v12.2d, v24.2d *)
  0xcb0c016d;      (* sub x13, x11, x12 *)
  0x6eec84c6;      (* sub v6.2d, v6.2d, v12.2d *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x4eea856a;      (* add v10.2d, v11.2d, v10.2d *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0xcb0800ee;      (* sub x14, x7, x8 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x4e3f1cca;      (* and v10.16b, v6.16b, v31.16b *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4e3f1ceb;      (* and v11.16b, v7.16b, v31.16b *)
  0xa908404f;      (* stp x15, x16, [x2, #128] *)
  0xa909384d;      (* stp x13, x14, [x2, #144] *)
  0x4e3f1d0c;      (* and v12.16b, v8.16b, v31.16b *)
  0xcb0b00ad;      (* sub x13, x5, x11 *)
  0x4e3e1d2d;      (* and v13.16b, v9.16b, v30.16b *)
  0x9b0d7dae;      (* mul x14, x13, x13 *)
  0x9b4d7dad;      (* smulh x13, x13, x13 *)
  0x4e3d1cae;      (* and v14.16b, v5.16b, v29.16b *)
  0xcb0c00af;      (* sub x15, x5, x12 *)
  0x6f4604c6;      (* ushr v6.2d, v6.2d, #58 *)
  0x9b0f7df0;      (* mul x16, x15, x15 *)
  0x9b4f7def;      (* smulh x15, x15, x15 *)
  0x6f4604e7;      (* ushr v7.2d, v7.2d, #58 *)
  0xa90a404e;      (* stp x14, x16, [x2, #160] *)
  0x6f460508;      (* ushr v8.2d, v8.2d, #58 *)
  0xa90b3c4d;      (* stp x13, x15, [x2, #176] *)
  0xcb01018d;      (* sub x13, x12, x1 *)
  0x6efc4529;      (* ushl v9.2d, v9.2d, v28.2d *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0x6e054125;      (* ext v5.16b, v9.16b, v5.16b, #8 *)
  0xcb0b00ce;      (* sub x14, x6, x11 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4ee68566;      (* add v6.2d, v11.2d, v6.2d *)
  0xa90c404f;      (* stp x15, x16, [x2, #192] *)
  0xa90d384d;      (* stp x13, x14, [x2, #208] *)
  0x4ee78587;      (* add v7.2d, v12.2d, v7.2d *)
  0xcb0a00cd;      (* sub x13, x6, x10 *)
  0x4ee885a8;      (* add v8.2d, v13.2d, v8.2d *)
  0xd37ff9ae;      (* lsl x14, x13, #1 *)
  0x9b0e7daf;      (* mul x15, x13, x14 *)
  0x4ee985c9;      (* add v9.2d, v14.2d, v9.2d *)
  0x9b4e7dad;      (* smulh x13, x13, x14 *)
  0x4f4354a5;      (* shl v5.2d, v5.2d, #3 *)
  0xcb0a00ee;      (* sub x14, x7, x10 *)
  0x9b0e7dd0;      (* mul x16, x14, x14 *)
  0x4f4354c6;      (* shl v6.2d, v6.2d, #3 *)
  0x9b4e7dce;      (* smulh x14, x14, x14 *)
  0x4f4354e7;      (* shl v7.2d, v7.2d, #3 *)
  0xa90e404f;      (* stp x15, x16, [x2, #224] *)
  0xa90f384d;      (* stp x13, x14, [x2, #240] *)
  0x4f435508;      (* shl v8.2d, v8.2d, #3 *)
  0xcb0900ed;      (* sub x13, x7, x9 *)
  0x4f435529;      (* shl v9.2d, v9.2d, #3 *)
  0x9b0d7dae;      (* mul x14, x13, x13 *)
  0x9b4d7dad;      (* smulh x13, x13, x13 *)
  0xad001885;      (* stp q5, q6, [x4] *)
  0xcb090109;      (* sub x9, x8, x9 *)
  0xad012087;      (* stp q7, q8, [x4, #32] *)
  0x9b097d2f;      (* mul x15, x9, x9 *)
  0x9b497d29;      (* smulh x9, x9, x9 *)
  0x3d801089;      (* str q9, [x4, #64] *)
  0xa9103c4e;      (* stp x14, x15, [x2, #256] *)
  0xa911244d;      (* stp x13, x9, [x2, #272] *)
  0xcb0100a1;      (* sub x1, x5, x1 *)
  0x9b017c25;      (* mul x5, x1, x1 *)
  0x9b417c21;      (* smulh x1, x1, x1 *)
  0xcb0c00c6;      (* sub x6, x6, x12 *)
  0xd37ff8c9;      (* lsl x9, x6, #1 *)
  0x9b097ccc;      (* mul x12, x6, x9 *)
  0x9b497cc6;      (* smulh x6, x6, x9 *)
  0xa9123045;      (* stp x5, x12, [x2, #288] *)
  0xa9131841;      (* stp x1, x6, [x2, #304] *)
  0xcb0a0101;      (* sub x1, x8, x10 *)
  0xd37ff825;      (* lsl x5, x1, #1 *)
  0x9b057c26;      (* mul x6, x1, x5 *)
  0x9b457c21;      (* smulh x1, x1, x5 *)
  0xcb0b00e5;      (* sub x5, x7, x11 *)
  0x9b057ca7;      (* mul x7, x5, x5 *)
  0x9b457ca5;      (* smulh x5, x5, x5 *)
  0xa9141c46;      (* stp x6, x7, [x2, #320] *)
  0xa9151441;      (* stp x1, x5, [x2, #336] *)
  0x54000421;      (* b.ne bfc *)
  0x912543e1;      (* add x1, sp, #0x950 *)
  0xad402c2a;      (* ldp q10, q11, [x1] *)
  0xad41342c;      (* ldp q12, q13, [x1, #32] *)
  0x3dc0102e;      (* ldr q14, [x1, #64] *)
  0x4eea84a5;      (* add v5.2d, v5.2d, v10.2d *)
  0x4eeb84c6;      (* add v6.2d, v6.2d, v11.2d *)
  0x4eec84e7;      (* add v7.2d, v7.2d, v12.2d *)
  0x4eed8508;      (* add v8.2d, v8.2d, v13.2d *)
  0x4eee8529;      (* add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003765;      (* stp q5, q13, [x27] *)
  0xad012f6e;      (* stp q14, q11, [x27, #32] *)
  0x3d801367;      (* str q7, [x27, #64] *)
  0xd2760042;      (* eor x2, x2, #0x400 *)
  0xd65f03c0       (* ret  *)
];;

(* ------------------------------------------------------------------------- *)
(* Execution theorems.                                                       *)
(* ------------------------------------------------------------------------- *)

let KP_RR_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_leaf_rr_mc;;
let KP_SS_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_leaf_ss_mc;;

(* ========================================================================= *)
(* Definitions for the kp leaves kp_leaf_rr / kp_leaf_ss.                    *)
(* ========================================================================= *)

(* The 90 words (720 bytes) that the integer part of a product a * b writes  *)
(* to its room, as functions of the nine words x0..x8 of the left factor a   *)
(* (memory order, word j = bigdigit a j) and y0..y8 of the right factor b.   *)

let p521_kp_roomw = new_definition
 `p521_kp_roomw (x0:int64) x1 x2 x3 x4 x5 x6 x7 x8 (y0:int64) y1 y2 y3 y4 y5 y6 y7 y8 =
    bignum_of_wordlist
     [word_mul x0 y0;
      word_mul x1 y1;
      word((val x0 * val y0) DIV 2 EXP 64);
      word((val x1 * val y1) DIV 2 EXP 64);
      word_mul x2 y2;
      word_mul x3 y3;
      word((val x2 * val y2) DIV 2 EXP 64);
      word((val x3 * val y3) DIV 2 EXP 64);
      word_mul x4 y4;
      word_mul x5 y5;
      word((val x4 * val y4) DIV 2 EXP 64);
      word((val x5 * val y5) DIV 2 EXP 64);
      word_mul x6 y6;
      word_mul x7 y7;
      word((val x6 * val y6) DIV 2 EXP 64);
      word((val x7 * val y7) DIV 2 EXP 64);
      word_mul x8 y8;
      word((val x8 * val y8) DIV 2 EXP 64);
      word_mul (word_sub x1 x8) (word_shl (word_sub y1 y8) 1);
      word_mul (word_sub x4 x6) (word_sub y4 y6);
      iword((ival (word_sub x1 x8) * ival (word_shl (word_sub y1 y8) 1)) div &(2 EXP 64));
      iword((ival (word_sub x4 x6) * ival (word_sub y4 y6)) div &(2 EXP 64));
      word_mul (word_sub x2 x7) (word_shl (word_sub y2 y7) 1);
      word_mul (word_sub x2 x8) (word_sub y2 y8);
      iword((ival (word_sub x2 x7) * ival (word_shl (word_sub y2 y7) 1)) div &(2 EXP 64));
      iword((ival (word_sub x2 x8) * ival (word_sub y2 y8)) div &(2 EXP 64));
      word_mul (word_sub x3 x6) (word_shl (word_sub y3 y6) 1);
      word_mul (word_sub x3 x7) (word_shl (word_sub y3 y7) 1);
      iword((ival (word_sub x3 x6) * ival (word_shl (word_sub y3 y6) 1)) div &(2 EXP 64));
      iword((ival (word_sub x3 x7) * ival (word_shl (word_sub y3 y7) 1)) div &(2 EXP 64));
      word_mul (word_sub x4 x5) (word_shl (word_sub y4 y5) 1);
      word_mul (word_sub x0 x1) (word_sub y0 y1);
      iword((ival (word_sub x4 x5) * ival (word_shl (word_sub y4 y5) 1)) div &(2 EXP 64));
      iword((ival (word_sub x0 x1) * ival (word_sub y0 y1)) div &(2 EXP 64));
      word_mul (word_sub x0 x2) (word_sub y0 y2);
      word_mul (word_sub x5 x7) (word_shl (word_sub y5 y7) 1);
      iword((ival (word_sub x0 x2) * ival (word_sub y0 y2)) div &(2 EXP 64));
      iword((ival (word_sub x5 x7) * ival (word_shl (word_sub y5 y7) 1)) div &(2 EXP 64));
      word_mul (word_sub x3 x8) (word_shl (word_sub y3 y8) 1);
      word_mul (word_sub x4 x8) (word_sub y4 y8);
      iword((ival (word_sub x3 x8) * ival (word_shl (word_sub y3 y8) 1)) div &(2 EXP 64));
      iword((ival (word_sub x4 x8) * ival (word_sub y4 y8)) div &(2 EXP 64));
      word_mul (word_sub x4 x7) (word_shl (word_sub y4 y7) 1);
      word_mul (word_sub x0 x3) (word_sub y0 y3);
      iword((ival (word_sub x4 x7) * ival (word_shl (word_sub y4 y7) 1)) div &(2 EXP 64));
      iword((ival (word_sub x0 x3) * ival (word_sub y0 y3)) div &(2 EXP 64));
      word_mul (word_sub x5 x6) (word_shl (word_sub y5 y6) 1);
      word_mul (word_sub x1 x2) (word_sub y1 y2);
      iword((ival (word_sub x5 x6) * ival (word_shl (word_sub y5 y6) 1)) div &(2 EXP 64));
      iword((ival (word_sub x1 x2) * ival (word_sub y1 y2)) div &(2 EXP 64));
      word_mul (word_sub x1 x3) (word_shl (word_sub y1 y3) 1);
      word_mul (word_sub x6 x8) (word_sub y6 y8);
      iword((ival (word_sub x1 x3) * ival (word_shl (word_sub y1 y3) 1)) div &(2 EXP 64));
      iword((ival (word_sub x6 x8) * ival (word_sub y6 y8)) div &(2 EXP 64));
      word_mul (word_sub x0 x4) (word_sub y0 y4);
      word_mul (word_sub x0 x5) (word_sub y0 y5);
      iword((ival (word_sub x0 x4) * ival (word_sub y0 y4)) div &(2 EXP 64));
      iword((ival (word_sub x0 x5) * ival (word_sub y0 y5)) div &(2 EXP 64));
      word_mul (word_sub x5 x8) (word_shl (word_sub y5 y8) 1);
      word_mul (word_sub x1 x4) (word_sub y1 y4);
      iword((ival (word_sub x5 x8) * ival (word_shl (word_sub y5 y8) 1)) div &(2 EXP 64));
      iword((ival (word_sub x1 x4) * ival (word_sub y1 y4)) div &(2 EXP 64));
      word_mul (word_sub x6 x7) (word_shl (word_sub y6 y7) 1);
      word_mul (word_sub x2 x3) (word_sub y2 y3);
      iword((ival (word_sub x6 x7) * ival (word_shl (word_sub y6 y7) 1)) div &(2 EXP 64));
      iword((ival (word_sub x2 x3) * ival (word_sub y2 y3)) div &(2 EXP 64));
      word_mul (word_sub x0 x6) (word_sub y0 y6);
      word_mul (word_sub x0 x7) (word_sub y0 y7);
      iword((ival (word_sub x0 x6) * ival (word_sub y0 y6)) div &(2 EXP 64));
      iword((ival (word_sub x0 x7) * ival (word_sub y0 y7)) div &(2 EXP 64));
      word_mul (word_sub x7 x8) (word_shl (word_sub y7 y8) 1);
      word_mul (word_sub x1 x6) (word_sub y1 y6);
      iword((ival (word_sub x7 x8) * ival (word_shl (word_sub y7 y8) 1)) div &(2 EXP 64));
      iword((ival (word_sub x1 x6) * ival (word_sub y1 y6)) div &(2 EXP 64));
      word_mul (word_sub x1 x5) (word_shl (word_sub y1 y5) 1);
      word_mul (word_sub x2 x5) (word_sub y2 y5);
      iword((ival (word_sub x1 x5) * ival (word_shl (word_sub y1 y5) 1)) div &(2 EXP 64));
      iword((ival (word_sub x2 x5) * ival (word_sub y2 y5)) div &(2 EXP 64));
      word_mul (word_sub x2 x4) (word_sub y2 y4);
      word_mul (word_sub x3 x4) (word_sub y3 y4);
      iword((ival (word_sub x2 x4) * ival (word_sub y2 y4)) div &(2 EXP 64));
      iword((ival (word_sub x3 x4) * ival (word_sub y3 y4)) div &(2 EXP 64));
      word_mul (word_sub x0 x8) (word_sub y0 y8);
      word_mul (word_sub x1 x7) (word_shl (word_sub y1 y7) 1);
      iword((ival (word_sub x0 x8) * ival (word_sub y0 y8)) div &(2 EXP 64));
      iword((ival (word_sub x1 x7) * ival (word_shl (word_sub y1 y7) 1)) div &(2 EXP 64));
      word_mul (word_sub x3 x5) (word_shl (word_sub y3 y5) 1);
      word_mul (word_sub x2 x6) (word_sub y2 y6);
      iword((ival (word_sub x3 x5) * ival (word_shl (word_sub y3 y5) 1)) div &(2 EXP 64));
      iword((ival (word_sub x2 x6) * ival (word_sub y2 y6)) div &(2 EXP 64))]`;;

let p521_kp_room = new_definition
 `p521_kp_room (a:num) (b:num) =
    p521_kp_roomw
     (word(bigdigit a 0)) (word(bigdigit a 1)) (word(bigdigit a 2)) (word(bigdigit a 3)) (word(bigdigit a 4))
     (word(bigdigit a 5)) (word(bigdigit a 6)) (word(bigdigit a 7)) (word(bigdigit a 8))
     (word(bigdigit b 0)) (word(bigdigit b 1)) (word(bigdigit b 2)) (word(bigdigit b 3)) (word(bigdigit b 4))
     (word(bigdigit b 5)) (word(bigdigit b 6)) (word(bigdigit b 7)) (word(bigdigit b 8))`;;

(* The extra term: lane i of a vector, as a signed number, divided by 8      *)
(* (rounding down, as ssra #3 does), and the value of the five vectors as an *)
(* R-form of signed limbs (limb k < 5 in lane 0 of e_k, limb k >= 5 in lane  *)
(* 1 of e_(k-5); lane 1 of e4 is ignored).                                   *)

let p521_kp_xl = new_definition
 `p521_kp_xl (x:int128) i = ival(word_subword x (64 * i,64):int64) div &8`;;

let p521_kp_extra = new_definition
 `p521_kp_extra (e0:int128) (e1:int128) (e2:int128) (e3:int128) (e4:int128) =
    p521_kp_xl e0 0 +
    &2 pow 58 * p521_kp_xl e1 0 +
    &2 pow 116 * p521_kp_xl e2 0 +
    &2 pow 174 * p521_kp_xl e3 0 +
    &2 pow 232 * p521_kp_xl e4 0 +
    &2 pow 290 * p521_kp_xl e0 1 +
    &2 pow 348 * p521_kp_xl e1 1 +
    &2 pow 406 * p521_kp_xl e2 1 +
    &2 pow 464 * p521_kp_xl e3 1`;;

(* The admissible extra terms: |limb k| <= 3 * (the carried bound of limb k) *)

let p521_kp_extra_ok = new_definition
 `p521_kp_extra_ok (e0:int128) (e1:int128) (e2:int128) (e3:int128) (e4:int128) <=>
    abs(p521_kp_xl e0 0) <= &3 * (&2 pow 58 + &128) /\
    abs(p521_kp_xl e1 0) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e2 0) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e3 0) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e4 0) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e0 1) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e1 1) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e2 1) <= &3 * (&2 pow 58 + &64) /\
    abs(p521_kp_xl e3 1) <= &3 * (&2 pow 57 + &64)`;;

(* The exact output R-form (80 bytes, word 9 junk) of the NEON finish of a *)
(* leaf, as a function of the old room q (90 words) and the extra term     *)
(* e0..e4; the same for kp_leaf_rr and kp_leaf_ss. Generated from the     *)
(* symbolic simulation of kp_leaf_rr.                                       *)

let p521_kp_out = new_definition
 `p521_kp_out (q:num) (e0:int128) (e1:int128) (e2:int128) (e3:int128) (e4:int128) =
    bignum_of_wordlist
     [word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_sub
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 0)) 6)
           (word (bigdigit q 2)))
          (word_add
           (word_add
            (word_add (word_ushr (word (bigdigit q 4)) 6)
            (word (bigdigit q 6)))
           (word_add (word_ushr (word (bigdigit q 8)) 6)
           (word (bigdigit q 10))))
          (word_add
           (word_add (word_ushr (word (bigdigit q 12)) 6)
           (word (bigdigit q 14)))
          (word_add (word_ushr (word (bigdigit q 16)) 6)
          (word (bigdigit q 17))))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 1)) 6)
          (word (bigdigit q 3)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 5)) 6)
           (word (bigdigit q 7)))
          (word_add (word_ushr (word (bigdigit q 9)) 6)
          (word (bigdigit q 11))))
         (word_add (word_ushr (word (bigdigit q 13)) 6)
         (word (bigdigit q 15))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word 5764607523034234860))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 4)) 6) (word (bigdigit q 6)))
       (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10))))
      (word_add
       (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
      (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
     (word (bigdigit q 2)))
    (word_ishr (word_subword e0 (0,64)) 3))
   (word_add (word_ushr (word (bigdigit q 18)) 6)
   (word_ushr (word (bigdigit q 22)) 6)))
  (word_add (word_ushr (word (bigdigit q 26)) 6)
  (word_ushr (word (bigdigit q 30)) 6)))
 (word_shl
  (word_add
   (word_add (word_add (word (bigdigit q 69)) (word (bigdigit q 73)))
   (word (bigdigit q 77)))
  (word (bigdigit q 81)))
 1)))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word (bigdigit q 15)))
    (word 15564440312192434176))
   (word_ishr (word_subword e3 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 53)) (word_ushr (word (bigdigit q 67)) 6))
  (word_add (word (bigdigit q 57)) (word_ushr (word (bigdigit q 71)) 6))))
 (word_add
  (word_add (word (bigdigit q 61)) (word_ushr (word (bigdigit q 75)) 6))
 (word_add (word (bigdigit q 65)) (word_ushr (word (bigdigit q 79)) 6))))
57))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_sub
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word 5764607523034234860))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
       (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
      (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15)))))
     (word (bigdigit q 3)))
    (word_ishr (word_subword e0 (64,64)) 3))
   (word_add (word_ushr (word (bigdigit q 19)) 6)
   (word_ushr (word (bigdigit q 23)) 6)))
  (word_add (word_ushr (word (bigdigit q 27)) 6)
  (word_ushr (word (bigdigit q 31)) 6)))
 (word_add (word_add (word (bigdigit q 84)) (word (bigdigit q 88)))
 (word_add (word (bigdigit q 85)) (word (bigdigit q 89))))))
(word_ushr
 (word_sub
  (word_add
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 4)) 6) (word (bigdigit q 6)))
        (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 12)) 6)
        (word (bigdigit q 14)))
       (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
      (word_add
       (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
       (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
      (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
     (word_add
      (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
     (word_add
      (word_add
       (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
      (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
    (word 5764607523034234860))
   (word (bigdigit q 17)))
  (word_ishr (word_subword e4 (0,64)) 3))
 (word_add
  (word_add
   (word_add (word_add (word (bigdigit q 68)) (word (bigdigit q 72)))
   (word (bigdigit q 76)))
  (word (bigdigit q 80)))
 (word_add
  (word_add (word_ushr (word (bigdigit q 82)) 6)
  (word_ushr (word (bigdigit q 86)) 6))
 (word_add (word_ushr (word (bigdigit q 83)) 6)
 (word_ushr (word (bigdigit q 87)) 6)))))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10)))
     (word_add
      (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
    (word (bigdigit q 6)))
   (word_ishr (word_subword e1 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 20)) (word_ushr (word (bigdigit q 34)) 6))
  (word_add (word (bigdigit q 24)) (word_ushr (word (bigdigit q 38)) 6))))
 (word_add
  (word_add (word (bigdigit q 28)) (word_ushr (word (bigdigit q 42)) 6))
 (word_add (word (bigdigit q 32)) (word_ushr (word (bigdigit q 46)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_sub
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 0)) 6)
           (word (bigdigit q 2)))
          (word_add
           (word_add
            (word_add (word_ushr (word (bigdigit q 4)) 6)
            (word (bigdigit q 6)))
           (word_add (word_ushr (word (bigdigit q 8)) 6)
           (word (bigdigit q 10))))
          (word_add
           (word_add (word_ushr (word (bigdigit q 12)) 6)
           (word (bigdigit q 14)))
          (word_add (word_ushr (word (bigdigit q 16)) 6)
          (word (bigdigit q 17))))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 1)) 6)
          (word (bigdigit q 3)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 5)) 6)
           (word (bigdigit q 7)))
          (word_add (word_ushr (word (bigdigit q 9)) 6)
          (word (bigdigit q 11))))
         (word_add (word_ushr (word (bigdigit q 13)) 6)
         (word (bigdigit q 15))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word 5764607523034234860))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 4)) 6) (word (bigdigit q 6)))
       (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10))))
      (word_add
       (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
      (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
     (word (bigdigit q 2)))
    (word_ishr (word_subword e0 (0,64)) 3))
   (word_add (word_ushr (word (bigdigit q 18)) 6)
   (word_ushr (word (bigdigit q 22)) 6)))
  (word_add (word_ushr (word (bigdigit q 26)) 6)
  (word_ushr (word (bigdigit q 30)) 6)))
 (word_shl
  (word_add
   (word_add (word_add (word (bigdigit q 69)) (word (bigdigit q 73)))
   (word (bigdigit q 77)))
  (word (bigdigit q 81)))
 1))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11)))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15)))))
    (word (bigdigit q 7)))
   (word_ishr (word_subword e1 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 21)) (word_ushr (word (bigdigit q 35)) 6))
  (word_add (word (bigdigit q 25)) (word_ushr (word (bigdigit q 39)) 6))))
 (word_add
  (word_add (word (bigdigit q 29)) (word_ushr (word (bigdigit q 43)) 6))
 (word_add (word (bigdigit q 33)) (word_ushr (word (bigdigit q 47)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_sub
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word 5764607523034234860))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
       (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
      (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15)))))
     (word (bigdigit q 3)))
    (word_ishr (word_subword e0 (64,64)) 3))
   (word_add (word_ushr (word (bigdigit q 19)) 6)
   (word_ushr (word (bigdigit q 23)) 6)))
  (word_add (word_ushr (word (bigdigit q 27)) 6)
  (word_ushr (word (bigdigit q 31)) 6)))
 (word_add (word_add (word (bigdigit q 84)) (word (bigdigit q 88)))
 (word_add (word (bigdigit q 85)) (word (bigdigit q 89)))))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17)))))
    (word (bigdigit q 10)))
   (word_ishr (word_subword e2 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 36)) (word_ushr (word (bigdigit q 50)) 6))
  (word_add (word (bigdigit q 40)) (word_ushr (word (bigdigit q 54)) 6))))
 (word_add
  (word_add (word (bigdigit q 44)) (word_ushr (word (bigdigit q 58)) 6))
 (word_add (word (bigdigit q 48)) (word_ushr (word (bigdigit q 62)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10)))
     (word_add
      (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
    (word (bigdigit q 6)))
   (word_ishr (word_subword e1 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 20)) (word_ushr (word (bigdigit q 34)) 6))
  (word_add (word (bigdigit q 24)) (word_ushr (word (bigdigit q 38)) 6))))
 (word_add
  (word_add (word (bigdigit q 28)) (word_ushr (word (bigdigit q 42)) 6))
 (word_add (word (bigdigit q 32)) (word_ushr (word (bigdigit q 46)) 6))))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))
    (word (bigdigit q 11)))
   (word_ishr (word_subword e2 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 37)) (word_ushr (word (bigdigit q 51)) 6))
  (word_add (word (bigdigit q 41)) (word_ushr (word (bigdigit q 55)) 6))))
 (word_add
  (word_add (word (bigdigit q 45)) (word_ushr (word (bigdigit q 59)) 6))
 (word_add (word (bigdigit q 49)) (word_ushr (word (bigdigit q 63)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11)))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15)))))
    (word (bigdigit q 7)))
   (word_ishr (word_subword e1 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 21)) (word_ushr (word (bigdigit q 35)) 6))
  (word_add (word (bigdigit q 25)) (word_ushr (word (bigdigit q 39)) 6))))
 (word_add
  (word_add (word (bigdigit q 29)) (word_ushr (word (bigdigit q 43)) 6))
 (word_add (word (bigdigit q 33)) (word_ushr (word (bigdigit q 47)) 6))))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))
    (word (bigdigit q 14)))
   (word_ishr (word_subword e3 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 52)) (word_ushr (word (bigdigit q 66)) 6))
  (word_add (word (bigdigit q 56)) (word_ushr (word (bigdigit q 70)) 6))))
 (word_add
  (word_add (word (bigdigit q 60)) (word_ushr (word (bigdigit q 74)) 6))
 (word_add (word (bigdigit q 64)) (word_ushr (word (bigdigit q 78)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add
      (word_add (word_ushr (word (bigdigit q 12)) 6) (word (bigdigit q 14)))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17)))))
    (word (bigdigit q 10)))
   (word_ishr (word_subword e2 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 36)) (word_ushr (word (bigdigit q 50)) 6))
  (word_add (word (bigdigit q 40)) (word_ushr (word (bigdigit q 54)) 6))))
 (word_add
  (word_add (word (bigdigit q 44)) (word_ushr (word (bigdigit q 58)) 6))
 (word_add (word (bigdigit q 48)) (word_ushr (word (bigdigit q 62)) 6))))
58))
3;
      word_shl
(word_add
 (word_and (word 144115188075855871)
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word (bigdigit q 15)))
    (word 15564440312192434176))
   (word_ishr (word_subword e3 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 53)) (word_ushr (word (bigdigit q 67)) 6))
  (word_add (word (bigdigit q 57)) (word_ushr (word (bigdigit q 71)) 6))))
 (word_add
  (word_add (word (bigdigit q 61)) (word_ushr (word (bigdigit q 75)) 6))
 (word_add (word (bigdigit q 65)) (word_ushr (word (bigdigit q 79)) 6)))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))
    (word (bigdigit q 11)))
   (word_ishr (word_subword e2 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 37)) (word_ushr (word (bigdigit q 51)) 6))
  (word_add (word (bigdigit q 41)) (word_ushr (word (bigdigit q 55)) 6))))
 (word_add
  (word_add (word (bigdigit q 45)) (word_ushr (word (bigdigit q 59)) 6))
 (word_add (word (bigdigit q 49)) (word_ushr (word (bigdigit q 63)) 6))))
58))
3;
      word_shl
(word_add
 (word_and (word 288230376151711743)
 (word_sub
  (word_add
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 4)) 6) (word (bigdigit q 6)))
        (word_add (word_ushr (word (bigdigit q 8)) 6) (word (bigdigit q 10))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 12)) 6)
        (word (bigdigit q 14)))
       (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))))
      (word_add
       (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
      (word_add
       (word_add
        (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
       (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
      (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
     (word_add
      (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
     (word_add
      (word_add
       (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
      (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
     (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
    (word 5764607523034234860))
   (word (bigdigit q 17)))
  (word_ishr (word_subword e4 (0,64)) 3))
 (word_add
  (word_add
   (word_add (word_add (word (bigdigit q 68)) (word (bigdigit q 72)))
   (word (bigdigit q 76)))
  (word (bigdigit q 80)))
 (word_add
  (word_add (word_ushr (word (bigdigit q 82)) 6)
  (word_ushr (word (bigdigit q 86)) 6))
 (word_add (word_ushr (word (bigdigit q 83)) 6)
 (word_ushr (word (bigdigit q 87)) 6))))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 0)) 6)
          (word (bigdigit q 2)))
         (word_add
          (word_add
           (word_add (word_ushr (word (bigdigit q 4)) 6)
           (word (bigdigit q 6)))
          (word_add (word_ushr (word (bigdigit q 8)) 6)
          (word (bigdigit q 10))))
         (word_add
          (word_add (word_ushr (word (bigdigit q 12)) 6)
          (word (bigdigit q 14)))
         (word_add (word_ushr (word (bigdigit q 16)) 6)
         (word (bigdigit q 17))))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 5)) 6)
          (word (bigdigit q 7)))
         (word_add (word_ushr (word (bigdigit q 9)) 6)
         (word (bigdigit q 11))))
        (word_add (word_ushr (word (bigdigit q 13)) 6)
        (word (bigdigit q 15))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word_add (word_ushr (word (bigdigit q 16)) 6) (word (bigdigit q 17))))
    (word (bigdigit q 14)))
   (word_ishr (word_subword e3 (0,64)) 3))
  (word_add
   (word_add (word (bigdigit q 52)) (word_ushr (word (bigdigit q 66)) 6))
  (word_add (word (bigdigit q 56)) (word_ushr (word (bigdigit q 70)) 6))))
 (word_add
  (word_add (word (bigdigit q 60)) (word_ushr (word (bigdigit q 74)) 6))
 (word_add (word (bigdigit q 64)) (word_ushr (word (bigdigit q 78)) 6))))
58))
3;
      word_shl
(word_add
 (word_and (word 0)
 (word_sub (word_ishr (word_subword e4 (64,64)) 3)
 (word_add
  (word_add
   (word_add (word_add (word (bigdigit q 69)) (word (bigdigit q 73)))
   (word (bigdigit q 77)))
  (word (bigdigit q 81)))
 (word_add (word_add (word (bigdigit q 84)) (word (bigdigit q 88)))
 (word_add (word (bigdigit q 85)) (word (bigdigit q 89)))))))
(word_ushr
 (word_sub
  (word_sub
   (word_add
    (word_add
     (word_add
      (word_add
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 0)) 6) (word (bigdigit q 2)))
        (word_add
         (word_add
          (word_add (word_ushr (word (bigdigit q 4)) 6)
          (word (bigdigit q 6)))
         (word_add (word_ushr (word (bigdigit q 8)) 6)
         (word (bigdigit q 10))))
        (word_add
         (word_add (word_ushr (word (bigdigit q 12)) 6)
         (word (bigdigit q 14)))
        (word_add (word_ushr (word (bigdigit q 16)) 6)
        (word (bigdigit q 17))))))
       (word_add
        (word_add (word_ushr (word (bigdigit q 1)) 6) (word (bigdigit q 3)))
       (word_add
        (word_add
         (word_add (word_ushr (word (bigdigit q 5)) 6) (word (bigdigit q 7)))
        (word_add (word_ushr (word (bigdigit q 9)) 6) (word (bigdigit q 11))))
       (word_add (word_ushr (word (bigdigit q 13)) 6) (word (bigdigit q 15))))))
      (word 5764607523034234860))
     (word (bigdigit q 15)))
    (word 15564440312192434176))
   (word_ishr (word_subword e3 (64,64)) 3))
  (word_add
   (word_add (word (bigdigit q 53)) (word_ushr (word (bigdigit q 67)) 6))
  (word_add (word (bigdigit q 57)) (word_ushr (word (bigdigit q 71)) 6))))
 (word_add
  (word_add (word (bigdigit q 61)) (word_ushr (word (bigdigit q 75)) 6))
 (word_add (word (bigdigit q 65)) (word_ushr (word (bigdigit q 79)) 6))))
57))
3]`;;

(* ------------------------------------------------------------------------- *)
(* Lane terms as iwords.                                                     *)
(* ------------------------------------------------------------------------- *)

(* Lane terms of the NEON finish as iword(integer expression): kp_iw.       *)
(* Lane terms to iword(integer expression) *)

let KP_IWORD_SHL = prove
 (`!x n. word_shl (iword x:int64) n = iword(&2 pow n * x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_shl; WORD_IWORD; IWORD_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  MP_TAC(ISPEC `x:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
  CONV_TAC INTEGER_RULE);;

let KP_IWORD_USHR = prove
 (`!(x:int64) n. word_ushr x n = iword(&(val x DIV 2 EXP n))`,
  REWRITE_TAC[word_ushr; WORD_IWORD]);;

let KP_IWORD_VAL = prove
 (`!x:int64. x = iword(&(val x))`,
  REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL]);;

let KP_IWORD_IVAL = prove
 (`!x:int64. x = iword(ival x)`,
  REWRITE_TAC[IWORD_IVAL]);;

let KP_IWORD_NEGNUM = prove
 (`!n. word n:int64 = iword(&n - &2 pow 64)`,
  GEN_TAC THEN REWRITE_TAC[WORD_IWORD; IWORD_EQ; DIMINDEX_64] THEN
  CONV_TAC INTEGER_RULE);;

let KP_IWORD_ADD = GSYM IWORD_INT_ADD and KP_IWORD_SUB = GSYM IWORD_INT_SUB
and KP_IWORD_NEG = GSYM IWORD_INT_NEG;;

(* kp_iw sgn t: |- t = iword I, where sgn v says to use ival v for var v *)
let kp_iw =
  let add_tm = `word_add:int64->int64->int64`
  and sub_tm = `word_sub:int64->int64->int64`
  and neg_tm = `word_neg:int64->int64` in
  let rec iw sgn t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let thx = iw sgn x and thy = iw sgn y in
        let th = MK_COMB(AP_TERM add_tm thx,thy) in
        TRANS th (PART_MATCH lhand (SPEC_ALL KP_IWORD_ADD) (rand(concl th)))
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let thx = iw sgn x and thy = iw sgn y in
        let th = MK_COMB(AP_TERM sub_tm thx,thy) in
        TRANS th (PART_MATCH lhand (SPEC_ALL KP_IWORD_SUB) (rand(concl th)))
    | Comb(Const("word_neg",_),x) ->
        let thx = iw sgn x in
        let th = AP_TERM neg_tm thx in
        TRANS th (PART_MATCH lhand (SPEC_ALL KP_IWORD_NEG) (rand(concl th)))
    | Comb(Comb(Const("word_shl",_),x),n) ->
        let thx = iw sgn x in
        let th = AP_THM (AP_TERM (rator(rator t)) thx) n in
        TRANS th (PART_MATCH lhand KP_IWORD_SHL (rand(concl th)))
    | Comb(Comb(Const("word_ushr",_),x),n) ->
        ISPECL [x;n] KP_IWORD_USHR
    | Comb(Comb(Const("word_ishr",_),x),n) ->
        ISPECL [x;n] word_ishr
    | Comb(Const("word",_),n) when is_numeral n ->
        if dest_numeral n >=/ dest_numeral `9223372036854775808`
        then SPEC n KP_IWORD_NEGNUM else SPEC n (INST_TYPE [`:64`,`:N`] WORD_IWORD)
    | Var(_,_) ->
        if sgn t then SPEC t KP_IWORD_IVAL else SPEC t KP_IWORD_VAL
    | _ -> failwith ("kp_iw: " ^ string_of_term t) in
  iw;;

let KP_IWORD_CONV sgn t =
  let th = kp_iw sgn t in
  CONV_RULE (RAND_CONV (RAND_CONV (DEPTH_CONV INT_RED_CONV))) th;;

(* ------------------------------------------------------------------------- *)
(* Pair lemmas, expansions and the carry.                                    *)
(* ------------------------------------------------------------------------- *)

(* Generic lemmas for the kp leaf proofs *)

let KP_SPLIT64 = prove
 (`!N. (N MOD 2 EXP 64) DIV 2 EXP 6 + 2 EXP 58 * (N DIV 2 EXP 64) =
       N DIV 2 EXP 6`,
  GEN_TAC THEN
  MP_TAC(SPECL [`N:num`; `2 EXP 6`; `2 EXP 58`] DIV_MOD) THEN
  MP_TAC(SPECL [`N:num`; `2 EXP 6`; `2 EXP 58`] DIV_DIV) THEN
  REWRITE_TAC[GSYM EXP_ADD; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT(DISCH_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(SPECL [`N DIV 2 EXP 6`; `2 EXP 58`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let KP_DIAG_PAIR = prove
 (`!x y:int64.
     val x MOD 8 = 0 /\ val y MOD 8 = 0
     ==> &(val(word_mul x y) DIV 2 EXP 6) +
         &2 pow 58 * &(val(word((val x * val y) DIV 2 EXP 64):int64)):int =
         &(val x DIV 8) * &(val y DIV 8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_MUL; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((val(x:int64) * val(y:int64)) DIV 2 EXP 64) MOD 2 EXP 64 =
                (val x * val y) DIV 2 EXP 64` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC LT_MULT2 THEN REWRITE_TAC[VAL_BOUND_64];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ;
              KP_SPLIT64] THEN
  MP_TAC(SPECL [`val(x:int64)`; `8`] DIVISION) THEN
  MP_TAC(SPECL [`val(y:int64)`; `8`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH_EQ; ADD_CLAUSES] THEN
  ABBREV_TAC `m = val(x:int64) DIV 8` THEN ABBREV_TAC `n = val(y:int64) DIV 8` THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let KP_CROSS_PAIR = prove
 (`!u v:int64 m n.
     ival u = &8 * m /\ ival v = &8 * n
     ==> &(val(word_mul u v) DIV 2 EXP 6) +
         &2 pow 58 * ival(iword((ival u * ival v) div &(2 EXP 64)):int64) =
         m * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ival(u:int64) * ival(v:int64)) <= &2 pow 126` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `(&2 pow 126):int = &2 pow 63 * &2 pow 63` SUBST1_TAC THENL
     [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC INT_LE_MUL2 THEN REWRITE_TAC[INT_ABS_POS] THEN
    MP_TAC(ISPEC `u:int64` IVAL_BOUND) THEN MP_TAC(ISPEC `v:int64` IVAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&(val(word_mul u v:int64)) == ival u * ival v) (mod (&2 pow 64))`
  MP_TAC THENL
   [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64; GSYM INT_OF_NUM_CLAUSES;
                GSYM INT_OF_NUM_REM] THEN
    MP_TAC(ISPEC `u:int64` IVAL_VAL_CONG) THEN MP_TAC(ISPEC `v:int64` IVAL_VAL_CONG) THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_POW] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_REM] THEN
    REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `P = ival(u:int64) * ival(v:int64)` THEN
  ABBREV_TAC `q = P div &(2 EXP 64)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ival(iword q:int64) = q` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "q" THEN
    SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_OF_NUM_LT; EXP_LT_0; ARITH_EQ;
             INT_OF_NUM_POW; ARITH_RULE `0 < 2 EXP 64`] THEN
    UNDISCH_TAC `abs(P:int) <= &2 pow 126` THEN REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(val(word_mul u v:int64)):int = P - q * &2 pow 64` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2:int) pow 64` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`P:int`; `&(2 EXP 64):int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0; ARITH_EQ; GSYM INT_OF_NUM_POW] THEN
      MP_TAC(ISPEC `word_mul u v:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      MP_TAC(ISPEC `val(word_mul u v:int64)` INT_POS) THEN INT_ARITH_TAC;
      UNDISCH_TAC `(&(val (word_mul u v:int64)) == P:int) (mod (&2 pow 64))` THEN
      SPEC_TAC(`(&2:int) pow 64`,`M:int`) THEN
      SPEC_TAC(`&(val (word_mul u v:int64)):int`,`w:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_DIV] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(P - q * &2 pow 64) div &(2 EXP 6) = m * n - &2 pow 58 * q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INT_REDUCE_CONV THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rhs(concl th) = `P:int`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let KP_IVAL_SUB = prove
 (`!x y:int64. val x < 2 EXP 63 /\ val y < 2 EXP 63
               ==> ival(word_sub x y) = &(val x) - &(val y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (x:int64) y = iword(&(val x) - &(val y))` SUBST1_TAC THENL
   [REWRITE_TAC[IWORD_INT_SUB; GSYM WORD_IWORD; WORD_VAL];
    MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW]) THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    MP_TAC(ISPEC `val(x:int64)` INT_POS) THEN MP_TAC(ISPEC `val(y:int64)` INT_POS) THEN
    ASM_INT_ARITH_TAC]);;

let KP_IVAL_SHL1 = prove
 (`!x:int64. --(&2 pow 62) <= ival x /\ ival x < &2 pow 62
             ==> ival(word_shl x 1) = &2 * ival x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_shl (x:int64) 1 = iword(&2 * ival x)` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM IWORD_IVAL] THEN
    REWRITE_TAC[KP_IWORD_SHL] THEN CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC]);;

let KP_MUL_BOUNDS = prove
 (`!m n a b c d:int.
      a <= m /\ m <= b /\ c <= n /\ n <= d /\
      a <= &0 /\ &0 <= b /\ c <= &0 /\ &0 <= d
      ==> m * n <= max (b * d) (a * c) /\ min (a * d) (b * c) <= m * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= m:int \/ m <= &0`) THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= n:int \/ n <= &0`) THENL
   [MP_TAC(SPECL [`m:int`; `b:int`; `n:int`; `d:int`] INT_LE_MUL2) THEN
    MP_TAC(SPECL [`m:int`; `n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--a:int`; `d:int`] INT_LE_MUL);
    MP_TAC(SPECL [`b:int`; `d:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`m:int`; `--n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`b - m:int`; `--n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`b:int`; `n - c:int`] INT_LE_MUL);
    MP_TAC(SPECL [`b:int`; `d:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--m:int`; `n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`m - a:int`; `n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--a:int`; `d - n:int`] INT_LE_MUL);
    MP_TAC(SPECL [`m - a:int`; `--n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--a:int`; `n - c:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--m:int`; `--n:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--a:int`; `d:int`] INT_LE_MUL)] THEN
  ASM_REWRITE_TAC[INT_SUB_LE; INT_NEG_GE0] THEN
  REWRITE_TAC[INT_MAX; INT_MIN] THEN
  REPEAT(COND_CASES_TAC) THEN ASM_INT_ARITH_TAC);;
let KP_FORALL_1_7 = prove
 (`!P. (!k. 1 <= k /\ k <= 7 ==> P k) <=> (!k. k < 8 ==> 1 <= k ==> P k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_IMP] THEN EQ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let KP_CARRIED_EXPAND = prove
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
  REWRITE_TAC[KP_FORALL_1_7] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CONJ_ACI]);;

let KP_VAL_EXPAND = prove
 (`!m. p521_hyb_val m =
       bigdigit m 0 DIV 8 + 2 EXP 58 * bigdigit m 2 DIV 8 +
       2 EXP 116 * bigdigit m 4 DIV 8 + 2 EXP 174 * bigdigit m 6 DIV 8 +
       2 EXP 232 * bigdigit m 8 DIV 8 + 2 EXP 290 * bigdigit m 1 DIV 8 +
       2 EXP 348 * bigdigit m 3 DIV 8 + 2 EXP 406 * bigdigit m 5 DIV 8 +
       2 EXP 464 * bigdigit m 7 DIV 8`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_val; p521_hyb_limb; p521_hyb_rword] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The carry of the NEON finish (generic in the nine column lanes).         *)
(* ------------------------------------------------------------------------- *)

let KP_OUT_LANE_GEN = prove
 (`!x y:int64 a b.
      a <= 58 /\ 57 <= b
      ==> val(word_shl (word_add (word_and x (word(2 EXP a - 1))) (word_ushr y b)) 3) =
          8 * (val x MOD 2 EXP a + val y DIV 2 EXP b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD; VAL_WORD_USHR;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `val(x:int64) MOD 2 EXP a < 2 EXP 58 /\
                val(y:int64) DIV 2 EXP b < 2 EXP 7`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP a` THEN
      ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP];
      SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 64` THEN
      REWRITE_TAC[VAL_BOUND_64; GSYM EXP_ADD; LE_EXP] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `m < 2 EXP 58 /\ d < 2 EXP 7 ==> m + d < 2 EXP 64 /\ 2 EXP 3 * (m + d) < 2 EXP 64`] THEN
  ARITH_TAC);;

let KP_OUT_LANE = prove
 (`(!x y:int64. val(word_shl (word_add (word_and (word 288230376151711743) x) (word_ushr y 58)) 3) =
               8 * (val x MOD 2 EXP 58 + val y DIV 2 EXP 58)) /\
   (!x y:int64. val(word_shl (word_add (word_and (word 288230376151711743) x) (word_ushr y 57)) 3) =
               8 * (val x MOD 2 EXP 58 + val y DIV 2 EXP 57)) /\
   (!x y:int64. val(word_shl (word_add (word_and (word 144115188075855871) x) (word_ushr y 58)) 3) =
               8 * (val x MOD 2 EXP 57 + val y DIV 2 EXP 58))`,
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN
  REWRITE_TAC[ARITH_RULE `288230376151711743 = 2 EXP 58 - 1`;
              ARITH_RULE `144115188075855871 = 2 EXP 57 - 1`] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC KP_OUT_LANE_GEN THEN
  ARITH_TAC);;

let KP_DIVMOD58 = prove
 (`!x:int64. val x = 288230376151711744 * (val x DIV 288230376151711744) +
                     val x MOD 288230376151711744 /\
             val x DIV 288230376151711744 < 64 /\
             val x MOD 288230376151711744 < 288230376151711744`,
  GEN_TAC THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN ARITH_TAC);;
let KP_DIVMOD57 = prove
 (`!x:int64. val x = 144115188075855872 * (val x DIV 144115188075855872) +
                     val x MOD 144115188075855872 /\
             val x DIV 144115188075855872 < 128 /\
             val x MOD 144115188075855872 < 144115188075855872`,
  GEN_TAC THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let KP_GEN_DIVMOD_TAC =

  let q n c i = mk_binop `DIV` (mk_comb(`val:int64->num`,c)) (mk_small_numeral n), mk_var("q"^string_of_int i,`:num`)
  and m n c i = mk_binop `MOD` (mk_comb(`val:int64->num`,c)) (mk_small_numeral n), mk_var("m"^string_of_int i,`:num`)
  and v c i = mk_comb(`val:int64->num`,c), mk_var("v"^string_of_int i,`:num`) in
  let n58 = 288230376151711744 and n57 = 144115188075855872 in
  fun cs ->
    let pairs = List.mapi (fun i c -> (i,c)) cs in
    MAP_EVERY (fun (i,c) -> MP_TAC(SPEC c (if i = 8 then KP_DIVMOD57 else KP_DIVMOD58))) pairs THEN
    MAP_EVERY (fun (i,c) -> let n = if i = 8 then n57 else n58 in
                 SPEC_TAC(q n c i) THEN SPEC_TAC(m n c i)) pairs THEN
    MAP_EVERY (fun (i,c) -> SPEC_TAC(v c i)) pairs THEN
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC));;

(* The carry of the leaf finish: output limbs from the nine column lanes   *)

let KP_OUT_LEMMA = prove
 (`!C0 C1 C2 C3 C4 C5 C6 C7 C8 J:int64.
     p521_hyb_carried
       (bignum_of_wordlist
        [word_shl (word_add (word_and (word 288230376151711743) C0) (word_ushr C8 57)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C5) (word_ushr C4 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C1) (word_ushr C0 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C6) (word_ushr C5 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C2) (word_ushr C1 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C7) (word_ushr C6 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C3) (word_ushr C2 58)) 3;
         word_shl (word_add (word_and (word 144115188075855871) C8) (word_ushr C7 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C4) (word_ushr C3 58)) 3;
         J]) /\
     &(p521_hyb_val
        (bignum_of_wordlist
        [word_shl (word_add (word_and (word 288230376151711743) C0) (word_ushr C8 57)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C5) (word_ushr C4 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C1) (word_ushr C0 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C6) (word_ushr C5 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C2) (word_ushr C1 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C7) (word_ushr C6 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C3) (word_ushr C2 58)) 3;
         word_shl (word_add (word_and (word 144115188075855871) C8) (word_ushr C7 58)) 3;
         word_shl (word_add (word_and (word 288230376151711743) C4) (word_ushr C3 58)) 3;
         J])):int =
       &(val(C0:int64)) +
       &2 pow 58 * &(val(C1:int64)) +
       &2 pow 116 * &(val(C2:int64)) +
       &2 pow 174 * &(val(C3:int64)) +
       &2 pow 232 * &(val(C4:int64)) +
       &2 pow 290 * &(val(C5:int64)) +
       &2 pow 348 * &(val(C6:int64)) +
       &2 pow 406 * &(val(C7:int64)) +
       &2 pow 464 * &(val(C8:int64)) -
       &p_521 * &(val C8 DIV 2 EXP 57)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[KP_CARRIED_EXPAND; KP_VAL_EXPAND] THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[KP_OUT_LANE] THEN SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  KP_GEN_DIVMOD_TAC (map (fun i -> mk_var("C"^string_of_int i,`:int64`)) (0--8)) THEN
  CONJ_TAC THENL [REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p_521; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* The NEON finish of the kp leaves: from the old room words and the extra   *)
(* term to a carried output congruent to the pending product plus extra.     *)
(* ========================================================================= *)

let kp_rvars = map (fun i -> mk_var("r_"^string_of_int i,`:int64`)) (0--89);;
let kp_rlist = mk_list(kp_rvars,`:int64`);;
let kp_rbig = mk_comb(`bignum_of_wordlist`,kp_rlist);;

let KP_WORD_BIGDIGIT = prove
 (`!l i. i < LENGTH l ==> word(bigdigit (bignum_of_wordlist l) i):int64 = EL i l`,
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; WORD_VAL]);;

let kp_rdig_ths =
  let lth = (REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV)
              (mk_comb(`LENGTH:(int64)list->num`,kp_rlist)) in
  map (fun i ->
    let ith = ISPECL [kp_rlist; mk_small_numeral i] KP_WORD_BIGDIGIT in
    let ant = lhand(concl ith) in
    let antth = EQT_ELIM((RAND_CONV(K lth) THENC NUM_REDUCE_CONV) ant) in
    CONV_RULE (RAND_CONV EL_CONV) (MP ith antth)) (0--89);;

(* p521_kp_out (bignum_of_wordlist [r_0; ...; r_89]) e0 .. e4 = explicit    *)

let KP_OUT_EXPAND =
  let tm = list_mk_comb(`p521_kp_out`,
            [kp_rbig;`e0:int128`;`e1:int128`;`e2:int128`;`e3:int128`;`e4:int128`]) in
  (REWRITE_CONV[p521_kp_out] THENC REWRITE_CONV kp_rdig_ths) tm;;

let kp_lanes_r = dest_list(rand(rand(concl KP_OUT_EXPAND)));;

let kp_lane_parts l =
  match l with
    Comb(Comb(Const("word_shl",_),Comb(Comb(Const("word_add",_),
      Comb(Comb(Const("word_and",_),m),x)),Comb(Comb(Const("word_ushr",_),y),n))),_) -> (x,y)
  | _ -> failwith "kp_lane_parts";;

(* The nine column lanes C0..C8 (limb order) and the junk lane *)

let kp_cols9, kp_junk =
  let parts = map kp_lane_parts (butlast kp_lanes_r) in
  let masked = map fst parts and shifted = map snd parts in
  let col k = el (assoc k [0,0; 5,1; 1,2; 6,3; 2,4; 7,5; 3,6; 8,7; 4,8]) masked in
  let cs = map col (0--8) in
  let shk = [8;4;0;5;1;6;2;7;3] in
  if forall2 (fun s k -> s = el k cs) shifted shk then (cs, last kp_lanes_r)
  else failwith "kp_cols9: unexpected lane shape";;

(* The room words: classify into products (lo, hi pairs) *)

type kp_pair = { lo : int; hi : int; signed : bool; i : int; j : int; w : int };;

let kp_pairs =
  let ws = dest_list(rand(rhs(snd(strip_forall(concl p521_kp_roomw))))) in
  let idx v = int_of_string(String.sub (fst(dest_var v)) 1 1) in
  let key a b = (a,b) in
  let los = ref [] and his = ref [] in
  List.iteri (fun k t ->
    match t with
      Comb(Comb(Const("word_mul",_),a),b) -> los := (key a b,k) :: !los
    | Comb(Const("word",_),Comb(Comb(Const("DIV",_),Comb(Comb(Const("*",_),
        Comb(Const("val",_),a)),Comb(Const("val",_),b))),_)) ->
        his := (key a b,(k,false)) :: !his
    | Comb(Const("iword",_),Comb(Comb(Const("div",_),Comb(Comb(Const("int_mul",_),
        Comb(Const("ival",_),a)),Comb(Const("ival",_),b))),_)) ->
        his := (key a b,(k,true)) :: !his
    | _ -> failwith ("kp_pairs: " ^ string_of_term t)) ws;
  map (fun ((a,b),l) ->
    let (h,sg) = assoc (a,b) !his in
    if is_var a then { lo = l; hi = h; signed = sg; i = idx a; j = idx a; w = 0 } else
    let xi,xj = dest_binop `word_sub:int64->int64->int64` a in
    let w,yd = match b with
        Comb(Comb(Const("word_shl",_),y),_) -> 2,y
      | _ -> 1,b in
    let yi,yj = dest_binop `word_sub:int64->int64->int64` yd in
    if idx yi <> idx xi || idx yj <> idx xj then failwith "kp_pairs: index mismatch" else
    { lo = l; hi = h; signed = sg; i = idx xi; j = idx xj; w = w }) (rev !los);;

let kp_hi_signed = map (fun p -> p.hi) (filter (fun p -> p.signed) kp_pairs);;

let kp_sgn_r t = match t with Var(n,_) ->
    (String.length n > 2 && String.sub n 0 2 = "r_" &&
     mem (int_of_string (String.sub n 2 (String.length n - 2))) kp_hi_signed)
  | _ -> false;;

(* The statement of the abstract finish lemma *)

let kp_lim_str j =
  if j = 0 then "&2 pow 58 + &128" else if j = 7 then "&2 pow 57 + &64"
  else "&2 pow 58 + &64";;

let kp_pair_str p =
  let hi = if p.signed then Printf.sprintf "ival r_%d" p.hi
           else Printf.sprintf "&(val r_%d)" p.hi in
  let prod =
    if p.w = 0 then Printf.sprintf "X%d * Y%d" p.i p.i
    else if p.w = 1 then Printf.sprintf "(X%d - X%d) * (Y%d - Y%d)" p.i p.j p.i p.j
    else Printf.sprintf "(X%d - X%d) * (&2 * (Y%d - Y%d))" p.i p.j p.i p.j in
  Printf.sprintf "&(val r_%d DIV 2 EXP 6) + &2 pow 58 * %s = %s" p.lo hi prod;;

let kp_sum_str v =
  String.concat " + "
   (List.mapi (fun k j -> if k = 0 then Printf.sprintf "%s%d" v j
                else Printf.sprintf "&2 pow %d * %s%d" (58 * k) v j)
     [0;2;4;6;8;1;3;5;7]);;

let kp_finish_abs_tm =
  let rs = String.concat " " (map (fun i -> Printf.sprintf "(r_%d:int64)" i) (0--89)) in
  let xs = String.concat " " (map (fun i -> Printf.sprintf "(X%d:int)" i) (0--8)) in
  let ys = String.concat " " (map (fun i -> Printf.sprintf "(Y%d:int)" i) (0--8)) in
  let bnds = String.concat " /\\\n    "
    (map (fun j -> Printf.sprintf "&0 <= X%d /\\ X%d < %s /\\ &0 <= Y%d /\\ Y%d < %s"
                     j j (kp_lim_str j) j j (kp_lim_str j)) (0--8)) in
  let prs = String.concat " /\\\n    " (map kp_pair_str kp_pairs) in
  let rl = "bignum_of_wordlist [" ^
           String.concat "; " (map (fun i -> Printf.sprintf "r_%d" i) (0--89)) ^ "]" in
  let out = "p521_kp_out (" ^ rl ^ ") e0 e1 e2 e3 e4" in
  let s = Printf.sprintf
   "!%s %s %s (e0:int128) (e1:int128) (e2:int128) (e3:int128) (e4:int128).\n    %s /\\\n    %s /\\\n    p521_kp_extra_ok e0 e1 e2 e3 e4\n    ==> p521_hyb_carried (%s) /\\\n        (&(p521_hyb_val (%s)) ==\n         (%s) * (%s) + p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521)"
   rs xs ys bnds prs out out (kp_sum_str "X") (kp_sum_str "Y") in
  parse_term s;;

(* ------------------------------------------------------------------------- *)
(* Atom bounds and helper lemmas.                                            *)
(* ------------------------------------------------------------------------- *)

let KP_LO_BOUND = prove
 (`!x:int64. &0 <= &(val x DIV 2 EXP 6):int /\ &(val x DIV 2 EXP 6):int < &2 pow 58`,
  GEN_TAC THEN REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let KP_HI_FROM_PROD = prove
 (`!lo hi P L U:int.
        (&0 <= lo /\ lo < &2 pow 58) /\ lo + &2 pow 58 * hi = P /\
        (P <= U /\ L <= P)
        ==> &2 pow 58 * hi <= U /\ L - &2 pow 58 < &2 pow 58 * hi`,
  INT_ARITH_TAC);;

let KP_INT_VAL_IWORD64 = prove
 (`!x. &0 <= x /\ x < &2 pow 64 ==> &(val(iword x:int64)) = x`,
  REWRITE_TAC[GSYM DIMINDEX_64; INT_VAL_IWORD]);;

let KP_LO_EQ = INT_ARITH `!a b c:int. a + b = c ==> a = c - b`;;

let KP_NUMEVAL_CONV =
  REWRITE_CONV[INT_MAX; INT_MIN] THENC INT_REDUCE_CONV THENC REWRITE_CONV[];;

(* W with p * W = d coefficientwise, d in INT_POLY_CONV normal form *)

let kp_poly_witness p d =
  let rec summands t = match t with
      Comb(Comb(Const("int_add",_),a),b) -> summands a @ summands b
    | _ -> [t] in
  let cm t =
    if is_intconst t then (dest_intconst t, None) else
    match t with
      Comb(Comb(Const("int_mul",_),c),m) when is_intconst c -> (dest_intconst c, Some m)
    | _ -> (Num.num_of_int 1, Some t) in
  let mk1 (c,m) =
    if not (mod_num c p =/ Num.num_of_int 0) then
      failwith ("kp_poly_witness: coefficient not divisible: " ^ string_of_num c) else
    let q = mk_intconst (quo_num c p) in
    match m with None -> q | Some m -> mk_binop `( * ):int->int->int` q m in
  let ts = map (mk1 o cm) (summands d) in
  if ts = [] then `&0:int` else end_itlist (mk_binop `( + ):int->int->int`) ts;;

(* Goal (a == b) (mod &p_521) with a - b divisible by p_521 as a polynomial *)

let KP_CONG_POLY_TAC =
  REWRITE_TAC[p_521] THEN fun (asl,w) ->
  let pn = dest_numeral(rhs(concl p_521)) in
  let n,a,b = match w with
      Comb(Comb(Comb(Const("int_congruent",_),a),b),n) -> n,a,b
    | _ -> (let c,n = dest_comb w in let c,b = dest_comb c in
            let c,a = dest_comb c in n,a,b) in
  let d = mk_binop `( - ):int->int->int` a b in
  let dth = INT_POLY_CONV d in
  let wt = kp_poly_witness pn (rhs(concl dth)) in
  (REWRITE_TAC[int_congruent] THEN EXISTS_TAC wt THEN
   CONV_TAC(BINOP_CONV INT_POLY_CONV) THEN REFL_TAC) (asl,w);;

(* Linear integer arithmetic with the leaf atoms abstracted to variables *)

let kp_lin_prove tm =
  let is_atom u =
    match u with
      Comb(Const("int_of_num",_),Comb(Const("val",_),Var(_,_))) -> true
    | Comb(Const("int_of_num",_),Comb(Comb(Const("DIV",_),Comb(Const("val",_),Var(_,_))),_)) -> true
    | Comb(Const("ival",_),Var(_,_)) -> true
    | Comb(Comb(Const("div",_),Comb(Const("ival",_),_)),_) -> true
    | _ -> false in
  let ats = setify (find_terms is_atom tm) in
  let vs = map (fun i -> mk_var("kp_a"^string_of_int i,`:int`)) (1--length ats) in
  let th = INT_ARITH (subst (zip vs ats) tm) in
  INST (zip ats vs) th;;

(* ------------------------------------------------------------------------- *)
(* The abstract finish lemma.                                                *)
(* ------------------------------------------------------------------------- *)

let kp_col_iw = map (KP_IWORD_CONV kp_sgn_r) kp_cols9;;

let KP_FINISH_ABS =
  let vs, body = strip_forall kp_finish_abs_tm in
  let ant, cncl = dest_imp body in
  let hyps = conjuncts ant in
  let xv c j = mk_var(c^string_of_int j,`:int`) in
  let findh p = ASSUME(find p hyps) in
  let lbnd c j = findh (fun t -> try let l,r = dest_binop `(<=):int->int->bool` t in
                          l = `&0:int` && r = xv c j with Failure _ -> false)
  and ubnd c j = findh (fun t -> try let l,r = dest_binop `(<):int->int->bool` t in
                          l = xv c j with Failure _ -> false) in
  let amax j = if j = 0 then 288230376151711871 else if j = 7 then 144115188075855935
               else 288230376151711807 in
  let ic n = if n >= 0 then mk_intconst (Num.num_of_int n)
             else mk_intconst (Num.minus_num (Num.num_of_int (-n))) in
  let rvar k = mk_var("r_"^string_of_int k,`:int64`) in
  (* per-pair facts *)
  let pairfacts p =
    let eqth = findh (fun t -> is_eq t &&
       can (find_term ((=) (rvar p.lo))) (lhs t)) in
    let lo,hi = let l = lhs(concl eqth) in lhand l, rand(rand l) in
    let m,n = dest_binop `( * ):int->int->int` (rhs(concl eqth)) in
    let a,b,c,d =
      if p.w = 0 then 0,amax p.i,0,amax p.i
      else -(amax p.j),amax p.i,-(p.w * amax p.j),p.w * amax p.i in
    let bnds = [lbnd "X" p.i; ubnd "X" p.i; lbnd "X" p.j; ubnd "X" p.j;
                lbnd "Y" p.i; ubnd "Y" p.i; lbnd "Y" p.j; ubnd "Y" p.j] in
    let bconj = end_itlist CONJ bnds in
    let goals = list_mk_conj
      [mk_binop `(<=):int->int->bool` (ic a) m; mk_binop `(<=):int->int->bool` m (ic b);
       mk_binop `(<=):int->int->bool` (ic c) n; mk_binop `(<=):int->int->bool` n (ic d);
       mk_binop `(<=):int->int->bool` (ic a) `&0:int`; mk_binop `(<=):int->int->bool` `&0:int` (ic b);
       mk_binop `(<=):int->int->bool` (ic c) `&0:int`; mk_binop `(<=):int->int->bool` `&0:int` (ic d)] in
    let mnth = MP (INT_ARITH (mk_imp(concl bconj,goals))) bconj in
    let multh = CONV_RULE KP_NUMEVAL_CONV
                  (MP (SPECL [m;n;ic a;ic b;ic c;ic d] KP_MUL_BOUNDS) mnth) in
    let multh' = CONJ (CONJUNCT1 multh) (CONJUNCT2 multh) in
    let loth = SPEC (rvar p.lo) KP_LO_BOUND in
    let hith = MATCH_MP KP_HI_FROM_PROD (CONJ loth (CONJ eqth multh')) in
    let hith' = if p.signed then hith else
                CONJ hith (SPEC (mk_comb(`val:int64->num`,rvar p.hi)) INT_POS) in
    (p, eqth, lo, hi, loth, hith') in
  let pfs = map pairfacts kp_pairs in
  (* extra-term bounds *)
  let exth = CONV_RULE (DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[p521_kp_extra_ok; p521_kp_xl; INT_ABS_BOUNDS]
       (findh (fun t -> try fst(dest_const(fst(strip_comb t))) = "p521_kp_extra_ok"
                        with Failure _ -> false))) in
  let exfacts = CONJUNCTS exth in
  (* column bounds *)
  let colbound th =
    let it = rand(rand(concl th)) in
    let mentions t = can (find_term (fun u -> u = t)) it in
    let facts =
      flat (map (fun (p,_,lo,hi,loth,hith) ->
              (if mentions lo then [loth] else []) @
              (if mentions hi then [hith] else [])) pfs) @
      filter (fun f -> exists mentions (find_terms (fun u -> try
                 fst(dest_const(fst(strip_comb u))) = "ival" with Failure _ -> false) (concl f)))
             exfacts in
    let fconj = end_itlist CONJ facts in
    let goal = mk_conj(mk_binop `(<=):int->int->bool` `&0:int` it,
                       mk_binop `(<):int->int->bool` it `(&2 pow 64):int`) in
    let bth = MP (kp_lin_prove (mk_imp(concl fconj,goal))) fconj in
    let vth = AP_TERM `int_of_num` (AP_TERM `val:int64->num` th) in
    TRANS vth (MP (SPEC it KP_INT_VAL_IWORD64) bth) in
  let vths = map colbound kp_col_iw in
  let lemth = SPECL (kp_cols9 @ [kp_junk]) KP_OUT_LEMMA in
  let lemth' = CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV vths))) lemth in
  let loeqs = map (fun (_,eqth,_,_,_,_) -> MATCH_MP KP_LO_EQ eqth) pfs in
  let tterm = mk_comb(`int_of_num`,
     mk_binop `DIV` (mk_comb(`val:int64->num`,el 8 kp_cols9)) `2 EXP 57`) in
  let th = TAC_PROOF((map (fun t -> ("",ASSUME t)) hyps, cncl),
    REWRITE_TAC[KP_OUT_EXPAND; lemth'] THEN
    SPEC_TAC(tterm,`t:int`) THEN GEN_TAC THEN
    REWRITE_TAC loeqs THEN
    REWRITE_TAC[p521_kp_extra; p521_kp_xl] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    KP_CONG_POLY_TAC) in
  let th' = itlist PROVE_HYP (CONJUNCTS (ASSUME ant)) th in
  GENL vs (DISCH ant th');;

(* ------------------------------------------------------------------------- *)
(* The finish lemma for the room of two word lists, then for two R-forms.    *)
(* ------------------------------------------------------------------------- *)

let KP_IVAL_SUB8 = prove
 (`!x y:int64. val x MOD 8 = 0 /\ val y MOD 8 = 0 /\
               val x < 2 EXP 62 /\ val y < 2 EXP 62
               ==> ival(word_sub x y) = &8 * (&(val x DIV 8) - &(val y DIV 8)) /\
                   --(&2 pow 62) <= ival(word_sub x y) /\ ival(word_sub x y) < &2 pow 62`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_sub x y:int64) = &(val x) - &(val y)` SUBST1_TAC THENL
   [MATCH_MP_TAC KP_IVAL_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 62` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(x:int64) = 8 * val x DIV 8 /\ val(y:int64) = 8 * val y DIV 8` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`val(x:int64) < 2 EXP 62`; `val(y:int64) < 2 EXP 62`] THEN
  SPEC_TAC(`val(x:int64) DIV 8`,`a:num`) THEN SPEC_TAC(`val(y:int64) DIV 8`,`b:num`) THEN
  SPEC_TAC(`val(x:int64)`,`u:num`) THEN SPEC_TAC(`val(y:int64)`,`v:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_INT_ARITH_TAC);;
let KP_CROSS1_PAIR = prove
 (`!xi xj yi yj:int64.
     val xi MOD 8 = 0 /\ val xj MOD 8 = 0 /\ val yi MOD 8 = 0 /\ val yj MOD 8 = 0 /\
     val xi < 2 EXP 62 /\ val xj < 2 EXP 62 /\ val yi < 2 EXP 62 /\ val yj < 2 EXP 62
     ==> &(val(word_mul (word_sub xi xj) (word_sub yi yj)) DIV 2 EXP 6) +
         &2 pow 58 * ival(iword((ival(word_sub xi xj) * ival(word_sub yi yj)) div
                                &(2 EXP 64)):int64) =
         (&(val xi DIV 8) - &(val xj DIV 8)) * (&(val yi DIV 8) - &(val yj DIV 8))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KP_CROSS_PAIR THEN
  MP_TAC(SPECL [`xi:int64`; `xj:int64`] KP_IVAL_SUB8) THEN
  MP_TAC(SPECL [`yi:int64`; `yj:int64`] KP_IVAL_SUB8) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[]);;

let KP_CROSS2_PAIR = prove
 (`!xi xj yi yj:int64.
     val xi MOD 8 = 0 /\ val xj MOD 8 = 0 /\ val yi MOD 8 = 0 /\ val yj MOD 8 = 0 /\
     val xi < 2 EXP 62 /\ val xj < 2 EXP 62 /\ val yi < 2 EXP 62 /\ val yj < 2 EXP 62
     ==> &(val(word_mul (word_sub xi xj) (word_shl (word_sub yi yj) 1)) DIV 2 EXP 6) +
         &2 pow 58 * ival(iword((ival(word_sub xi xj) * ival(word_shl (word_sub yi yj) 1)) div
                                &(2 EXP 64)):int64) =
         (&(val xi DIV 8) - &(val xj DIV 8)) * (&2 * (&(val yi DIV 8) - &(val yj DIV 8)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KP_CROSS_PAIR THEN
  MP_TAC(SPECL [`xi:int64`; `xj:int64`] KP_IVAL_SUB8) THEN
  MP_TAC(SPECL [`yi:int64`; `yj:int64`] KP_IVAL_SUB8) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let e = CONJUNCT1 th and lu = CONJUNCT2 th in
    MP_TAC(TRANS (MP (SPEC `word_sub yi yj:int64` KP_IVAL_SHL1) lu)
                 (AP_TERM `( * ) (&2:int)` e))) THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN INT_ARITH_TAC);;

let KP_LT62 = prove
 (`!x:int64 b. val x MOD 8 = 0 /\ val x DIV 8 < b /\ b <= 2 EXP 58 + 128
               ==> val x < 2 EXP 62`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(x:int64) = 8 * val x DIV 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let kp_lim_num_str j =
  if j = 0 then "2 EXP 58 + 128" else if j = 7 then "2 EXP 57 + 64"
  else "2 EXP 58 + 64";;

let kp_finish_w_tm =
  let xs = String.concat " " ("(x0:int64)" :: map (fun i -> "x"^string_of_int i) (1--8)) in
  let ys = String.concat " " ("(y0:int64)" :: map (fun i -> "y"^string_of_int i) (1--8)) in
  let xa = String.concat " " (map (fun i -> "x"^string_of_int i) (0--8)) in
  let ya = String.concat " " (map (fun i -> "y"^string_of_int i) (0--8)) in
  let mods v = map (fun j -> Printf.sprintf "val %s%d MOD 8 = 0" v j) (0--8) in
  let divs v = map (fun j -> Printf.sprintf "val %s%d DIV 8 < %s" v j (kp_lim_num_str j)) (0--8) in
  let hy = String.concat " /\\\n    " (mods "x" @ mods "y" @ divs "x" @ divs "y") in
  let sm v = String.concat " + "
   (List.mapi (fun k j -> if k = 0 then Printf.sprintf "&(val %s%d DIV 8)" v j
                else Printf.sprintf "&2 pow %d * &(val %s%d DIV 8)" (58 * k) v j)
     [0;2;4;6;8;1;3;5;7]) in
  let out = "p521_kp_out (p521_kp_roomw " ^ xa ^ " " ^ ya ^ ") e0 e1 e2 e3 e4" in
  parse_term (Printf.sprintf
   "!%s %s (e0:int128) (e1:int128) (e2:int128) (e3:int128) (e4:int128).\n    %s /\\\n    p521_kp_extra_ok e0 e1 e2 e3 e4\n    ==> p521_hyb_carried (%s) /\\\n        (&(p521_hyb_val (%s)) ==\n         (%s) * (%s) + p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521)"
   xs ys hy out out (sm "x") (sm "y"));;

let KP_FINISH_W = prove
 (kp_finish_w_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> MAP_EVERY (fun j ->
     let x = mk_var(v^string_of_int j,`:int64`) in
     SUBGOAL_THEN (mk_binop `(<):num->num->bool` (mk_comb(`val:int64->num`,x)) `2 EXP 62`)
       ASSUME_TAC THENL
      [MATCH_MP_TAC KP_LT62 THEN EXISTS_TAC (parse_term (kp_lim_num_str j)) THEN
       ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]) (0--8)) ["x";"y"] THEN
  REWRITE_TAC[p521_kp_roomw] THEN MATCH_MP_TAC KP_FINISH_ABS THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC KP_DIAG_PAIR THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC KP_CROSS1_PAIR THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC KP_CROSS2_PAIR THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[INT_POS] THEN NO_TAC;
         REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[]]);;

let KP_FINISH = prove
 (`!c d e0 e1 e2 e3 e4.
     p521_hyb_carried c /\ p521_hyb_carried d /\ p521_kp_extra_ok e0 e1 e2 e3 e4
     ==> p521_hyb_carried (p521_kp_out (p521_kp_room c d) e0 e1 e2 e3 e4) /\
         (&(p521_hyb_val (p521_kp_out (p521_kp_room c d) e0 e1 e2 e3 e4)) ==
          &(p521_hyb_val c) * &(p521_hyb_val d) + p521_kp_extra e0 e1 e2 e3 e4)
         (mod &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[KP_CARRIED_EXPAND])
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[KP_CARRIED_EXPAND]) ASSUME_TAC)) THEN
  REWRITE_TAC[p521_kp_room] THEN
  SUBST1_TAC(SPEC `c:num` KP_VAL_EXPAND) THEN SUBST1_TAC(SPEC `d:num` KP_VAL_EXPAND) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  MP_TAC(SPECL
   (map (fun j -> mk_comb(`word:num->int64`,mk_binop `bigdigit` `c:num` (mk_small_numeral j))) (0--8) @
    map (fun j -> mk_comb(`word:num->int64`,mk_binop `bigdigit` `d:num` (mk_small_numeral j))) (0--8) @
    [`e0:int128`;`e1:int128`;`e2:int128`;`e3:int128`;`e4:int128`]) KP_FINISH_W) THEN
  REWRITE_TAC[VAL_WORD_BIGDIGIT] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Stepping and final-state machinery for the kp leaf proofs.                *)
(* ========================================================================= *)

(* SIMD lane simplification after each step *)

let KP_SIMD_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  PURE_REWRITE_CONV[WORD_SHL_ZERO];;

let KP_SIMD_TAC =
  let simdable = can (term_match [] `read X (s:armstate):int128 = whatever`) in
  TRY(FIRST_X_ASSUM
   (ASSUME_TAC o CONV_RULE(RAND_CONV KP_SIMD_CONV) o check (simdable o concl)));;

let KP_STEP_TAC execth n = ARM_STEPS_TAC execth [n] THEN KP_SIMD_TAC;;

(* Memory-read sizes 8 * k so that BIGNUM_LDIGITIZE_TAC applies *)

let KP_TO_8N_TAC =
  let conv t =
    if is_numeral t then
      let k = dest_small_numeral t in
      if k mod 8 = 0 && k > 8 then
        ARITH_RULE(mk_eq(t,mk_binop `( * ):num->num->num` `8` (mk_small_numeral(k / 8))))
      else failwith "" else failwith "" in
  let ok th = let c = concl th in
    is_eq c && can (find_term (fun u -> u = `bytes:int64#num->(int64->byte,num)component`)) (lhs c) in
  RULE_ASSUM_TAC(fun th -> if ok th then CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV conv)) th else th);;

let KP_TO_8N_BASE_TAC base =
  let conv t =
    if is_numeral t then
      let k = dest_small_numeral t in
      if k mod 8 = 0 && k > 8 then
        ARITH_RULE(mk_eq(t,mk_binop `( * ):num->num->num` `8` (mk_small_numeral(k / 8))))
      else failwith "" else failwith "" in
  let ok th = let c = concl th in
    is_eq c &&
    (match lhs c with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),_)))),_) -> a = base
     | _ -> false) in
  RULE_ASSUM_TAC(fun th -> if ok th then
    CONV_RULE(LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV conv)))))) th
    else th);;

(* Discard the bytes64 facts at base or base + offset *)

let KP_DISCARD_MEM_TAC base =
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    is_eq c &&
    (match lhs c with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const("bytes64",_),a))),_) ->
          (a = base || (is_comb a && is_comb(rator a) && rand(rator a) = base))
     | _ -> false));;

(* Replace the bytes128 facts at base or base + offset by bytes64 facts *)

let KP_SPLIT128_TAC base : tactic = fun (asl,w) ->
  let is128 th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes128",_),a))),_)),_) ->
          a = base || (is_comb a && is_comb(rator a) && rand(rator a) = base)
    | _ -> false in
  let olds = filter (fun (_,th) -> is128 th) asl in
  let split th =
    let th1 = CONV_RULE (READ_MEMORY_SPLIT_CONV 1) th in
    CONJUNCTS (CONV_RULE (BINOP_CONV (RAND_CONV KP_SIMD_CONV)) th1) in
  let news = flat (map (fun (_,th) -> split th) olds) in
  (DISCARD_ASSUMPTIONS_TAC is128 THEN MAP_EVERY ASSUME_TAC news) (asl,w);;

(* word(bigdigit (bignum_of_wordlist l) i) = EL i l, evaluated, for all i *)

let kp_word_bigdigit_ths l =
  let n = length(dest_list l) in
  let lth = (REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV)
              (mk_comb(mk_const("LENGTH",[`:int64`,`:A`]),l)) in
  map (fun i ->
    let ith = ISPECL [l; mk_small_numeral i] KP_WORD_BIGDIGIT in
    let ant = lhand(concl ith) in
    let antth = EQT_ELIM((RAND_CONV(K lth) THENC NUM_REDUCE_CONV) ant) in
    CONV_RULE (RAND_CONV EL_CONV) (MP ith antth)) (0--(n-1));;

let kp_wlist c n =
  mk_list(map (fun i -> mk_var(c^string_of_int i,`:int64`)) (0--(n-1)),`:int64`);;

let kp_lanes_ths = kp_word_bigdigit_ths (rand(rand(concl KP_OUT_EXPAND)));;

(* Replace v by its digitization bignum_of_wordlist [...] in the goal *)

let KP_UNDIGITIZE_TAC v =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = v));;

let KP_WORD_MUL_EQ = prove
 (`!x y:int64. word(val x * val y) = word_mul x y`,
  REWRITE_TAC[word_mul; modular]);;

(* The two rooms are the halves of a 2048-aligned 2048-byte block *)

let KP_ROOMS = prove
 (`!rn ro:int64.
      aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)
      ==> word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
          nonoverlapping (rn,720) (ro,720)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:int64. 2048 divides val x <=> word_and x (word 2047) = word 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_AND_MASK_WORD;
      ARITH_RULE `2047 = 2 EXP 11 - 1`] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (CONJ_TAC THENL [POP_ASSUM MP_TAC THEN CONV_TAC BITBLAST_RULE; NONOVERLAPPING_TAC]));;

(* The end of an exact main-body proof: new room, output, Q5..Q9 *)

let KP_EXACT_FINAL_TAC digvars =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY KP_UNDIGITIZE_TAC digvars THEN
  KP_SPLIT128_TAC `pz:int64` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p521_kp_room] THEN
    REWRITE_TAC(kp_word_bigdigit_ths (kp_wlist "a_" 10) @
                kp_word_bigdigit_ths (kp_wlist "b_" 10)) THEN
    REWRITE_TAC[p521_kp_roomw] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ARITH_RULE `720 = 8 * 90`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; KP_WORD_MUL_EQ];
    REWRITE_TAC[KP_OUT_EXPAND] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ARITH_RULE `80 = 8 * 10`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[KP_OUT_EXPAND] THEN REWRITE_TAC kp_lanes_ths;
    REWRITE_TAC[KP_OUT_EXPAND] THEN REWRITE_TAC kp_lanes_ths;
    REWRITE_TAC[KP_OUT_EXPAND] THEN REWRITE_TAC kp_lanes_ths;
    REWRITE_TAC[KP_OUT_EXPAND] THEN REWRITE_TAC kp_lanes_ths;
    REWRITE_TAC[KP_OUT_EXPAND] THEN REWRITE_TAC kp_lanes_ths];;

(* Expand read (memory :> bytes(addr,8k)) s into bignum_of_wordlist of the *)
(* bytes64 reads (anywhere in the goal), for the given address            *)

let KP_BYTES_EXPAND_CONV addr : conv = fun tm ->
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
       Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),n)))),_)
    when a = addr && is_numeral n && dest_small_numeral n mod 8 = 0 ->
      let k = dest_small_numeral n / 8 in
      let eth = ARITH_RULE(mk_eq(n,mk_binop `( * ):num->num->num` `8` (mk_small_numeral k))) in
      (RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV(K eth))))) THENC
       BIGNUM_LEXPAND_CONV) tm
  | _ -> failwith "KP_BYTES_EXPAND_CONV";;

(* Substitute the digitized form for v everywhere (goal and assumptions) *)

let KP_UNDIGITIZE_ALL_TAC v =
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = v));;

(* ========================================================================= *)
(* The Z = 1 tails of the kp leaves: the carry of the tail lanes.           *)
(* A tail lane L (memory word index m) is 8 * (a sum of limbs); the new     *)
(* limb at word m is (L & (M * 8)) + ((L' - (L' & (M' * 8))) >> 58 or 57).  *)
(* ========================================================================= *)

let KP_MOD8_WORD = prove
 (`!x:int64. val x MOD 8 = 0 <=> word_and x (word 7) = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; ARITH_RULE `7 = 2 EXP 3 - 1`;
    VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV);;

let KP_TAIL_BITS = prove
 (`(!x:int64. word_and x (word 7) = word 0
      ==> word_and (word 2305843009213693944) x = word_and x (word 2305843009213693951)) /\
   (!x:int64. word_and x (word 7) = word 0
      ==> word_and (word 1152921504606846968) x = word_and x (word 1152921504606846975)) /\
   (!y:int64. word_and y (word 7) = word 0
      ==> word_ushr (word_sub y (word_and (word 2305843009213693944) y)) 58 =
          word_shl (word_ushr y 61) 3) /\
   (!y:int64. word_and y (word 7) = word 0
      ==> word_ushr (word_sub y (word_and (word 1152921504606846968) y)) 57 =
          word_shl (word_ushr y 60) 3)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC BITBLAST_RULE);;

let KP_TAIL_NUM = prove
 (`!X Y a b. X MOD 8 = 0 /\ Y < 2 EXP 64 /\ a <= 58 /\ 57 <= b
     ==> (X MOD 2 EXP (a + 3) + (2 EXP 3 * Y DIV 2 EXP (b + 3)) MOD 2 EXP 64) MOD 2 EXP 64 =
         8 * ((X DIV 8) MOD 2 EXP a + (Y DIV 8) DIV 2 EXP b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (a + 3) = 8 * 2 EXP a /\ 2 EXP (b + 3) = 8 * 2 EXP b`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X = 8 * X DIV 8` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT2; GSYM DIV_DIV; ARITH_RULE `2 EXP 3 = 8`] THEN
  SUBGOAL_THEN `(X DIV 8) MOD 2 EXP a < 2 EXP 58 /\ (Y DIV 8) DIV 2 EXP b < 16`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP a` THEN
      ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ASM_ARITH_TAC;
      TRANS_TAC LET_TRANS `(Y DIV 8) DIV 2 EXP 57` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIV_MONO2 THEN ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ASM_ARITH_TAC;
        REWRITE_TAC[DIV_DIV] THEN UNDISCH_TAC `Y < 2 EXP 64` THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]];
    ALL_TAC] THEN
  SPEC_TAC(`(X DIV 8) MOD 2 EXP a`,`m:num`) THEN SPEC_TAC(`(Y DIV 8) DIV 2 EXP b`,`d:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 * d < 2 EXP 64 /\ 8 * m + 8 * d < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`m < 2 EXP 58`; `d < 16`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC]);;

let KP_TAIL_LANE = prove
 (`(!x y:int64. val x MOD 8 = 0 /\ val y MOD 8 = 0
      ==> val(word_add (word_and (word 2305843009213693944) x)
                (word_ushr (word_sub y (word_and (word 2305843009213693944) y)) 58)) =
          8 * ((val x DIV 8) MOD 2 EXP 58 + (val y DIV 8) DIV 2 EXP 58)) /\
   (!x y:int64. val x MOD 8 = 0 /\ val y MOD 8 = 0
      ==> val(word_add (word_and (word 2305843009213693944) x)
                (word_ushr (word_sub y (word_and (word 1152921504606846968) y)) 57)) =
          8 * ((val x DIV 8) MOD 2 EXP 58 + (val y DIV 8) DIV 2 EXP 57)) /\
   (!x y:int64. val x MOD 8 = 0 /\ val y MOD 8 = 0
      ==> val(word_add (word_and (word 1152921504606846968) x)
                (word_ushr (word_sub y (word_and (word 2305843009213693944) y)) 58)) =
          8 * ((val x DIV 8) MOD 2 EXP 57 + (val y DIV 8) DIV 2 EXP 58))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `word_and (x:int64) (word 7) = word 0 /\ word_and (y:int64) (word 7) = word 0`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM KP_MOD8_WORD]; ALL_TAC]) THEN
  ASM_SIMP_TAC[KP_TAIL_BITS] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `2305843009213693951 = 2 EXP (58 + 3) - 1`;
              ARITH_RULE `1152921504606846975 = 2 EXP (57 + 3) - 1`;
              VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[ARITH_RULE `61 = 58 + 3`; ARITH_RULE `60 = 57 + 3`] THEN
  MATCH_MP_TAC KP_TAIL_NUM THEN ASM_REWRITE_TAC[VAL_BOUND_64] THEN ARITH_TAC);;

let KP_DIV8_DIVMOD58 = prove
 (`!x:int64. val x DIV 8 = 288230376151711744 * (val x DIV 8 DIV 288230376151711744) +
                           val x DIV 8 MOD 288230376151711744 /\
             val x DIV 8 DIV 288230376151711744 < 8 /\
             val x DIV 8 MOD 288230376151711744 < 288230376151711744`,
  GEN_TAC THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN
  SPEC_TAC(`val(x:int64)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n DIV 8 < 2 EXP 61` MP_TAC THENL
   [UNDISCH_TAC `n < 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n DIV 8`,`l:num`) THEN ARITH_TAC);;
let KP_DIV8_DIVMOD57 = prove
 (`!x:int64. val x DIV 8 = 144115188075855872 * (val x DIV 8 DIV 144115188075855872) +
                           val x DIV 8 MOD 144115188075855872 /\
             val x DIV 8 DIV 144115188075855872 < 16 /\
             val x DIV 8 MOD 144115188075855872 < 144115188075855872`,
  GEN_TAC THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN
  SPEC_TAC(`val(x:int64)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n DIV 8 < 2 EXP 61` MP_TAC THENL
   [UNDISCH_TAC `n < 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n DIV 8`,`l:num`) THEN ARITH_TAC);;

let KP_GEN_DIVMOD8_TAC =
  let n58 = `288230376151711744` and n57 = `144115188075855872` in
  let dv c = mk_binop `DIV` (mk_comb(`val:int64->num`,c)) `8` in
  fun ls ->
    let pairs = List.mapi (fun i cb -> (i,cb)) ls in
    MAP_EVERY (fun (i,(c,b)) ->
       MP_TAC(SPEC c (if b then KP_DIV8_DIVMOD57 else KP_DIV8_DIVMOD58))) pairs THEN
    MAP_EVERY (fun (i,(c,b)) -> let n = if b then n57 else n58 in
       SPEC_TAC(mk_binop `DIV` (dv c) n, mk_var("q"^string_of_int i,`:num`)) THEN
       SPEC_TAC(mk_binop `MOD` (dv c) n, mk_var("m"^string_of_int i,`:num`))) pairs THEN
    MAP_EVERY (fun (i,(c,b)) -> SPEC_TAC(dv c, mk_var("v"^string_of_int i,`:num`))) pairs THEN
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC));;

let KP_TAIL_LEMMA = prove
 (`!L0 L1 L2 L3 L4 L5 L6 L7 L8 J:int64.
     val L0 MOD 8 = 0 /\ val L1 MOD 8 = 0 /\ val L2 MOD 8 = 0 /\
     val L3 MOD 8 = 0 /\ val L4 MOD 8 = 0 /\ val L5 MOD 8 = 0 /\
     val L6 MOD 8 = 0 /\ val L7 MOD 8 = 0 /\ val L8 MOD 8 = 0
     ==> p521_hyb_carried
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) L0)
              (word_ushr (word_sub L7 (word_and (word 1152921504606846968) L7)) 57);
            word_add (word_and (word 2305843009213693944) L1)
              (word_ushr (word_sub L8 (word_and (word 2305843009213693944) L8)) 58);
            word_add (word_and (word 2305843009213693944) L2)
              (word_ushr (word_sub L0 (word_and (word 2305843009213693944) L0)) 58);
            word_add (word_and (word 2305843009213693944) L3)
              (word_ushr (word_sub L1 (word_and (word 2305843009213693944) L1)) 58);
            word_add (word_and (word 2305843009213693944) L4)
              (word_ushr (word_sub L2 (word_and (word 2305843009213693944) L2)) 58);
            word_add (word_and (word 2305843009213693944) L5)
              (word_ushr (word_sub L3 (word_and (word 2305843009213693944) L3)) 58);
            word_add (word_and (word 2305843009213693944) L6)
              (word_ushr (word_sub L4 (word_and (word 2305843009213693944) L4)) 58);
            word_add (word_and (word 1152921504606846968) L7)
              (word_ushr (word_sub L5 (word_and (word 2305843009213693944) L5)) 58);
            word_add (word_and (word 2305843009213693944) L8)
              (word_ushr (word_sub L6 (word_and (word 2305843009213693944) L6)) 58);
            J]) /\
         &(p521_hyb_val
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) L0)
              (word_ushr (word_sub L7 (word_and (word 1152921504606846968) L7)) 57);
            word_add (word_and (word 2305843009213693944) L1)
              (word_ushr (word_sub L8 (word_and (word 2305843009213693944) L8)) 58);
            word_add (word_and (word 2305843009213693944) L2)
              (word_ushr (word_sub L0 (word_and (word 2305843009213693944) L0)) 58);
            word_add (word_and (word 2305843009213693944) L3)
              (word_ushr (word_sub L1 (word_and (word 2305843009213693944) L1)) 58);
            word_add (word_and (word 2305843009213693944) L4)
              (word_ushr (word_sub L2 (word_and (word 2305843009213693944) L2)) 58);
            word_add (word_and (word 2305843009213693944) L5)
              (word_ushr (word_sub L3 (word_and (word 2305843009213693944) L3)) 58);
            word_add (word_and (word 2305843009213693944) L6)
              (word_ushr (word_sub L4 (word_and (word 2305843009213693944) L4)) 58);
            word_add (word_and (word 1152921504606846968) L7)
              (word_ushr (word_sub L5 (word_and (word 2305843009213693944) L5)) 58);
            word_add (word_and (word 2305843009213693944) L8)
              (word_ushr (word_sub L6 (word_and (word 2305843009213693944) L6)) 58);
            J])):int =
         (&(val L0 DIV 8) + &2 pow 58 * &(val L2 DIV 8) +
          &2 pow 116 * &(val L4 DIV 8) + &2 pow 174 * &(val L6 DIV 8) +
          &2 pow 232 * &(val L8 DIV 8) + &2 pow 290 * &(val L1 DIV 8) +
          &2 pow 348 * &(val L3 DIV 8) + &2 pow 406 * &(val L5 DIV 8) +
          &2 pow 464 * &(val L7 DIV 8)) -
         &p_521 * &(val L7 DIV 8 DIV 2 EXP 57)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[KP_CARRIED_EXPAND; KP_VAL_EXPAND] THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  ASM_SIMP_TAC[KP_TAIL_LANE] THEN SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  KP_GEN_DIVMOD8_TAC (map (fun i -> (mk_var("L"^string_of_int i,`:int64`), i = 7)) (0--8)) THEN
  CONJ_TAC THENL [REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p_521; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let KP_CONG_SUB_MUL = INTEGER_RULE
  `!x y p q:int. x = y ==> (x - p * q == y) (mod p)`;;

let KP_CARRIED_WEAK = prove
 (`!m. p521_hyb_carried m
       ==> bigdigit m 0 MOD 8 = 0 /\ bigdigit m 0 DIV 8 < 576460752303423488 /\
           bigdigit m 1 MOD 8 = 0 /\ bigdigit m 1 DIV 8 < 576460752303423488 /\
           bigdigit m 2 MOD 8 = 0 /\ bigdigit m 2 DIV 8 < 576460752303423488 /\
           bigdigit m 3 MOD 8 = 0 /\ bigdigit m 3 DIV 8 < 576460752303423488 /\
           bigdigit m 4 MOD 8 = 0 /\ bigdigit m 4 DIV 8 < 576460752303423488 /\
           bigdigit m 5 MOD 8 = 0 /\ bigdigit m 5 DIV 8 < 576460752303423488 /\
           bigdigit m 6 MOD 8 = 0 /\ bigdigit m 6 DIV 8 < 576460752303423488 /\
           bigdigit m 7 MOD 8 = 0 /\ bigdigit m 7 DIV 8 < 576460752303423488 /\
           bigdigit m 8 MOD 8 = 0 /\ bigdigit m 8 DIV 8 < 576460752303423488`,
  GEN_TAC THEN REWRITE_TAC[KP_CARRIED_EXPAND] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC);;

let KP_MOD8_ADD = prove
 (`(!n m. n MOD 8 = 0 /\ m MOD 8 = 0 ==> (2 * n + m) MOD 8 = 0) /\
   (!n m. n MOD 8 = 0 /\ m MOD 8 = 0 ==> (n + m) MOD 8 = 0)`,
  REWRITE_TAC[GSYM DIVIDES_MOD] THEN SIMP_TAC[DIVIDES_ADD; DIVIDES_LMUL]);;

let KP_TAIL_RR_LANE = prove
 (`!n y:int64.
     n MOD 8 = 0 /\ n DIV 8 < 576460752303423488 /\ val y MOD 8 = 0 /\ val y DIV 8 < 576460752303423488
     ==> val(word_add (word_shl (word n) 1) y) MOD 8 = 0 /\
         val(word_add (word_shl (word n) 1) y) DIV 8 = 2 * n DIV 8 + val y DIV 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `n < 18446744073709551616 /\ 2 * n < 18446744073709551616 /\
                2 * n + val(y:int64) < 18446744073709551616` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`n DIV 8 < 576460752303423488`; `val(y:int64) DIV 8 < 576460752303423488`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT; KP_MOD8_ADD] THEN
    MAP_EVERY UNDISCH_TAC [`n MOD 8 = 0`; `val(y:int64) MOD 8 = 0`] THEN ARITH_TAC]);;

let KP_TAIL_SS_LANE = prove
 (`!n y:int64.
     n MOD 8 = 0 /\ n DIV 8 < 576460752303423488 /\ val y MOD 8 = 0 /\ val y DIV 8 < 576460752303423488
     ==> val(word_add (word n) y) MOD 8 = 0 /\
         val(word_add (word n) y) DIV 8 = n DIV 8 + val y DIV 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `n < 18446744073709551616 /\
                n + val(y:int64) < 18446744073709551616` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`n DIV 8 < 576460752303423488`; `val(y:int64) DIV 8 < 576460752303423488`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT; KP_MOD8_ADD] THEN
    MAP_EVERY UNDISCH_TAC [`n MOD 8 = 0`; `val(y:int64) MOD 8 = 0`] THEN ARITH_TAC]);;

let KP_TAIL_RR = prove
 (`!r g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 J:int64.
     p521_hyb_carried r /\
     p521_hyb_carried (bignum_of_wordlist [g0; g1; g2; g3; g4; g5; g6; g7; g8; g9])
     ==> p521_hyb_carried
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 0)) 1) g0))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 7)) 1) g7) (word_and (word 1152921504606846968) (word_add (word_shl (word (bigdigit r 7)) 1) g7))) 57);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 1)) 1) g1))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 8)) 1) g8) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 8)) 1) g8))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 2)) 1) g2))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 0)) 1) g0) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 0)) 1) g0))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 3)) 1) g3))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 1)) 1) g1) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 1)) 1) g1))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 4)) 1) g4))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 2)) 1) g2) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 2)) 1) g2))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 5)) 1) g5))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 3)) 1) g3) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 3)) 1) g3))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 6)) 1) g6))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 4)) 1) g4) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 4)) 1) g4))) 58);
            word_add (word_and (word 1152921504606846968) (word_add (word_shl (word (bigdigit r 7)) 1) g7))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 5)) 1) g5) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 5)) 1) g5))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 8)) 1) g8))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 6)) 1) g6) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 6)) 1) g6))) 58);
            J]) /\
         (&(p521_hyb_val
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 0)) 1) g0))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 7)) 1) g7) (word_and (word 1152921504606846968) (word_add (word_shl (word (bigdigit r 7)) 1) g7))) 57);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 1)) 1) g1))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 8)) 1) g8) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 8)) 1) g8))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 2)) 1) g2))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 0)) 1) g0) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 0)) 1) g0))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 3)) 1) g3))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 1)) 1) g1) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 1)) 1) g1))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 4)) 1) g4))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 2)) 1) g2) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 2)) 1) g2))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 5)) 1) g5))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 3)) 1) g3) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 3)) 1) g3))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 6)) 1) g6))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 4)) 1) g4) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 4)) 1) g4))) 58);
            word_add (word_and (word 1152921504606846968) (word_add (word_shl (word (bigdigit r 7)) 1) g7))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 5)) 1) g5) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 5)) 1) g5))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 8)) 1) g8))
              (word_ushr (word_sub (word_add (word_shl (word (bigdigit r 6)) 1) g6) (word_and (word 2305843009213693944) (word_add (word_shl (word (bigdigit r 6)) 1) g6))) 58);
            J])):int ==
          &2 * &(p521_hyb_val r) + &(p521_hyb_val (bignum_of_wordlist [g0; g1; g2; g3; g4; g5; g6; g7; g8; g9]))) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (STRIP_ASSUME_TAC o MATCH_MP KP_CARRIED_WEAK)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV EL_CONV) o
    SIMP_RULE[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH]) THEN
  MP_TAC(SPECL [`word_add (word_shl (word (bigdigit r 0)) 1) (g0:int64)`; `word_add (word_shl (word (bigdigit r 1)) 1) (g1:int64)`; `word_add (word_shl (word (bigdigit r 2)) 1) (g2:int64)`; `word_add (word_shl (word (bigdigit r 3)) 1) (g3:int64)`; `word_add (word_shl (word (bigdigit r 4)) 1) (g4:int64)`; `word_add (word_shl (word (bigdigit r 5)) 1) (g5:int64)`; `word_add (word_shl (word (bigdigit r 6)) 1) (g6:int64)`; `word_add (word_shl (word (bigdigit r 7)) 1) (g7:int64)`; `word_add (word_shl (word (bigdigit r 8)) 1) (g8:int64)`; `J:int64`] KP_TAIL_LEMMA) THEN
  ASM_SIMP_TAC[KP_TAIL_RR_LANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
  MATCH_MP_TAC KP_CONG_SUB_MUL THEN
  REWRITE_TAC[KP_VAL_EXPAND] THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  INT_ARITH_TAC);;

let KP_TAIL_SS = prove
 (`!r v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 J:int64.
     p521_hyb_carried r /\
     p521_hyb_carried (bignum_of_wordlist [v0; v1; v2; v3; v4; v5; v6; v7; v8; v9])
     ==> p521_hyb_carried
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 0)) v0))
              (word_ushr (word_sub (word_add (word (bigdigit r 7)) v7) (word_and (word 1152921504606846968) (word_add (word (bigdigit r 7)) v7))) 57);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 1)) v1))
              (word_ushr (word_sub (word_add (word (bigdigit r 8)) v8) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 8)) v8))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 2)) v2))
              (word_ushr (word_sub (word_add (word (bigdigit r 0)) v0) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 0)) v0))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 3)) v3))
              (word_ushr (word_sub (word_add (word (bigdigit r 1)) v1) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 1)) v1))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 4)) v4))
              (word_ushr (word_sub (word_add (word (bigdigit r 2)) v2) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 2)) v2))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 5)) v5))
              (word_ushr (word_sub (word_add (word (bigdigit r 3)) v3) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 3)) v3))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 6)) v6))
              (word_ushr (word_sub (word_add (word (bigdigit r 4)) v4) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 4)) v4))) 58);
            word_add (word_and (word 1152921504606846968) (word_add (word (bigdigit r 7)) v7))
              (word_ushr (word_sub (word_add (word (bigdigit r 5)) v5) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 5)) v5))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 8)) v8))
              (word_ushr (word_sub (word_add (word (bigdigit r 6)) v6) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 6)) v6))) 58);
            J]) /\
         (&(p521_hyb_val
          (bignum_of_wordlist
           [word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 0)) v0))
              (word_ushr (word_sub (word_add (word (bigdigit r 7)) v7) (word_and (word 1152921504606846968) (word_add (word (bigdigit r 7)) v7))) 57);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 1)) v1))
              (word_ushr (word_sub (word_add (word (bigdigit r 8)) v8) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 8)) v8))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 2)) v2))
              (word_ushr (word_sub (word_add (word (bigdigit r 0)) v0) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 0)) v0))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 3)) v3))
              (word_ushr (word_sub (word_add (word (bigdigit r 1)) v1) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 1)) v1))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 4)) v4))
              (word_ushr (word_sub (word_add (word (bigdigit r 2)) v2) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 2)) v2))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 5)) v5))
              (word_ushr (word_sub (word_add (word (bigdigit r 3)) v3) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 3)) v3))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 6)) v6))
              (word_ushr (word_sub (word_add (word (bigdigit r 4)) v4) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 4)) v4))) 58);
            word_add (word_and (word 1152921504606846968) (word_add (word (bigdigit r 7)) v7))
              (word_ushr (word_sub (word_add (word (bigdigit r 5)) v5) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 5)) v5))) 58);
            word_add (word_and (word 2305843009213693944) (word_add (word (bigdigit r 8)) v8))
              (word_ushr (word_sub (word_add (word (bigdigit r 6)) v6) (word_and (word 2305843009213693944) (word_add (word (bigdigit r 6)) v6))) 58);
            J])):int ==
          &(p521_hyb_val r) + &(p521_hyb_val (bignum_of_wordlist [v0; v1; v2; v3; v4; v5; v6; v7; v8; v9]))) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (STRIP_ASSUME_TAC o MATCH_MP KP_CARRIED_WEAK)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV EL_CONV) o
    SIMP_RULE[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH]) THEN
  MP_TAC(SPECL [`word_add (word (bigdigit r 0)) (v0:int64)`; `word_add (word (bigdigit r 1)) (v1:int64)`; `word_add (word (bigdigit r 2)) (v2:int64)`; `word_add (word (bigdigit r 3)) (v3:int64)`; `word_add (word (bigdigit r 4)) (v4:int64)`; `word_add (word (bigdigit r 5)) (v5:int64)`; `word_add (word (bigdigit r 6)) (v6:int64)`; `word_add (word (bigdigit r 7)) (v7:int64)`; `word_add (word (bigdigit r 8)) (v8:int64)`; `J:int64`] KP_TAIL_LEMMA) THEN
  ASM_SIMP_TAC[KP_TAIL_SS_LANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
  MATCH_MP_TAC KP_CONG_SUB_MUL THEN
  REWRITE_TAC[KP_VAL_EXPAND] THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The six public statements of the kp leaves.                               *)
(* ------------------------------------------------------------------------- *)

let KP_RR_SUBR_GOAL = `!pa pb pz rn ro a b c d e0 e1 e2 e3 e4 pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read X0 s = pa /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read ZF s = F /\
            read (memory :> bytes(pa,80)) s = a /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            p521_hyb_carried c /\ p521_hyb_carried d /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room a b /\
            ?r. read (memory :> bytes(pz,80)) s = r /\
                p521_hyb_carried r /\
                (&(p521_hyb_val r) ==
                 &(p521_hyb_val c) * &(p521_hyb_val d) +
                 p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521))
       (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_RR_TAIL_SUBR_GOAL = `!pa pb pz pg rn ro a b c d g e0 e1 e2 e3 e4 pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,160) /\
     nonoverlapping (pz,160) (rn,720) /\
     nonoverlapping (pg,80) (rn,720) /\
     nonoverlapping (pg,80) (pz,80)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read X0 s = pa /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read X27 s = pg /\ read ZF s = T /\
            read (memory :> bytes(pa,80)) s = a /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            read (memory :> bytes(pg,80)) s = g /\
            p521_hyb_carried c /\ p521_hyb_carried d /\ p521_hyb_carried g /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room a b /\
            ?r t. read (memory :> bytes(pz,80)) s = r /\
                  p521_hyb_carried r /\
                  (&(p521_hyb_val r) ==
                   &(p521_hyb_val c) * &(p521_hyb_val d) +
                   p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521) /\
                  read (memory :> bytes(word_add pz (word 80),80)) s = t /\
                  p521_hyb_carried t /\
                  (&(p521_hyb_val t):int ==
                   &2 * &(p521_hyb_val r) + &(p521_hyb_val g)) (mod &p_521))
       (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,160)] ,,
        MAYCHANGE [events])`;;

let KP_RR_JUNK_SUBR_GOAL = `!pa pb pz rn ro a b pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read X0 s = pa /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read ZF s = F /\
            read (memory :> bytes(pa,80)) s = a /\
            read (memory :> bytes(pb,80)) s = b /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room a b)
       (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_SS_SUBR_GOAL = `!pb pz rn ro b c d e0 e1 e2 e3 e4 pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read ZF s = F /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            p521_hyb_carried c /\ p521_hyb_carried d /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room b b /\
            ?r. read (memory :> bytes(pz,80)) s = r /\
                p521_hyb_carried r /\
                (&(p521_hyb_val r) ==
                 &(p521_hyb_val c) * &(p521_hyb_val d) +
                 p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521))
       (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_SS_TAIL_SUBR_GOAL = `!pb pz pt rn ro b c d v e0 e1 e2 e3 e4 stackpointer pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pt,80) /\
     nonoverlapping (pz,80) (rn,720) /\
     nonoverlapping (pt,80) (rn,720) /\
     nonoverlapping (pt,80) (pz,80) /\
     nonoverlapping (word_add stackpointer (word 2384),80) (rn,720) /\
     nonoverlapping (word_add stackpointer (word 2384),80) (pz,80)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read SP s = stackpointer /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read X27 s = pt /\ read ZF s = T /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            read (memory :> bytes(word_add stackpointer (word 2384),80)) s = v /\
            p521_hyb_carried c /\ p521_hyb_carried d /\ p521_hyb_carried v /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room b b /\
            ?r t. read (memory :> bytes(pz,80)) s = r /\
                  p521_hyb_carried r /\
                  (&(p521_hyb_val r) ==
                   &(p521_hyb_val c) * &(p521_hyb_val d) +
                   p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521) /\
                  read (memory :> bytes(pt,80)) s = t /\
                  p521_hyb_carried t /\
                  (&(p521_hyb_val t):int ==
                   &(p521_hyb_val r) + &(p521_hyb_val v)) (mod &p_521))
       (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80);
                   memory :> bytes(pt,80)] ,,
        MAYCHANGE [events])`;;

let KP_SS_JUNK_SUBR_GOAL = `!pb pz rn ro b pc returnaddress.
     (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
            read PC s = word pc /\ read X30 s = returnaddress /\
            read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read ZF s = F /\
            read (memory :> bytes(pb,80)) s = b /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = returnaddress /\
            read X2 s = word_add ro (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room b b)
       (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                   X15; X16; X17] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

(* ========================================================================= *)
(* The kp leaf theorems: exact main bodies, existential main bodies, and the *)
(* six public wrappers (statements above).                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Exact main bodies (up to the b.ne): any old room q, any Q0-Q4; the new   *)
(* room is p521_kp_room a b and the output is p521_kp_out q e0 e1 e2 e3 e4. *)
(* ------------------------------------------------------------------------- *)

let KP_RR_EXACT_GOAL = `!pa pb pz rn ro a b q e0 e1 e2 e3 e4 pc.
     word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
     nonoverlapping (rn,720) (ro,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
            read PC s = word pc /\
            read X0 s = pa /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read (memory :> bytes(pa,80)) s = a /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = q /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = word(pc + 0x59c) /\
            read X2 s = word_add rn (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room a b /\
            read (memory :> bytes(pz,80)) s = p521_kp_out q e0 e1 e2 e3 e4 /\
            read Q5 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 1):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 0):int64) /\
            read Q6 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 3):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 2):int64) /\
            read Q7 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 5):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 4):int64) /\
            read Q8 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 7):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 6):int64) /\
            read Q9 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 9):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 8):int64))
       (MAYCHANGE [PC; X0; X1; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                   X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_RR_EXACT = prove
 (KP_RR_EXACT_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ENSURES_INIT_TAC "s0" THEN
  KP_TO_8N_TAC THEN
  BIGNUM_LDIGITIZE_TAC "a_" `read (memory :> bytes(pa,8 * 10)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "b_" `read (memory :> bytes(pb,8 * 10)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "r_" `read (memory :> bytes(ro,8 * 90)) s0` THEN
  MEMORY_128_FROM_64_TAC "ro" 0 45 THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  KP_DISCARD_MEM_TAC `ro:int64` THEN
  ARM_STEPS_TAC KP_RR_EXEC (1--1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `word_xor (word_add (rn:int64) (word 368)) (word 1024) = word_add ro (word 368)`]) THEN
  MAP_EVERY (KP_STEP_TAC KP_RR_EXEC) (2--16) THEN
  KP_DISCARD_MEM_TAC `pa:int64` THEN KP_DISCARD_MEM_TAC `pb:int64` THEN
  MAP_EVERY (KP_STEP_TAC KP_RR_EXEC) (17--359) THEN
  KP_EXACT_FINAL_TAC [`a:num`; `b:num`; `q:num`]);;

let KP_SS_EXACT_GOAL = `!pb pz rn ro b q e0 e1 e2 e3 e4 pc.
     word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
     nonoverlapping (rn,720) (ro,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
            read PC s = word pc /\
            read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = q /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = word(pc + 0x4f8) /\
            read X2 s = word_add rn (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room b b /\
            read (memory :> bytes(pz,80)) s = p521_kp_out q e0 e1 e2 e3 e4 /\
            read Q5 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 1):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 0):int64) /\
            read Q6 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 3):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 2):int64) /\
            read Q7 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 5):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 4):int64) /\
            read Q8 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 7):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 6):int64) /\
            read Q9 s = word_join (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 9):int64)
                                  (word(bigdigit (p521_kp_out q e0 e1 e2 e3 e4) 8):int64))
       (MAYCHANGE [PC; X1; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                   X14; X15; X16; X17] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_SS_EXACT = prove
 (KP_SS_EXACT_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ENSURES_INIT_TAC "s0" THEN
  KP_TO_8N_TAC THEN
  BIGNUM_LDIGITIZE_TAC "b_" `read (memory :> bytes(pb,8 * 10)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "r_" `read (memory :> bytes(ro,8 * 90)) s0` THEN
  MEMORY_128_FROM_64_TAC "ro" 0 45 THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  KP_DISCARD_MEM_TAC `ro:int64` THEN
  ARM_STEPS_TAC KP_SS_EXEC (1--1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `word_xor (word_add (rn:int64) (word 368)) (word 1024) = word_add ro (word 368)`]) THEN
  MAP_EVERY (KP_STEP_TAC KP_SS_EXEC) (2--21) THEN
  KP_DISCARD_MEM_TAC `pb:int64` THEN
  MAP_EVERY (KP_STEP_TAC KP_SS_EXEC) (22--318) THEN
  KP_EXACT_FINAL_TAC [`b:num`; `q:num`]);;

(* ------------------------------------------------------------------------- *)
(* Existential main bodies: a pending product (c, d) with extra term e.     *)
(* ------------------------------------------------------------------------- *)

let KP_RR_MAIN_GOAL = `!pa pb pz rn ro a b c d e0 e1 e2 e3 e4 pc.
     word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
     nonoverlapping (rn,720) (ro,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
            read PC s = word pc /\
            read X0 s = pa /\ read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read (memory :> bytes(pa,80)) s = a /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            p521_hyb_carried c /\ p521_hyb_carried d /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = word(pc + 0x59c) /\
            read X2 s = word_add rn (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room a b /\
            ?r. read (memory :> bytes(pz,80)) s = r /\
                read Q5 s = word_join (word(bigdigit r 1):int64) (word(bigdigit r 0):int64) /\
                read Q6 s = word_join (word(bigdigit r 3):int64) (word(bigdigit r 2):int64) /\
                read Q7 s = word_join (word(bigdigit r 5):int64) (word(bigdigit r 4):int64) /\
                read Q8 s = word_join (word(bigdigit r 7):int64) (word(bigdigit r 6):int64) /\
                read Q9 s = word_join (word(bigdigit r 9):int64) (word(bigdigit r 8):int64) /\
                p521_hyb_carried r /\
                (&(p521_hyb_val r) ==
                 &(p521_hyb_val c) * &(p521_hyb_val d) +
                 p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521))
       (MAYCHANGE [PC; X0; X1; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                   X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_RR_MAIN = prove
 (KP_RR_MAIN_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `a:num`; `b:num`; `p521_kp_room c d`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_RR_EXACT) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  ARM_BIGSTEP_TAC KP_RR_EXEC "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `p521_kp_out (p521_kp_room c d) e0 e1 e2 e3 e4` THEN
  ASM_SIMP_TAC[KP_FINISH]);;

let KP_SS_MAIN_GOAL = `!pb pz rn ro b c d e0 e1 e2 e3 e4 pc.
     word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
     nonoverlapping (rn,720) (ro,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
     nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
     nonoverlapping (pz,80) (rn,720)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
            read PC s = word pc /\
            read X1 s = pb /\
            read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
            read (memory :> bytes(pb,80)) s = b /\
            read (memory :> bytes(ro,720)) s = p521_kp_room c d /\
            p521_hyb_carried c /\ p521_hyb_carried d /\
            read Q0 s = e0 /\ read Q1 s = e1 /\ read Q2 s = e2 /\
            read Q3 s = e3 /\ read Q4 s = e4 /\
            p521_kp_extra_ok e0 e1 e2 e3 e4 /\
            read Q23 s = word 18446744073709551610 /\
            read Q24 s = word 1 /\
            read Q25 s = word 0 /\
            read Q26 s = word 287113247089541828547222325020554428416 /\
            read Q27 s = word 106338239662793269469134290871270768620 /\
            read Q28 s = word 340282366920938462430356939304033320902 /\
            read Q29 s = word 288230376151711743 /\
            read Q30 s = word 2658455991569831727649100423002849279 /\
            read Q31 s = word 5316911983139663473456714543563538431)
       (\s. read PC s = word(pc + 0x4f8) /\
            read X2 s = word_add rn (word 368) /\
            read (memory :> bytes(rn,720)) s = p521_kp_room b b /\
            ?r. read (memory :> bytes(pz,80)) s = r /\
                read Q5 s = word_join (word(bigdigit r 1):int64) (word(bigdigit r 0):int64) /\
                read Q6 s = word_join (word(bigdigit r 3):int64) (word(bigdigit r 2):int64) /\
                read Q7 s = word_join (word(bigdigit r 5):int64) (word(bigdigit r 4):int64) /\
                read Q8 s = word_join (word(bigdigit r 7):int64) (word(bigdigit r 6):int64) /\
                read Q9 s = word_join (word(bigdigit r 9):int64) (word(bigdigit r 8):int64) /\
                p521_hyb_carried r /\
                (&(p521_hyb_val r) ==
                 &(p521_hyb_val c) * &(p521_hyb_val d) +
                 p521_kp_extra e0 e1 e2 e3 e4) (mod &p_521))
       (MAYCHANGE [PC; X1; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                   X14; X15; X16; X17] ,,
        MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16; Q17] ,,
        MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
        MAYCHANGE [events])`;;

let KP_SS_MAIN = prove
 (KP_SS_MAIN_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `b:num`; `p521_kp_room c d`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_SS_EXACT) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  ARM_BIGSTEP_TAC KP_SS_EXEC "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `p521_kp_out (p521_kp_room c d) e0 e1 e2 e3 e4` THEN
  ASM_SIMP_TAC[KP_FINISH]);;

(* ------------------------------------------------------------------------- *)
(* The public theorems: normal (Z = 0), junk (Z = 0) and tail (Z = 1).       *)
(* ------------------------------------------------------------------------- *)

let P521_HYB_KP_LEAF_RR_SUBR_CORRECT = prove
 (KP_RR_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `a:num`; `b:num`; `c:num`; `d:num`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_RR_MAIN) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_RR_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_RR_EXEC) (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[]);;

let P521_HYB_KP_LEAF_RR_JUNK_SUBR_CORRECT = prove
 (KP_RR_JUNK_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `a:num`; `b:num`; `read (memory :> bytes(ro,720)) s0`;
                `read Q0 s0`; `read Q1 s0`; `read Q2 s0`; `read Q3 s0`; `read Q4 s0`;
                `pc:num`] KP_RR_EXACT) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_RR_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_RR_EXEC) (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let P521_HYB_KP_LEAF_SS_SUBR_CORRECT = prove
 (KP_SS_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `b:num`; `c:num`; `d:num`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_SS_MAIN) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_SS_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_SS_EXEC) (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[]);;

let P521_HYB_KP_LEAF_SS_JUNK_SUBR_CORRECT = prove
 (KP_SS_JUNK_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `b:num`; `read (memory :> bytes(ro,720)) s0`;
                `read Q0 s0`; `read Q1 s0`; `read Q2 s0`; `read Q3 s0`; `read Q4 s0`;
                `pc:num`] KP_SS_EXACT) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_SS_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_SS_EXEC) (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let P521_HYB_KP_LEAF_RR_TAIL_SUBR_CORRECT = prove
 (KP_RR_TAIL_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  KP_TO_8N_BASE_TAC `pg:int64` THEN BIGNUM_LDIGITIZE_TAC "g_" `read (memory :> bytes(pg,8 * 10)) s0` THEN
  MEMORY_128_FROM_64_TAC "pg" 0 5 THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN KP_DISCARD_MEM_TAC `pg:int64` THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `a:num`; `b:num`; `c:num`; `d:num`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_RR_MAIN) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_RR_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_RR_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_RR_EXEC) (2--40) THEN
  KP_SPLIT128_TAC `pz:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(KP_BYTES_EXPAND_CONV `word_add pz (word 80):int64`)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNWIND_THM1] THEN
  KP_UNDIGITIZE_ALL_TAC `g:num` THEN MATCH_MP_TAC KP_TAIL_RR THEN ASM_REWRITE_TAC[]);;

let P521_HYB_KP_LEAF_SS_TAIL_SUBR_CORRECT = prove
 (KP_SS_TAIL_SUBR_GOAL,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KP_ROOMS) STRIP_ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  KP_TO_8N_BASE_TAC `word_add (stackpointer:int64) (word 2384)` THEN
  BIGNUM_LDIGITIZE_TAC "v_" `read (memory :> bytes(word_add stackpointer (word 2384),8 * 10)) s0` THEN
  MEMORY_128_FROM_64_TAC "stackpointer" 2384 5 THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN KP_DISCARD_MEM_TAC `stackpointer:int64` THEN
  MP_TAC(SPECL [`pb:int64`; `pz:int64`; `rn:int64`; `ro:int64`;
                `b:num`; `c:num`; `d:num`;
                `e0:int128`; `e1:int128`; `e2:int128`; `e3:int128`; `e4:int128`;
                `pc:num`] KP_SS_MAIN) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; fst KP_SS_EXEC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC KP_SS_EXEC "s1" THEN
  MAP_EVERY (KP_STEP_TAC KP_SS_EXEC) (2--36) THEN
  KP_SPLIT128_TAC `pt:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(KP_BYTES_EXPAND_CONV `pt:int64`)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNWIND_THM1] THEN
  KP_UNDIGITIZE_ALL_TAC `v:num` THEN MATCH_MP_TAC KP_TAIL_SS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper for callers: the zero extra term (Q0-Q4 = word 0).                 *)
(* ------------------------------------------------------------------------- *)

let P521_KP_EXTRA_ZERO = prove
 (`p521_kp_extra_ok (word 0) (word 0) (word 0) (word 0) (word 0) /\
   p521_kp_extra (word 0) (word 0) (word 0) (word 0) (word 0) = &0`,
  REWRITE_TAC[p521_kp_extra_ok; p521_kp_extra; p521_kp_xl] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[IVAL_WORD_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Safety of the kp leaves.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ======================================================================= *)
(* kp leaves (ZF = F: normal and junk calls; ZF = T: the tails)            *)
(* ======================================================================= *)

(* For each leaf: the safety of the code under the room fact, then the     *)
(* public statement with the room disjunction.                             *)

let P521_HYB_KP_LEAF_RR_SAFE_CORE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read ZF s = F /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,80; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12;
                        X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                        X25; X26] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC KP_RR_EXEC);;

let P521_HYB_KP_LEAF_RR_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read ZF s = F /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,80; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12;
                        X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                        X25; X26] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_KP_LEAF_RR_SAFE_CORE);;

let P521_HYB_KP_LEAF_RR_TAIL_SAFE_CORE = time prove
 (`exists f_events.
     forall e pa pb pz pg rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,160)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read X27 s = pg /\ read ZF s = T /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz pg rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,80; pb,80; ro,720; pg,80; rn,720; pz,160]
                     [rn,720; pz,160]))
            (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12;
                        X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                        X25; X26] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,160)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC KP_RR_EXEC);;

let P521_HYB_KP_LEAF_RR_TAIL_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz pg rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_rr_mc) (pz,160)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_rr_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read X27 s = pg /\ read ZF s = T /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz pg rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,80; pb,80; ro,720; pg,80; rn,720; pz,160]
                     [rn,720; pz,160]))
            (MAYCHANGE [PC; X0; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12;
                        X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                        X25; X26] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,160)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_KP_LEAF_RR_TAIL_SAFE_CORE);;

let P521_HYB_KP_LEAF_SS_SAFE_CORE = time prove
 (`exists f_events.
     forall e pb pz rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read ZF s = F /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                        X14; X15; X16; X17] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC KP_SS_EXEC);;

let P521_HYB_KP_LEAF_SS_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pb pz rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read ZF s = F /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                        X14; X15; X16; X17] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_KP_LEAF_SS_SAFE_CORE);;

let P521_HYB_KP_LEAF_SS_TAIL_SAFE_CORE = time prove
 (`exists f_events.
     forall e pb pz pt rn ro stackpointer pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pt,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read SP s = stackpointer /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read X27 s = pt /\ read ZF s = T /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pb pz pt rn ro stackpointer pc returnaddress /\
                    memaccess_inbounds e2
                     [pb,80; ro,720; word_add stackpointer (word 2384),80;
                      rn,720; pz,80; pt,80]
                     [rn,720; pz,80; pt,80]))
            (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                        X14; X15; X16; X17] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80);
                        memory :> bytes(pt,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC KP_SS_EXEC);;

let P521_HYB_KP_LEAF_SS_TAIL_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pb pz pt rn ro stackpointer pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pz,80) /\
       nonoverlapping (word pc,LENGTH p521_hyb_kp_leaf_ss_mc) (pt,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_leaf_ss_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read SP s = stackpointer /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read X27 s = pt /\ read ZF s = T /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pb pz pt rn ro stackpointer pc returnaddress /\
                    memaccess_inbounds e2
                     [pb,80; ro,720; word_add stackpointer (word 2384),80;
                      rn,720; pz,80; pt,80]
                     [rn,720; pz,80; pt,80]))
            (MAYCHANGE [PC; X1; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                        X14; X15; X16; X17] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80);
                        memory :> bytes(pt,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_KP_LEAF_SS_TAIL_SAFE_CORE);;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the kP.                                                *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* The table init (Xi,Yi,Zi) -> ((Z2,E4,Y2y),(x0,lam1),(Q,m,n,A,Bb,l,x,lam)): the
   co-Z doubling of the input and the first co-Z addition. The first part is
   used after the table, x0 is the x of entry 0, lam1 the first difference and
   the last part the forward state after step 0. *)

let p521_kp_tinit = new_definition
 `p521_kp_tinit (Xi:int,Yi:int,Zi:int) =
    let Z2 = (Zi * Zi) rem &p_521 in
    let U0 = (&3 * Xi + &3 * Z2) rem &p_521 in
    let V0 = (Xi - Z2) rem &p_521 in
    let Eb = (Yi * Yi) rem &p_521 in
    let E2 = (&2 * Eb) rem &p_521 in
    let E4 = (&4 * Eb) rem &p_521 in
    let Y2y = (&2 * Yi) rem &p_521 in
    let Mm = (U0 * V0) rem &p_521 in
    let x0 = (Xi * E4) rem &p_521 in
    let Bb0 = (Mm * Mm - &2 * x0) rem &p_521 in
    let lam1 = (x0 - Bb0) rem &p_521 in
    let n0 = (E2 * E4) rem &p_521 in
    let m0 = (lam1 * lam1) rem &p_521 in
    let Qe = (Mm * lam1 - n0) rem &p_521 in
    let A1 = (n0 - Qe) rem &p_521 in
    let Bb1 = (Bb0 * m0) rem &p_521 in
    let Cc1 = (x0 * m0) rem &p_521 in
    let l0 = (Cc1 - Bb1) rem &p_521 in
    let x1 = (A1 * A1 - Bb1 - Cc1) rem &p_521 in
    let lam2 = (x1 - Bb1) rem &p_521 in
    ((Z2,E4,Y2y),(x0,lam1),(Qe,m0,n0,A1,Bb1,l0,x1,lam2))`;;

(* A forward step of the table (alpha = +1): the forward state (Q,m,n,A,Bb,l,x,lam)
   after step i -> after step i + 1, for i even. *)

let p521_kp_tstep_p = new_definition
 `p521_kp_tstep_p (Qp:int,mp:int,np:int,A:int,Bb:int,lp:int,x:int,lam:int) =
    let Q = (Qp * lp) rem &p_521 in
    let m = (lam * lam) rem &p_521 in
    let n = (A * lam + Q) rem &p_521 in
    let A1 = (n + Q) rem &p_521 in
    let Bb1 = (Bb * m) rem &p_521 in
    let Cc = (x * m) rem &p_521 in
    let l = (Cc - Bb1) rem &p_521 in
    let x1 = (A1 * A1 - Bb1 - Cc) rem &p_521 in
    let lam1 = (x1 - Bb1) rem &p_521 in
    (Q,m,n,A1,Bb1,l,x1,lam1)`;;

(* A forward step of the table (alpha = -1): the forward state (Q,m,n,A,Bb,l,x,lam)
   after step i -> after step i + 1, for i odd. *)

let p521_kp_tstep_m = new_definition
 `p521_kp_tstep_m (Qp:int,mp:int,np:int,A:int,Bb:int,lp:int,x:int,lam:int) =
    let Q = (Qp * lp) rem &p_521 in
    let m = (lam * lam) rem &p_521 in
    let n = (A * lam - Q) rem &p_521 in
    let A1 = (n - Q) rem &p_521 in
    let Bb1 = (Bb * m) rem &p_521 in
    let Cc = (x * m) rem &p_521 in
    let l = (Cc - Bb1) rem &p_521 in
    let x1 = (A1 * A1 - Bb1 - Cc) rem &p_521 in
    let lam1 = (x1 - Bb1) rem &p_521 in
    (Q,m,n,A1,Bb1,l,x1,lam1)`;;

(* The n of the last entry (alpha = +1), from the last forward state. *)

let p521_kp_tmid = new_definition
 `p521_kp_tmid (Qp:int,mp:int,np:int,A:int,Bb:int,lp:int,x:int,lam:int) =
    let Q = (Qp * lp) rem &p_521 in
    let n = (A * lam + Q) rem &p_521 in
    n`;;

(* A backward step of the table: (M2,M3) of the entries above i and the entry i
   before the rescaling (x,n,m,l) -> (M2,M3) of the entries from i and the
   final entry i (x,n). *)

let p521_kp_tback = new_definition
 `p521_kp_tback (M2p:int,M3p:int) (xi:int,ni:int,mi:int,li:int) =
    let M2 = (M2p * mi) rem &p_521 in
    let M3 = (M3p * li) rem &p_521 in
    let M3x2 = (&2 * M3) rem &p_521 in
    let x1 = (xi * M2) rem &p_521 in
    let n1 = (ni * M3x2) rem &p_521 in
    ((M2,M3),(x1,n1))`;;

(* After the table: F0^2 and F0^3 from (M2,M3) of entry 0, and the start state
   (tx,tn,1,U,V,f) from the first looked-up entry (tx,tn). Outputs: the start
   state and the scales (2 F0^2, 4 F0^2, 4 F0^3) of the final mapping. *)

let p521_kp_tpost = new_definition
 `p521_kp_tpost (Z2:int,E4:int,Y2y:int) (Zi:int) (M2:int,M3:int) (tx:int,tn:int) =
    let ZE = (Z2 * E4) rem &p_521 in
    let ZY = (Zi * Y2y) rem &p_521 in
    let F0sq = (ZE * M2) rem &p_521 in
    let U = (&3 * tx + &3 * F0sq) rem &p_521 in
    let V = (tx - F0sq) rem &p_521 in
    let F2s = (&2 * F0sq) rem &p_521 in
    let F4s = (&4 * F0sq) rem &p_521 in
    let ZYc = (ZY * ZE) rem &p_521 in
    let f = (tn * tn) rem &p_521 in
    let F0cu = (ZYc * M3) rem &p_521 in
    let F4c = (&4 * F0cu) rem &p_521 in
    ((tx,tn,(&1:int),U,V,f),(F2s,F4s,F4c))`;;

(* A doubling (7 leaf calls, then kp_lin_uv): (X,N,Z,U,V,f) -> the state of -2Q. *)

let p521_kp_dbl = new_definition
 `p521_kp_dbl (X:int,N:int,Z:int,U:int,V:int,f:int) =
    let g = (N * N) rem &p_521 in
    let L = (U * V + g - f) rem &p_521 in
    let v = (X * g) rem &p_521 in
    let D = (L * L - &3 * v) rem &p_521 in
    let Xd = (D + v) rem &p_521 in
    let G = (g * g) rem &p_521 in
    let fd = (L * D) rem &p_521 in
    let Nd = (&2 * fd + G) rem &p_521 in
    let Zd = (N * Z) rem &p_521 in
    let Vd = (D - Nd + L) rem &p_521 in
    let Ud = (D + Nd) rem &p_521 in
    (Xd,Nd,Zd,Ud,Vd,fd)`;;

(* The last doubling of a window and the mixed addition of the looked-up entry
   (x,n) (19 leaf calls, kp_linA, kp_linB): the state of Q -> the state of
   -(-2Q + T). *)

let p521_kp_dbladd = new_definition
 `p521_kp_dbladd (X:int,N:int,Z:int,U:int,V:int,f:int) (x:int,n:int) =
    let g = (N * N) rem &p_521 in
    let L = (U * V + g - f) rem &p_521 in
    let v = (X * g) rem &p_521 in
    let D = (L * L - &3 * v) rem &p_521 in
    let Xd = (D + v) rem &p_521 in
    let G = (g * g) rem &p_521 in
    let Zd = (N * Z) rem &p_521 in
    let fd = (L * D) rem &p_521 in
    let Nd = (&2 * fd + G) rem &p_521 in
    let zz = (Zd * Zd) rem &p_521 in
    let nZ = (n * Zd) rem &p_521 in
    let h = (x * zz - Xd) rem &p_521 in
    let h2 = (&2 * h) rem &p_521 in
    let r = (nZ * zz - Nd) rem &p_521 in
    let II = (h2 * h2) rem &p_521 in
    let rr = (r * r) rem &p_521 in
    let J = (h * II) rem &p_521 in
    let W = (Xd * II) rem &p_521 in
    let E = (rr - J - &3 * W) rem &p_521 in
    let P2 = (J - r) rem &p_521 in
    let Xs = (E + W) rem &p_521 in
    let c = (J * Nd) rem &p_521 in
    let M = (E * r + c) rem &p_521 in
    let Ns = (&2 * M) rem &p_521 in
    let Us = (E - Ns) rem &p_521 in
    let Vs = (E + Ns - r) rem &p_521 in
    let fs = (E * P2) rem &p_521 in
    let Zs = (Zd * h2) rem &p_521 in
    (Xs,Ns,Zs,Us,Vs,fs)`;;

(* The final products, back to the scale of the input: (4 X F0^2, 4 N F0^3, 2 Z F0^2). *)

let p521_kp_final = new_definition
 `p521_kp_final (X:int,N:int,Z:int,U:int,V:int,f:int) (F2s:int,F4s:int,F4c:int) =
    let Xo = (X * F4s) rem &p_521 in
    let Yo = (N * F4c) rem &p_521 in
    let Zo = (Z * F2s) rem &p_521 in
    (Xo,Yo,Zo)`;;

(* A backward step of the table: (M2,M3) of the entries above i and the entry i
   before the rescaling (x,n,m,l) -> (M2,M3) of the entries from i and the
   final entry i (x,n,m = -n). *)

let p521_kpvt_tback = new_definition
 `p521_kpvt_tback (M2p:int,M3p:int) (xi:int,ni:int,mi:int,li:int) =
    let M2 = (M2p * mi) rem &p_521 in
    let M3 = (M3p * li) rem &p_521 in
    let M3x2 = (&2 * M3) rem &p_521 in
    let x1 = (xi * M2) rem &p_521 in
    let n1 = (ni * M3x2) rem &p_521 in
    let m1 = (--n1) rem &p_521 in
    ((M2,M3),(x1,n1,m1))`;;

(* ========================================================================= *)
(* Part 2: projections, the composite state functions, the matching engine. *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Projections of the forward state (Q,m,n,A,Bb,l,x,lam).                    *)
(* ------------------------------------------------------------------------- *)

let p521_kp_fm = new_definition
 `p521_kp_fm (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) = m`;;

let p521_kp_fn = new_definition
 `p521_kp_fn (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) = n`;;

let p521_kp_fl = new_definition
 `p521_kp_fl (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) = l`;;

let p521_kp_fx = new_definition
 `p521_kp_fx (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) = x`;;

let p521_kp_flam = new_definition
 `p521_kp_flam (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) = lam`;;

(* ------------------------------------------------------------------------- *)
(* The table. p521_kp_fwd Xi Yi Zi i: the forward state after step i (the    *)
(* step i + 1 has alpha = +1 iff i is even). The scales: z_0 = Zi * 2 Yi,    *)
(* z_(i+1) = z_i * lam_(i+1), lam_1 from the init, lam_(i+2) the last         *)
(* component of the forward state after step i. Entry i before the          *)
(* rescaling: (x,n,m,l); the table has the entries 0 .. t (t = 31 in the CT, *)
(* 15 in the VT). The backward pass: (M2,M3) after j steps, the steps going *)
(* from entry t down to entry 0; p521_kp_ent: the final entry (x,n).         *)
(* ------------------------------------------------------------------------- *)

let p521_kp_fwd = define
 `p521_kp_fwd Xi Yi Zi 0 = SND(SND(p521_kp_tinit (Xi,Yi,Zi))) /\
  p521_kp_fwd Xi Yi Zi (SUC i) =
    (if EVEN i then p521_kp_tstep_p else p521_kp_tstep_m)
    (p521_kp_fwd Xi Yi Zi i)`;;

let p521_kp_lam = new_definition
 `p521_kp_lam Xi Yi Zi i =
    if i = 0 then &1
    else if i = 1 then SND(FST(SND(p521_kp_tinit (Xi,Yi,Zi))))
    else p521_kp_flam (p521_kp_fwd Xi Yi Zi (i - 2))`;;

let p521_kp_z = define
 `p521_kp_z Xi Yi Zi 0 = Zi * (&2 * Yi) /\
  p521_kp_z Xi Yi Zi (SUC i) = p521_kp_z Xi Yi Zi i * p521_kp_lam Xi Yi Zi (SUC i)`;;

let p521_kp_pre = new_definition
 `p521_kp_pre t Xi Yi Zi i =
    if i = 0 then (FST(FST(SND(p521_kp_tinit (Xi,Yi,Zi)))),
                   p521_kp_fn (p521_kp_fwd Xi Yi Zi 0),
                   p521_kp_fm (p521_kp_fwd Xi Yi Zi 0),
                   p521_kp_fl (p521_kp_fwd Xi Yi Zi 0))
    else if i < t then (p521_kp_fx (p521_kp_fwd Xi Yi Zi (i - 1)),
                        p521_kp_fn (p521_kp_fwd Xi Yi Zi i),
                        p521_kp_fm (p521_kp_fwd Xi Yi Zi i),
                        p521_kp_fl (p521_kp_fwd Xi Yi Zi i))
    else (p521_kp_fx (p521_kp_fwd Xi Yi Zi (t - 1)),
          p521_kp_tmid (p521_kp_fwd Xi Yi Zi (t - 1)),&1,&1)`;;

let p521_kp_bwd = define
 `p521_kp_bwd t Xi Yi Zi 0 = (&1,&1) /\
  p521_kp_bwd t Xi Yi Zi (SUC j) =
    FST(p521_kp_tback (p521_kp_bwd t Xi Yi Zi j) (p521_kp_pre t Xi Yi Zi (t - j)))`;;

let p521_kp_ent = new_definition
 `p521_kp_ent t Xi Yi Zi i =
    SND(p521_kp_tback (p521_kp_bwd t Xi Yi Zi (t - i)) (p521_kp_pre t Xi Yi Zi i))`;;

(* The looked-up entry (x, +-n): the lookup copies x and copies n or writes  *)
(* 2p - n (== -n), so its value mod p is that of (x, if b then -n else n).   *)

let p521_kp_look = new_definition
 `p521_kp_look t Xi Yi Zi i b =
    (FST(p521_kp_ent t Xi Yi Zi i),
     if b then (--(SND(p521_kp_ent t Xi Yi Zi i))) rem &p_521
     else SND(p521_kp_ent t Xi Yi Zi i))`;;

(* After the table: the start state for the first looked-up entry e and the *)
(* scales of the final mapping.                                              *)

let p521_kp_start = new_definition
 `p521_kp_start t Xi Yi Zi e =
    p521_kp_tpost (FST(p521_kp_tinit (Xi,Yi,Zi))) Zi
                  (p521_kp_bwd t Xi Yi Zi (SUC t)) e`;;

(* ------------------------------------------------------------------------- *)
(* The CT recoding (the code: k = s mod n, flip = k even, K = flip ? n - k : *)
(* k, E = K DIV 2 + 2^521, digit u (top first) from bits 6 (86 - u) .. of E, *)
(* idx and neg as the code computes them).                                   *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

let p521_kp_flip = new_definition
 `p521_kp_flip s <=> EVEN(s MOD n_521)`;;

let p521_kp_K = new_definition
 `p521_kp_K s = if p521_kp_flip s then n_521 - s MOD n_521 else s MOD n_521`;;

let p521_kp_e = new_definition
 `p521_kp_e s w = ((p521_kp_K s DIV 2 + 2 EXP 521) DIV 2 EXP (6 * w)) MOD 64`;;

let p521_kp_idx = new_definition
 `p521_kp_idx s u =
    if 32 <= p521_kp_e s (86 - u) then p521_kp_e s (86 - u) - 32
    else 31 - p521_kp_e s (86 - u)`;;

let p521_kp_neg = new_definition
 `p521_kp_neg s u <=>
    ((p521_kp_e s (86 - u) < 32 <=> ODD(p521_kp_idx s u)) <=>
     (2 <= u /\ EVEN u))`;;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The CT window loop: the state after the start (u = 0) and after the       *)
(* windows 1 .. u, each 5 doublings and a doubling with the addition of the  *)
(* looked-up entry of digit u; the result, with the final negation.          *)
(* ------------------------------------------------------------------------- *)

let p521_kp_lk = new_definition
 `p521_kp_lk Xi Yi Zi s u =
    p521_kp_look 31 Xi Yi Zi (p521_kp_idx s u) (p521_kp_neg s u)`;;

let p521_kp_st = define
 `p521_kp_st Xi Yi Zi s 0 = FST(p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0)) /\
  p521_kp_st Xi Yi Zi s (SUC u) =
    p521_kp_dbladd (ITER 5 p521_kp_dbl (p521_kp_st Xi Yi Zi s u))
                   (p521_kp_lk Xi Yi Zi s (SUC u))`;;

let p521_kp_flipy = new_definition
 `p521_kp_flipy b (x:int,y:int,z:int) =
    (x,(if b then (--y) rem &p_521 else y),z)`;;

let p521_kp_result = new_definition
 `p521_kp_result Xi Yi Zi s =
    p521_kp_flipy (p521_kp_flip s)
     (p521_kp_final (p521_kp_st Xi Yi Zi s 86)
                    (SND(p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0))))`;;

(* ========================================================================= *)
(* The matching engine.                                                      *)
(*                                                                           *)
(*   P521_KP_LET_MATCH def args facts                                        *)
(*                                                                           *)
(* def: one of the chain definitions |- !... . f a1 .. ak = let ... in out    *)
(* (tupled arguments allowed); args: the actual int arguments, in the order  *)
(* of the flattened parameter tuples; facts: theorems, among them (split at  *)
(* conjunctions) congruences (t == E) (mod &p_521), one per binding (other   *)
(* theorems are ignored). It proves  facts' |- f args = out' where out' is   *)
(* out with each binding x replaced by t_x rem &p_521, t_x the left side of  *)
(* the fact used for x: the facts are matched to the bindings by the         *)
(* polynomial normal form (INT_POLY_CONV) of E and of the binding's          *)
(* polynomial, after "a rem &p_521" -> a in both (so the arguments may be    *)
(* atoms or "atom rem &p_521"), in fact order (a fact is used once).         *)
(* ========================================================================= *)

let P521_KP_CONG_NEG = prove
 (`!x y n:int. (x == y) (mod n) ==> (--x == --y) (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_ADD = prove
 (`!x x' y y' n:int.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x + y == x' + y') (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_SUB = prove
 (`!x x' y y' n:int.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x - y == x' - y') (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_MUL = prove
 (`!x x' y y' n:int.
     (x == x') (mod n) /\ (y == y') (mod n) ==> (x * y == x' * y') (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_TRANS = prove
 (`!x y z n:int. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_SYM = prove
 (`!x y n:int. (x == y) (mod n) ==> (y == x) (mod n)`,
  INTEGER_TAC);;

let P521_KP_CONG_EQ_TRANS = prove
 (`!x y z n:int. (x == y) (mod n) /\ y = z ==> (x == z) (mod n)`,
  MESON_TAC[]);;

let P521_KP_REM_OF_CONG = prove
 (`!t e. (t == e) (mod &p_521) ==> t rem &p_521 = e rem &p_521`,
  REWRITE_TAC[INT_REM_EQ]);;

let p521_kp_p_tm = `&p_521:int`;;

let p521_kp_is_remp tm =
  match tm with
    Comb(Comb(Const("rem",_),_),p) -> p = p521_kp_p_tm
  | _ -> false;;

let p521_kp_dest_cong tm =
  match strip_comb tm with
    (Const("==",_), [a; b; Comb(Const("int_mod",_),p)]) when p = p521_kp_p_tm -> a, b
  | _ -> failwith "p521_kp_dest_cong";;

(* |- (tm == tm') (mod &p_521), tm' = tm with "a rem &p_521" -> a *)

let rec P521_KP_STRIP_CONG tm =
  if not (can (find_term p521_kp_is_remp) tm) then
    ISPECL [tm; p521_kp_p_tm] INT_CONG_REFL
  else match tm with
    Comb(Comb(Const("rem",_),a),p) when p = p521_kp_p_tm ->
      MATCH_MP P521_KP_CONG_TRANS
        (CONJ (ISPECL [a; p] INT_REM_MOD_SELF) (P521_KP_STRIP_CONG a))
  | Comb(Comb(Const("int_add",_),a),b) ->
      MATCH_MP P521_KP_CONG_ADD (CONJ (P521_KP_STRIP_CONG a) (P521_KP_STRIP_CONG b))
  | Comb(Comb(Const("int_sub",_),a),b) ->
      MATCH_MP P521_KP_CONG_SUB (CONJ (P521_KP_STRIP_CONG a) (P521_KP_STRIP_CONG b))
  | Comb(Comb(Const("int_mul",_),a),b) ->
      MATCH_MP P521_KP_CONG_MUL (CONJ (P521_KP_STRIP_CONG a) (P521_KP_STRIP_CONG b))
  | Comb(Const("int_neg",_),a) ->
      MATCH_MP P521_KP_CONG_NEG (P521_KP_STRIP_CONG a)
  | Comb(Comb(Const("int_pow",_),a),k) ->
      MATCH_MP (ISPECL [p521_kp_p_tm; k] INT_CONG_POW) (P521_KP_STRIP_CONG a)
  | _ -> ISPECL [tm; p521_kp_p_tm] INT_CONG_REFL;;

(* |- (tm == nf) (mod &p_521), nf the normal form of the stripped tm *)

let P521_KP_NORM_CONG tm =
  let sth = P521_KP_STRIP_CONG tm in
  let _, s = p521_kp_dest_cong(concl sth) in
  let nth = INT_POLY_CONV s in
  MATCH_MP P521_KP_CONG_EQ_TRANS (CONJ sth nth);;

let p521_kp_flatten_vs =
  let rec f t = if is_pair t then let a, b = dest_pair t in f a @ f b else [t] in
  fun args -> itlist (fun a acc -> f a @ acc) args [];;

let p521_kp_glue_failures = ref ([]:term list);;

let P521_KP_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    let dth = SPEC_ALL def in
    let vs = p521_kp_flatten_vs (snd(strip_comb(lhs(concl dth)))) in
    if length vs <> length args then
      failwith ("P521_KP_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "P521_KP_LET_MATCH: arguments do not fit the definition" in
    let cths = filter (fun th -> can p521_kp_dest_cong (concl th))
                 (itlist (fun th acc -> CONJUNCTS th @ acc) facts []) in
    (* entries (nf, t, |- (t == nf) (mod p), used) *)
    let entries = map (fun th ->
        let t, e = p521_kp_dest_cong(concl th) in
        let nth = P521_KP_NORM_CONG e in
        let nf = snd(p521_kp_dest_cong(concl nth)) in
        (nf, t, MATCH_MP P521_KP_CONG_TRANS (CONJ th nth), ref false)) cths in
    let lookup x e =
      (* e = poly rem p: find t with (t == poly) and prove t rem p = e *)
      let poly = rand(rator e) in
      let nth = P521_KP_NORM_CONG poly in
      let nf = snd(p521_kp_dest_cong(concl nth)) in
      let cands = filter (fun (nf',_,_,_) -> nf' = nf) entries in
      let (_, t, tth, u) =
        try find (fun (_,_,_,u) -> not !u) cands with Failure _ ->
        try hd cands with Failure _ ->
          (p521_kp_glue_failures := nf :: !p521_kp_glue_failures;
           failwith ("P521_KP_LET_MATCH: no fact for binding " ^
                     fst(dest_var x) ^ " = " ^ string_of_term e)) in
      u := true;
      (* (t == nf), (nf == poly) |- (t == poly) *)
      let cth = MATCH_MP P521_KP_CONG_TRANS
                  (CONJ tth (MATCH_MP P521_KP_CONG_SYM nth)) in
      MATCH_MP P521_KP_REM_OF_CONG cth in
    let rec walk th =
      match rand(concl th) with
        Comb(Comb(Const("LET",_),(Abs(x,Comb(Const("LET_END",_),_)) as g)),e)
        as tm ->
          let fth = lookup x e in
          let l = lhs(concl fth) in
          let th1 = AP_TERM (rator tm) (SYM fth) in
          let th2 = ISPECL [g; l] pth in
          let th3 = BETA_CONV (rand(concl th2)) in
          let th4 = ISPEC (rand(rand(concl th3))) qth in
          walk (TRANS th (TRANS th1 (TRANS th2 (TRANS th3 th4))))
      | _ -> th in
    walk th0;;

(* ------------------------------------------------------------------------- *)
(* Test support: the facts a code run would give for a chain, with fresh     *)
(* atoms t_x for the bindings (each as an assumption).                       *)
(* ------------------------------------------------------------------------- *)

let p521_kp_test_facts def args =
  let dth = SPEC_ALL def in
  let vs = p521_kp_flatten_vs (snd(strip_comb(lhs(concl dth)))) in
  let body = rand(concl(INST (zip args vs) dth)) in
  let rec go tm acc =
    match tm with
      Comb(Comb(Const("LET",_),Abs(x,Comb(Const("LET_END",_),b))),e) ->
        let poly = rand(rator e) in
        let t = mk_var("t_" ^ fst(dest_var x), `:int`) in
        let fact = mk_comb(mk_comb(mk_comb(`(==):int->int->(int->int->bool)->bool`, t),
                                   poly), `mod &p_521`) in
        go (vsubst [t,x] b) (ASSUME fact :: acc)
    | _ -> rev acc in
  go body [];;

(* ========================================================================= *)
(* Part 3: EC basics, the chain tools, the doubling.                         *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic mod p_521.                                                     *)
(* ------------------------------------------------------------------------- *)

let P521_KP_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_521)) ==> coprime(c,&p_521)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_521 /\ c rem &p_521 < &p_521` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_521`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P521] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_521))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P521_KP_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_521)) /\ (a * c == b * c) (mod &p_521)
           ==> (a == b) (mod &p_521)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_KP_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P521_KP_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_521)) /\ ~((b == &0) (mod &p_521))
         ==> ~((a * b == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_521))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P521_KP_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

let P521_KP_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_521 /\ &0 <= b /\ b < &p_521
         ==> ((a == b) (mod &p_521) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_521:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P521_KP_SMALL_NZ = prove
 (`!k. 0 < k /\ k < p_521 ==> ~((&k == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&k:int`; `&0:int`] P521_KP_REDUCED_CONG) THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_LE_REFL; INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_521] THEN ASM_ARITH_TAC);;

let P521_KP_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_521))`,
  MATCH_MP_TAC P521_KP_SMALL_NZ THEN REWRITE_TAC[p_521] THEN ARITH_TAC);;

let P521_KP_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_521))`,
  MATCH_MP_TAC P521_KP_SMALL_NZ THEN REWRITE_TAC[p_521] THEN ARITH_TAC);;

let P521_KP_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_521)) ==> ~((a pow k == &0) (mod &p_521))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P521_KP_ONE_NZ] THEN
  ASM_MESON_TAC[P521_KP_NZ_MUL]);;

let P521_KP_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_521) /\ ~((b == &0) (mod &p_521))
         ==> ~((a == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_521))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_521)`;
                         `(a == &0) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

let P521_KP_CONG_ZERO = prove
 (`!a b. (a == b) (mod &p_521) /\ (b == &0) (mod &p_521)
         ==> (a == &0) (mod &p_521)`,
  CONV_TAC INTEGER_RULE);;

let P521_KP_REM_CONG = prove
 (`!a. (a rem &p_521 == a) (mod &p_521)`,
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let P521_KP_REM_RANGE = prove
 (`!a. &0 <= a rem &p_521 /\ a rem &p_521 < &p_521`,
  GEN_TAC THEN REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Affine points of P-521: curve, chord and tangent (copied from             *)
(* common/p521_signed_comb.ml, renamed).                                     *)
(* ------------------------------------------------------------------------- *)

let P521_KP_P521_NZ = prove
 (`~(&p_521:int = &0) /\ ~(p_521 = 0) /\ ODD p_521`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Membership of an affine point in the group. *)

let P521_KP_CURVE = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group <=>
         &0 <= x /\ x < &p_521 /\ &0 <= y /\ y < &p_521 /\
         (y pow 2 == x pow 3 - &3 * x + &b_521) (mod &p_521)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  REWRITE_TAC[weierstrass_curve; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES; P521_KP_P521_NZ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[INT_ARITH `x pow 3 + -- &3 * x + b:int = x pow 3 - &3 * x + b`;
              GSYM CONJ_ASSOC]);;

let P521_KP_Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group ==> ~(y = &0)`,
  REWRITE_TAC[P521_KP_CURVE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  MP_TAC(SPEC `x:int` NO_ROOTS_P521) THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> p ==> F`) THEN
  CONV_TAC INTEGER_RULE);;

let P521_KP_2Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group
         ==> ~((&2 * y) rem &p_521 = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_KP_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[P521_KP_CURVE]) THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`)) THEN
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; P521_KP_P521_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

let P521_KP_WEIERSTRASS_CHORD = prove
 (`!f a (b:A) x1 y1 x2 y2 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        l IN ring_carrier f /\ ~(x1 = x2) /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_add f x1 x2),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2) (ring_add f x1 x2)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIELD_TAC);;

let P521_KP_WEIERSTRASS_TANGENT = prove
 (`!f a (b:A) x1 y1 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ a IN ring_carrier f /\
        l IN ring_carrier f /\ ~(y1 = ring_0 f) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f l (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_mul f (ring_of_num f 2) x1),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2)
                      (ring_mul f (ring_of_num f 2) x1)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a)
     (ring_mul f (ring_of_num f 2) y1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `ring_mul f (ring_of_num f 2) (y1:A) IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_mul f (ring_of_num f 2) (y1:A) = ring_0 f)` THEN
  SPEC_TAC(`ring_mul f (ring_of_num f 2) (y1:A)`,`d:A`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Points of the group.                                                      *)
(* ------------------------------------------------------------------------- *)

let P521_KP_GROUP_ID = prove
 (`group_id p521_group = NONE`,
  REWRITE_TAC[P521_GROUP]);;

let P521_KP_NONE_IN = prove
 (`NONE IN group_carrier p521_group`,
  REWRITE_TAC[GSYM P521_KP_GROUP_ID; GROUP_ID]);;

let P521_KP_INV_NONE = prove
 (`group_inv p521_group NONE = NONE`,
  REWRITE_TAC[GSYM P521_KP_GROUP_ID; GROUP_INV_ID]);;

let P521_KP_MUL_NONE = prove
 (`(!P. P IN group_carrier p521_group ==> group_mul p521_group NONE P = P) /\
   (!P. P IN group_carrier p521_group ==> group_mul p521_group P NONE = P)`,
  REWRITE_TAC[GSYM P521_KP_GROUP_ID] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]);;

let P521_KP_NEG = prove
 (`!x y. group_inv p521_group (SOME(x,y)) = SOME(x,(--y) rem &p_521)`,
  REWRITE_TAC[P521_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES]);;

let P521_KP_Y_NZ = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group
         ==> ~((y == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_KP_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [P521_KP_CURVE]) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`y:int`; `&0:int`] P521_KP_REDUCED_CONG) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [REWRITE_TAC[INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
                  ASM_MESON_TAC[]]);;

(* The general chord and tangent on affine points of the curve. *)

let P521_KP_CHORD = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p521_group /\
        SOME(x2,y2) IN group_carrier p521_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_521)
        ==> group_mul p521_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_521,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_KP_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P521_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_521`] P521_KP_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521;
              IN_INTEGER_MOD_RING_CARRIER; P521_KP_P521_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P521_KP_P521_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P521_KP_TANGENT = prove
 (`!x1 y1 l.
        SOME(x1,y1) IN group_carrier p521_group /\
        (l * (&2 * y1) == &3 * x1 pow 2 - &3) (mod &p_521)
        ==> group_mul p521_group (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME((l pow 2 - &2 * x1) rem &p_521,
                 (l * (x1 - (l pow 2 - &2 * x1)) - y1) rem &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KP_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KP_2Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [P521_KP_CURVE]) THEN
  ASM_REWRITE_TAC[P521_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`; `x1:int`; `y1:int`; `l rem &p_521`]
   P521_KP_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521;
              IN_INTEGER_MOD_RING_CARRIER; P521_KP_P521_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[P521_KP_P521_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `((l:int) * (&2 * y1) == &3 * x1 pow 2 - &3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Representations. A point at scale z: R = NONE if z == 0, else             *)
(* R = SOME(x,y) with X == x z^2 and N == 2 y z^3. A state                   *)
(* (X,N,Z,U,V,f) at scale F0 represents R if (X,N) represents R at scale     *)
(* Z * F0 and f satisfies the L invariant: L = U V - f + N^2 is              *)
(* 3 X^2 - 3 (Z F0)^4 = (3 x^2 + a) (Z F0)^4, a = -3.                        *)
(* ------------------------------------------------------------------------- *)

let p521_kp_jac = new_definition
 `p521_kp_jac R (X:int,N:int,z:int) <=>
    if (z == &0) (mod &p_521) then R = NONE
    else ?x y. R = SOME(x,y) /\ R IN group_carrier p521_group /\
               (X == x * z pow 2) (mod &p_521) /\
               (N == &2 * y * z pow 3) (mod &p_521)`;;

let p521_kp_rep = new_definition
 `p521_kp_rep F0 R (X:int,N:int,Z:int,U:int,V:int,f:int) <=>
    p521_kp_jac R (X,N,Z * F0) /\
    (f == U * V + N pow 2 - &3 * X pow 2 + &3 * (Z * F0) pow 4) (mod &p_521)`;;

let P521_KP_JAC_IN = prove
 (`!R X N z. p521_kp_jac R (X,N,z) ==> R IN group_carrier p521_group`,
  REWRITE_TAC[p521_kp_jac] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN SIMP_TAC[P521_KP_NONE_IN] THEN MESON_TAC[]);;

let P521_KP_JAC_CONG = prove
 (`!R X N z X' N' z'.
        (X == X') (mod &p_521) /\ (N == N') (mod &p_521) /\
        (z == z') (mod &p_521)
        ==> (p521_kp_jac R (X,N,z) <=> p521_kp_jac R (X',N',z'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_jac] THEN
  SUBGOAL_THEN `(z == &0) (mod &p_521) <=> (z' == &0) (mod &p_521)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(z == z') (mod &p_521)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(TAUT `(p <=> p') /\ (q <=> q') ==> (p /\ q <=> p' /\ q')`) THEN
  CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Chain tools.                                                              *)
(*                                                                           *)
(*   p521_kp_chain_binds def : the bindings [(x, poly)] (x = poly rem p) and *)
(*     the output term of a chain definition;                                *)
(*   p521_kp_chain_hyps def : the conjunction of (x == poly) (mod &p_521)    *)
(*     over the bindings, and the output;                                    *)
(*   P521_KP_CHAIN_EVAL def : |- f args = out[s] (let-chain evaluated);      *)
(*   P521_KP_CHAIN_RULE def lemma : for lemma |- A ==> H ==> C (H exactly    *)
(*     p521_kp_chain_hyps def, the binding variables free), proves           *)
(*     |- A ==> C', where C' is C with the bindings instantiated to their    *)
(*     values and the instantiated output replaced by f args.                *)
(* ------------------------------------------------------------------------- *)

let p521_kp_mk_cong =
  let c = `(==):int->int->(int->int->bool)->bool` and m = `mod &p_521` in
  fun x e -> mk_comb(mk_comb(mk_comb(c,x),e),m);;

let p521_kp_mk_rem =
  let r = `(rem):int->int->int` and p = `&p_521:int` in
  fun e -> mk_comb(mk_comb(r,e),p);;

let p521_kp_chain_binds def =
  let rec go tm acc = match tm with
      Comb(Comb(Const("LET",_),Abs(x,Comb(Const("LET_END",_),b))),e) ->
        go b ((x, rand(rator e)) :: acc)
    | _ -> rev acc, tm in
  go (rand(concl(SPEC_ALL def))) [];;

let p521_kp_chain_hyps def =
  let bs, out = p521_kp_chain_binds def in
  list_mk_conj (map (fun (x, e) -> p521_kp_mk_cong x e) bs), out;;

let P521_KP_CHAIN_EVAL def =
  CONV_RULE (RAND_CONV (TOP_DEPTH_CONV let_CONV)) (SPEC_ALL def);;

let P521_KP_CHAIN_RULE def lemma =
  let bs, out = p521_kp_chain_binds def in
  let sub = rev(rev_itlist (fun (x, e) sub -> (p521_kp_mk_rem (vsubst sub e), x) :: sub)
                       bs []) in
  let th = SPEC_ALL lemma in
  let a = lhand(concl th) in
  let th1 = INST sub (UNDISCH th) in
  let hs = conjuncts (lhand(concl th1)) in
  let hths = map (fun h -> let _, e = p521_kp_dest_cong h in
                           ISPEC e P521_KP_REM_CONG) hs in
  let th2 = MP th1 (end_itlist CONJ hths) in
  let eth = P521_KP_CHAIN_EVAL def in
  let th3 = GEN_REWRITE_RULE DEPTH_CONV [SYM eth] th2 in
  DISCH a th3;;

(* ========================================================================= *)
(* Part 4: congruence tactics and the doubling theorem.                      *)
(* ========================================================================= *)

prioritize_int();;

let p521_kp_cong_lhs th =
  try fst(p521_kp_dest_cong(concl th)) with Failure _ -> `F`;;

(* |- (tm == tm') (mod &p_521): tm' is tm with each subterm k that is a key *)
(* of the substitution (k, |- (k == e) (mod &p_521)) replaced by e,          *)
(* recursively (the keys are any terms: variables or products like Z * F0). *)

let rec P521_KP_SUBST_CONG sub tm =
  try let th = assoc tm sub in
      let _, e = p521_kp_dest_cong(concl th) in
      MATCH_MP P521_KP_CONG_TRANS (CONJ th (P521_KP_SUBST_CONG sub e))
  with Failure _ ->
  if not (exists (fun (k,_) -> free_in k tm) sub) then
    ISPECL [tm; p521_kp_p_tm] INT_CONG_REFL
  else match tm with
    Comb(Comb(Const("int_add",_),a),b) ->
      MATCH_MP P521_KP_CONG_ADD
        (CONJ (P521_KP_SUBST_CONG sub a) (P521_KP_SUBST_CONG sub b))
  | Comb(Comb(Const("int_sub",_),a),b) ->
      MATCH_MP P521_KP_CONG_SUB
        (CONJ (P521_KP_SUBST_CONG sub a) (P521_KP_SUBST_CONG sub b))
  | Comb(Comb(Const("int_mul",_),a),b) ->
      MATCH_MP P521_KP_CONG_MUL
        (CONJ (P521_KP_SUBST_CONG sub a) (P521_KP_SUBST_CONG sub b))
  | Comb(Const("int_neg",_),a) ->
      MATCH_MP P521_KP_CONG_NEG (P521_KP_SUBST_CONG sub a)
  | Comb(Comb(Const("int_pow",_),a),k) ->
      MATCH_MP (ISPECL [p521_kp_p_tm; k] INT_CONG_POW)
        (P521_KP_SUBST_CONG sub a)
  | _ -> ISPECL [tm; p521_kp_p_tm] INT_CONG_REFL;;

let P521_KP_CONG_TRANS3 = prove
 (`!a a' b b' n:int.
      (a == a') (mod n) /\ (b == b') (mod n) /\ (a' == b') (mod n)
      ==> (a == b) (mod n)`,
  INTEGER_TAC);;

(* Goal (a == b) (mod &p_521): substitute the keys ks (terms) by the        *)
(* assumptions (k == e) (mod &p_521), recursively, on both sides; the goal  *)
(* becomes (a' == b') (mod &p_521). For a key with several assumptions,    *)
(* the most recent one is used, unless ks also contains an assumption       *)
(* (k == e) (mod &p_521) itself, which then takes precedence.                *)

let P521_KP_SUBST_TAC ks =
  fun (asl,w as gl) ->
    let fks, vks = partition (can p521_kp_dest_cong) ks in
    let fths = map (fun t ->
        try find (fun th -> concl th = t) (map snd asl) with Failure _ ->
        failwith ("P521_KP_SUBST_TAC: not an assumption: " ^ string_of_term t))
      fks in
    let ths = filter (fun th -> mem (p521_kp_cong_lhs th) vks) (map snd asl) in
    let sub = map (fun th -> p521_kp_cong_lhs th, th) (fths @ ths) in
    let a, b = p521_kp_dest_cong w in
    let tha = P521_KP_SUBST_CONG sub a and thb = P521_KP_SUBST_CONG sub b in
    let a' = snd(p521_kp_dest_cong(concl tha))
    and b' = snd(p521_kp_dest_cong(concl thb)) in
    (MATCH_MP_TAC P521_KP_CONG_TRANS3 THEN
     MAP_EVERY EXISTS_TAC [a'; b'] THEN
     REWRITE_TAC[tha; thb]) gl;;

(* The same with explicit theorems. *)

let P521_KP_SUBST_THMS_TAC ths =
  fun (asl,w as gl) ->
    let sub = map (fun th -> p521_kp_cong_lhs th, th) ths in
    let a, b = p521_kp_dest_cong w in
    let tha = P521_KP_SUBST_CONG sub a and thb = P521_KP_SUBST_CONG sub b in
    let a' = snd(p521_kp_dest_cong(concl tha))
    and b' = snd(p521_kp_dest_cong(concl thb)) in
    (MATCH_MP_TAC P521_KP_CONG_TRANS3 THEN
     MAP_EVERY EXISTS_TAC [a'; b'] THEN
     REWRITE_TAC[tha; thb]) gl;;

(* An exact ring identity a' = b' closes (a' == b') (mod &p_521). *)

let P521_KP_RING_TAC =
  MATCH_MP_TAC INT_EQ_IMP_CONG THEN CONV_TAC INT_RING;;

(* ------------------------------------------------------------------------- *)
(* The doubling: a representation of R becomes one of -2R; Z = 0 stays 0     *)
(* (then -2R = NONE as well).                                                *)
(* ------------------------------------------------------------------------- *)

let p521_kp_dbl_hyps, p521_kp_dbl_out = p521_kp_chain_hyps p521_kp_dbl;;

let P521_KP_DBL_CONG = prove
 (mk_imp(`p521_kp_rep F0 R (X,N,Z,U,V,f)`,
   mk_imp(p521_kp_dbl_hyps,
     mk_comb(`p521_kp_rep F0 (group_inv p521_group (group_mul p521_group R R))`,
             p521_kp_dbl_out))),
  REWRITE_TAC[p521_kp_rep] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(L == &3 * X pow 2 - &3 * (Z * F0) pow 4) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`L:int`; `g:int`; `f:int`] THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    P521_KP_SUBST_TAC [`fd:int`; `Ud:int`; `Vd:int`; `Nd:int`; `Xd:int`;
                       `Zd:int`; `G:int`; `D:int`; `v:int`; `g:int`;
                       `L:int`] THEN
    P521_KP_RING_TAC] THEN
  SUBGOAL_THEN `(Zd * F0 == N * (Z * F0)) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Zd:int`] THEN P521_KP_RING_TAC; ALL_TAC] THEN
  UNDISCH_TAC `p521_kp_jac R (X,N,Z * F0)` THEN REWRITE_TAC[p521_kp_jac] THEN
  ASM_CASES_TAC `(Z * F0 == &0) (mod &p_521)` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(Zd * F0 == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC
       [`(Zd * F0 == N * (Z * F0)) (mod &p_521)`;
        `(Z * F0 == &0) (mod &p_521)`] THEN
      CONV_TAC INTEGER_RULE;
      SIMP_TAC[P521_KP_MUL_NONE; P521_KP_NONE_IN; P521_KP_INV_NONE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KP_Y_NZ) THEN
  SUBGOAL_THEN `~((Zd * F0 == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_KP_CONG_NZ THEN
    EXISTS_TAC `&2 * y * (Z * F0) pow 4` THEN CONJ_TAC THENL
     [P521_KP_SUBST_TAC [`Zd * F0`; `N:int`] THEN P521_KP_RING_TAC;
      ASM_SIMP_TAC[P521_KP_NZ_MUL; P521_KP_NZ_POW; P521_KP_TWO_NZ]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `?l. (l * (&2 * y) == &3 * x pow 2 - &3) (mod &p_521)`
  (X_CHOOSE_TAC `l:int`) THENL
   [MP_TAC(ISPECL [`&2 * y`; `&3 * x pow 2 - &3`; `&p_521`] INT_CONG_SOLVE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC P521_KP_COPRIME THEN
      ASM_SIMP_TAC[P521_KP_NZ_MUL; P521_KP_TWO_NZ];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv p521_group (group_mul p521_group (SOME(x,y)) (SOME(x,y)))
    IN group_carrier p521_group`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `l:int`] P521_KP_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[P521_KP_NEG] THEN DISCH_TAC THEN
  EXISTS_TAC `(l pow 2 - &2 * x) rem &p_521` THEN
  EXISTS_TAC `(--((l * (x - (l pow 2 - &2 * x)) - y) rem &p_521)) rem &p_521` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(L == &2 * y * l * (Z * F0) pow 4) (mod &p_521)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(L == &3 * X pow 2 - &3 * (Z * F0) pow 4) (mod &p_521)`;
      `(X == x * (Z * F0) pow 2) (mod &p_521)`;
      `(l * (&2 * y) == &3 * x pow 2 - &3) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l pow 2 - &2 * x` P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `--((l * (x - (l pow 2 - &2 * x)) - y) rem &p_521)`
    P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `(l * (x - (l pow 2 - &2 * x)) - y)` P521_KP_REM_CONG) THEN
  SPEC_TAC(`--((l * (x - (l pow 2 - &2 * x)) - y) rem &p_521) rem &p_521`,
           `y3':int`) THEN
  SPEC_TAC(`(l * (x - (l pow 2 - &2 * x)) - y) rem &p_521`, `y3:int`) THEN
  SPEC_TAC(`(l pow 2 - &2 * x) rem &p_521`, `x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [P521_KP_SUBST_TAC [`Xd:int`; `D:int`; `v:int`; `g:int`; `L:int`;
                       `X:int`; `N:int`; `Zd * F0`; `x3:int`] THEN
    P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`Nd:int`; `fd:int`; `G:int`; `D:int`; `v:int`;
                       `g:int`; `L:int`; `X:int`; `N:int`; `Zd * F0`;
                       `y3':int`; `y3:int`] THEN
    P521_KP_RING_TAC]);;

let P521_KP_DBL = prove
 (`!F0 R X N Z U V f.
        p521_kp_rep F0 R (X,N,Z,U,V,f)
        ==> p521_kp_rep F0 (group_inv p521_group (group_mul p521_group R R))
                        (p521_kp_dbl (X,N,Z,U,V,f))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_dbl P521_KP_DBL_CONG));;

(* ========================================================================= *)
(* Part 5: the doubling followed by the mixed addition.                      *)
(*                                                                           *)
(* p521_kp_dbladd s (x,n) first doubles s (as p521_kp_dbl does, but without *)
(* U and V), giving Rd = -2R at the scale Zd * F0, then adds the affine     *)
(* point Pt given at the scale F0 (x == xT F0^2, n == 2 yT F0^3), giving    *)
(* -(Rd + Pt) at the scale Zs * F0 = 2 (xT - x1) (Zd F0)^3. This is right   *)
(* unless Rd = NONE or Rd = Pt: for Rd = -Pt the result has Zs * F0 == 0    *)
(* and represents NONE = -(Rd + Pt) (the L invariant still holds).          *)
(* ========================================================================= *)

prioritize_int();;

let P521_KP_JAC_NONE = prove
 (`!X N z. p521_kp_jac NONE (X,N,z) <=> (z == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_kp_jac] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let P521_KP_SUB_CONG_0 = prove
 (`!a b. (a - b == &0) (mod &p_521) <=> (a == b) (mod &p_521)`,
  CONV_TAC INTEGER_RULE);;

let p521_kp_dbladd_hyps, p521_kp_dbladd_out = p521_kp_chain_hyps p521_kp_dbladd;;

let P521_KP_DBLADD_CONG = prove
 (mk_imp(`p521_kp_rep F0 R (X,N,Z,U,V,f) /\ p521_kp_jac Pt (x,n,F0) /\
          ~((F0 == &0) (mod &p_521)) /\
          ~(group_inv p521_group (group_mul p521_group R R) = NONE) /\
          ~(group_inv p521_group (group_mul p521_group R R) = Pt)`,
   mk_imp(p521_kp_dbladd_hyps,
     mk_comb(`p521_kp_rep F0
               (group_inv p521_group
                 (group_mul p521_group
                   (group_inv p521_group (group_mul p521_group R R)) Pt))`,
             p521_kp_dbladd_out))),
  REWRITE_TAC[p521_kp_rep] THEN
  ABBREV_TAC `Rd = group_inv p521_group (group_mul p521_group R R)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* the doubled point Rd at the scale Zd * F0 *)
  MP_TAC(INST [`D + Nd:int`,`Ud:int`; `D - Nd + L:int`,`Vd:int`]
           P521_KP_DBL_CONG) THEN
  ASM_REWRITE_TAC[p521_kp_rep; INT_CONG_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [p521_kp_jac] THEN
  ASM_CASES_TAC `(Zd * F0 == &0) (mod &p_521)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:int` (X_CHOOSE_THEN `y1:int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (* the added point Pt at the scale F0 *)
  UNDISCH_TAC `p521_kp_jac Pt (x,n,F0)` THEN
  GEN_REWRITE_TAC LAND_CONV [p521_kp_jac] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xT:int` (X_CHOOSE_THEN `yT:int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `SOME(x1:int,y1:int) IN group_carrier p521_group /\
    SOME(xT:int,yT:int) IN group_carrier p521_group`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[P521_KP_CURVE] THEN STRIP_TAC THEN
  (* h == (xT - x1) (Zd F0)^2 *)
  SUBGOAL_THEN `(h == (xT - x1) * (Zd * F0) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`h:int`; `x:int`; `zz:int`; `Xd:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:int = xT` THENL
   [(* the same x: Rd = -Pt, the sum is NONE *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(y1:int = yT)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(SOME(xT:int,y1:int) = SOME(xT,yT))` THEN
      REWRITE_TAC[option_INJ; PAIR_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul p521_group (SOME(xT:int,y1:int)) (SOME(xT,yT)) = NONE`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[P521_GROUP; weierstrass_add]; ALL_TAC] THEN
    REWRITE_TAC[P521_KP_INV_NONE; P521_KP_JAC_NONE] THEN CONJ_TAC THENL
     [P521_KP_SUBST_TAC [`Zs:int`; `h2:int`; `h:int`] THEN P521_KP_RING_TAC;
      P521_KP_SUBST_TAC [`fs:int`; `Us:int`; `Vs:int`; `Ns:int`; `Xs:int`;
                         `Zs:int`; `E:int`; `P2:int`; `M:int`; `c:int`;
                         `W:int`; `J:int`; `II:int`; `rr:int`; `h2:int`;
                         `h:int`] THEN
      P521_KP_RING_TAC];
    ALL_TAC] THEN
  (* different x: the chord *)
  SUBGOAL_THEN `~((xT - x1 == &0) (mod &p_521))` ASSUME_TAC THENL
   [REWRITE_TAC[P521_KP_SUB_CONG_0] THEN
    MP_TAC(SPECL [`xT:int`; `x1:int`] P521_KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?l. (l * (xT - x1) == yT - y1) (mod &p_521)`
  (X_CHOOSE_TAC `l:int`) THENL
   [MP_TAC(ISPECL [`xT - x1:int`; `yT - y1:int`; `&p_521`] INT_CONG_SOLVE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC P521_KP_COPRIME THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yT == y1 + l * (xT - x1)) (mod &p_521)` ASSUME_TAC THENL
   [UNDISCH_TAC `(l * (xT - x1) == yT - y1) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(l * (&2 * y1 + l * (xT - x1)) == x1 pow 2 + x1 * xT + xT pow 2 - &3)
    (mod &p_521)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_KP_CANCEL THEN EXISTS_TAC `xT - x1:int` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(yT == y1 + l * (xT - x1)) (mod &p_521)`;
      `(y1 pow 2 == x1 pow 3 - &3 * x1 + &b_521) (mod &p_521)`;
      `(yT pow 2 == xT pow 3 - &3 * xT + &b_521) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv p521_group (group_mul p521_group (SOME(x1,y1)) (SOME(xT,yT)))
    IN group_carrier p521_group`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL [`x1:int`; `y1:int`; `xT:int`; `yT:int`; `l:int`]
    P521_KP_CHORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[P521_KP_NEG] THEN
  MP_TAC(ISPEC `l pow 2 - x1 - xT` P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `--((l * (x1 - (l pow 2 - x1 - xT)) - y1) rem &p_521)`
    P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `(l * (x1 - (l pow 2 - x1 - xT)) - y1)` P521_KP_REM_CONG) THEN
  SPEC_TAC(`--((l * (x1 - (l pow 2 - x1 - xT)) - y1) rem &p_521) rem &p_521`,
           `y3':int`) THEN
  SPEC_TAC(`(l * (x1 - (l pow 2 - x1 - xT)) - y1) rem &p_521`, `y3:int`) THEN
  SPEC_TAC(`(l pow 2 - x1 - xT) rem &p_521`, `x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  (* the values at the new scale z2 = Zs * F0 *)
  SUBGOAL_THEN `(E == (x3 - x1) * (Zs * F0) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`E:int`; `rr:int`; `J:int`; `W:int`; `II:int`;
                       `h2:int`; `h:int`; `r:int`; `nZ:int`; `n:int`;
                       `zz:int`; `Nd:int`; `Xd:int`; `Zs:int`; `yT:int`;
                       `x3:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(J == (xT - x1) * (Zs * F0) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`J:int`; `II:int`; `h2:int`; `h:int`; `Zs:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(r == l * (Zs * F0)) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`r:int`; `nZ:int`; `n:int`; `zz:int`; `Nd:int`;
                       `Zs:int`; `h2:int`; `h:int`; `yT:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Xs == x3 * (Zs * F0) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Xs:int`; `E:int`; `W:int`; `II:int`; `h2:int`;
                       `h:int`; `Xd:int`; `Zs:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Ns == &2 * y3' * (Zs * F0) pow 3) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Ns:int`; `M:int`; `E:int`; `r:int`; `c:int`;
                       `J:int`; `Nd:int`; `Zs:int`; `h2:int`; `h:int`;
                       `y3':int`; `y3:int`; `x3:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Zs * F0 == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_KP_CONG_NZ THEN
    EXISTS_TAC `&2 * (xT - x1) * (Zd * F0) pow 3` THEN CONJ_TAC THENL
     [P521_KP_SUBST_TAC [`Zs:int`; `h2:int`; `h:int`] THEN P521_KP_RING_TAC;
      ASM_SIMP_TAC[P521_KP_NZ_MUL; P521_KP_NZ_POW; P521_KP_TWO_NZ]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p521_kp_jac] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x3:int`; `y3':int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the L invariant: from the curve, through the relation mu *)
  P521_KP_SUBST_TAC [`fs:int`; `Us:int`; `Vs:int`; `P2:int`; `E:int`;
                     `J:int`; `r:int`; `Ns:int`; `Xs:int`; `x3:int`;
                     `y3:int`; `y3':int`] THEN
  UNDISCH_TAC
   `(l * (&2 * y1 + l * (xT - x1)) == x1 pow 2 + x1 * xT + xT pow 2 - &3)
    (mod &p_521)` THEN
  CONV_TAC INTEGER_RULE);;

let P521_KP_DBLADD = prove
 (`!F0 R Pt X N Z U V f x n.
        p521_kp_rep F0 R (X,N,Z,U,V,f) /\ p521_kp_jac Pt (x,n,F0) /\
        ~((F0 == &0) (mod &p_521)) /\
        ~(group_inv p521_group (group_mul p521_group R R) = NONE) /\
        ~(group_inv p521_group (group_mul p521_group R R) = Pt)
        ==> p521_kp_rep F0
              (group_inv p521_group
                (group_mul p521_group
                  (group_inv p521_group (group_mul p521_group R R)) Pt))
              (p521_kp_dbladd (X,N,Z,U,V,f) (x,n))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_dbladd P521_KP_DBLADD_CONG));;

(* ========================================================================= *)
(* Part 6: the co-Z table, algebraic part.                                   *)
(*                                                                           *)
(* Notation: D = 2P, T_i = (2i + 1)P, sigma_i = (-1)^i, z_0 = Zi * 2 Yi,     *)
(* lam_(i+1) = (x(T_i) - x(D)) z_i^2, z_(i+1) = z_i lam_(i+1). The forward   *)
(* state after step i, (Q,m,n,A,Bb,l,x,lam), satisfies p521_kp_fwdrep with   *)
(* (xD,yD) = D, (xa,ya) = T_i, xb = x(T_(i+1)), sg = sigma_i, z = z_i and    *)
(* lam0 = lam_(i+1) (so z * lam0 = z_(i+1)).                                 *)
(* ========================================================================= *)

prioritize_int();;

let p521_kp_fwdrep = new_definition
 `p521_kp_fwdrep (xD:int,yD:int,xa:int,ya:int,xb:int) (sg:int) (z:int) (lam0:int)
                 (Q:int,m:int,n:int,A:int,Bb:int,l:int,x:int,lam:int) <=>
    (lam0 == (xa - xD) * z pow 2) (mod &p_521) /\
    (Q == yD * z pow 3) (mod &p_521) /\
    (m == lam0 pow 2) (mod &p_521) /\
    (n == sg * ya * z pow 3) (mod &p_521) /\
    (A == sg * (ya - yD) * z pow 3) (mod &p_521) /\
    (Bb == xD * (z * lam0) pow 2) (mod &p_521) /\
    (l == lam0 pow 3) (mod &p_521) /\
    (x == xb * (z * lam0) pow 2) (mod &p_521) /\
    (lam == (xb - xD) * (z * lam0) pow 2) (mod &p_521)`;;

(* The first part of the init: the scales z_0^2, z_0 and the x of entry 0. *)

let p521_kp_initrep = new_definition
 `p521_kp_initrep (xP:int,yP:int,xD:int,yD:int,xb:int) (Yi:int) (Zi:int)
                  ((Z2:int,E4:int,Y2y:int),(x0:int,lam1:int),
                   (s:int#int#int#int#int#int#int#int)) <=>
    (Z2 * E4 == (Zi * (&2 * Yi)) pow 2) (mod &p_521) /\
    (Zi * Y2y == Zi * (&2 * Yi)) (mod &p_521) /\
    (x0 == xP * (Zi * (&2 * Yi)) pow 2) (mod &p_521) /\
    p521_kp_fwdrep (xD,yD,xP,yP,xb) (&1) (Zi * (&2 * Yi)) lam1 s`;;

(* A rescaled entry (x,n) of the point (xq,yq) at the scale F, with the      *)
(* backward (M2,M3) for the entries below it (v = z_i).                      *)

let p521_kp_backrep = new_definition
 `p521_kp_backrep (Fz:int) (v:int) (xq:int) (yq:int)
                  ((M2:int,M3:int),(x:int,n:int)) <=>
    (M2 * v pow 2 == Fz pow 2) (mod &p_521) /\
    (M3 * v pow 3 == Fz pow 3) (mod &p_521) /\
    (x == xq * Fz pow 2) (mod &p_521) /\
    (n == &2 * yq * Fz pow 3) (mod &p_521)`;;

(* The scales of the final mapping, and the result of the post-table part. *)

let p521_kp_scales = new_definition
 `p521_kp_scales (Fz:int) (F2s:int,F4s:int,F4c:int) <=>
    (F2s == &2 * Fz pow 2) (mod &p_521) /\
    (F4s == &4 * Fz pow 2) (mod &p_521) /\
    (F4c == &4 * Fz pow 3) (mod &p_521)`;;

let p521_kp_postrep = new_definition
 `p521_kp_postrep Fz R (s:int#int#int#int#int#int,sc:int#int#int) <=>
    p521_kp_rep Fz R s /\ p521_kp_scales Fz sc`;;

(* ------------------------------------------------------------------------- *)
(* The init: the doubling D = 2P (slope lt) and the first addition T_1 =     *)
(* D + P (slope lc), from the input Xi == xP Zi^2, Yi == yP Zi^3.            *)
(* ------------------------------------------------------------------------- *)

let p521_kp_tinit_hyps, p521_kp_tinit_out = p521_kp_chain_hyps p521_kp_tinit;;

let P521_KP_TINIT_CONG = prove
 (mk_imp(`(Xi == xP * Zi pow 2) (mod &p_521) /\
          (Yi == yP * Zi pow 3) (mod &p_521) /\
          (lt * (&2 * yP) == &3 * xP pow 2 - &3) (mod &p_521) /\
          (xD == lt pow 2 - &2 * xP) (mod &p_521) /\
          (yD == lt * (xP - xD) - yP) (mod &p_521) /\
          (yP == yD + lc * (xP - xD)) (mod &p_521) /\
          (xb == lc pow 2 - xD - xP) (mod &p_521)`,
   mk_imp(p521_kp_tinit_hyps,
     mk_comb(`p521_kp_initrep (xP,yP,xD,yD,xb) Yi Zi`, p521_kp_tinit_out))),
  REWRITE_TAC[p521_kp_initrep; p521_kp_fwdrep] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(yD == yP - lc * (xP - xD)) (mod &p_521)` ASSUME_TAC THENL
   [UNDISCH_TAC `(yP == yD + lc * (xP - xD)) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Mm == lt * (Zi * (&2 * Yi))) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Mm:int`; `U0:int`; `V0:int`; `Z2:int`; `Xi:int`;
                       `Yi:int`] THEN
    UNDISCH_TAC `(lt * (&2 * yP) == &3 * xP pow 2 - &3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0 == xP * (Zi * (&2 * Yi)) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`x0:int`; `E4:int`; `Eb:int`; `Xi:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bb0 == xD * (Zi * (&2 * Yi)) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Bb0:int`; `Mm:int`; `x0:int`;
                       `(xD == lt pow 2 - &2 * xP) (mod &p_521)`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam1 == (xP - xD) * (Zi * (&2 * Yi)) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`lam1:int`; `x0:int`; `Bb0:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(n0 == &1 * yP * (Zi * (&2 * Yi)) pow 3) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`n0:int`; `E2:int`; `E4:int`; `Eb:int`; `Yi:int`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Qe == yD * (Zi * (&2 * Yi)) pow 3) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Qe:int`; `Mm:int`; `lam1:int`; `n0:int`;
                       `(yD == lt * (xP - xD) - yP) (mod &p_521)`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(A1 == &1 * (yP - yD) * (Zi * (&2 * Yi)) pow 3) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`A1:int`; `n0:int`; `Qe:int`] THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bb1 == xD * ((Zi * (&2 * Yi)) * lam1) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Bb1:int`; `Bb0:int`; `m0:int`] THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x1 == xb * ((Zi * (&2 * Yi)) * lam1) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`x1:int`; `A1:int`; `Bb1:int`; `Cc1:int`; `x0:int`;
                       `m0:int`; `lam1:int`; `xb:int`;
                       `(yD == yP - lc * (xP - xD)) (mod &p_521)`] THEN
    P521_KP_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [P521_KP_SUBST_TAC [`Z2:int`; `E4:int`; `Eb:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`Y2y:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`m0:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`l0:int`; `Cc1:int`; `Bb1:int`; `x0:int`; `m0:int`;
                       `lam1:int`] THEN
    P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`lam2:int`; `x1:int`; `Bb1:int`] THEN
    P521_KP_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A forward step: from T_i (slope la of D + T_i) to T_(i+1) (slope lb of    *)
(* D + T_(i+1)); _p for sigma_i = 1, _m for sigma_i = -1.                    *)
(* ------------------------------------------------------------------------- *)

let p521_kp_tstep_p_hyps, p521_kp_tstep_p_out = p521_kp_chain_hyps p521_kp_tstep_p;;
let p521_kp_tstep_m_hyps, p521_kp_tstep_m_out = p521_kp_chain_hyps p521_kp_tstep_m;;

let P521_KP_SG_TAC =
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `sg:int`));;

let P521_KP_TSTEP_TAC =
  REWRITE_TAC[p521_kp_fwdrep] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Q == yD * (z * lam0) pow 3) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Q:int`; `Qp:int`; `lp:int`] THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(n == --sg * yb * (z * lam0) pow 3) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`n:int`; `A:int`; `lam:int`; `Q:int`; `ya:int`;
                       `(yb == la * (xD - xb) - yD) (mod &p_521)`;
                       `lam0:int`] THEN
    P521_KP_SG_TAC THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(A1 == --sg * (yb - yD) * (z * lam0) pow 3) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`A1:int`; `n:int`; `Q:int`] THEN
    P521_KP_SG_TAC THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bb1 == xD * ((z * lam0) * lam) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`Bb1:int`; `Bb:int`; `m:int`] THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x1 == xc * ((z * lam0) * lam) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`x1:int`; `A1:int`; `Bb1:int`; `Cc:int`; `x:int`;
                       `m:int`; `lam:int`; `xc:int`;
                       `(yb == yD + lb * (xb - xD)) (mod &p_521)`] THEN
    P521_KP_SG_TAC THEN P521_KP_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [P521_KP_SUBST_TAC [`m:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`l:int`; `Cc:int`; `Bb1:int`; `x:int`; `m:int`;
                       `lam:int`] THEN
    P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`lam1:int`; `x1:int`; `Bb1:int`] THEN
    P521_KP_RING_TAC];;

let P521_KP_TSTEP_P_CONG = prove
 (mk_imp(`p521_kp_fwdrep (xD,yD,xa,ya,xb) sg z lam0
            (Qp,mp,np,A,Bb,lp,x,lam) /\ sg = &1 /\
          (ya == yD + la * (xa - xD)) (mod &p_521) /\
          (yb == la * (xD - xb) - yD) (mod &p_521) /\
          (yb == yD + lb * (xb - xD)) (mod &p_521) /\
          (xc == lb pow 2 - xD - xb) (mod &p_521)`,
   mk_imp(p521_kp_tstep_p_hyps,
     mk_comb(`p521_kp_fwdrep (xD,yD,xb,yb,xc) (--sg) (z * lam0) lam`,
             p521_kp_tstep_p_out))),
  P521_KP_TSTEP_TAC);;

let P521_KP_TSTEP_M_CONG = prove
 (mk_imp(`p521_kp_fwdrep (xD,yD,xa,ya,xb) sg z lam0
            (Qp,mp,np,A,Bb,lp,x,lam) /\ sg = -- &1 /\
          (ya == yD + la * (xa - xD)) (mod &p_521) /\
          (yb == la * (xD - xb) - yD) (mod &p_521) /\
          (yb == yD + lb * (xb - xD)) (mod &p_521) /\
          (xc == lb pow 2 - xD - xb) (mod &p_521)`,
   mk_imp(p521_kp_tstep_m_hyps,
     mk_comb(`p521_kp_fwdrep (xD,yD,xb,yb,xc) (--sg) (z * lam0) lam`,
             p521_kp_tstep_m_out))),
  P521_KP_TSTEP_TAC);;

(* The last entry's n (only the step's n, for sigma_i = 1). *)

let p521_kp_tmid_hyps, p521_kp_tmid_out = p521_kp_chain_hyps p521_kp_tmid;;

let P521_KP_TMID_CONG = prove
 (mk_imp(`p521_kp_fwdrep (xD,yD,xa,ya,xb) (&1) z lam0
            (Qp,mp,np,A,Bb,lp,x,lam) /\
          (ya == yD + la * (xa - xD)) (mod &p_521) /\
          (yb == la * (xD - xb) - yD) (mod &p_521)`,
   mk_imp(p521_kp_tmid_hyps,
     p521_kp_mk_cong p521_kp_tmid_out `-- &1 * yb * (z * lam0) pow 3`)),
  REWRITE_TAC[p521_kp_fwdrep] THEN STRIP_TAC THEN STRIP_TAC THEN
  P521_KP_SUBST_TAC [`n:int`; `A:int`; `lam:int`; `Q:int`; `Qp:int`; `lp:int`;
                     `ya:int`; `yb:int`; `lam0:int`] THEN
  P521_KP_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A backward step: (M2p,M3p) for the scale w = v * lam of the entry above,  *)
(* the entry (xi,ni,mi,li) of the point (xq,yq) at the scale v.              *)
(* ------------------------------------------------------------------------- *)

let p521_kp_tback_hyps, p521_kp_tback_out = p521_kp_chain_hyps p521_kp_tback;;

let P521_KP_TBACK_CONG = prove
 (mk_imp(`(M2p * (v * lam) pow 2 == Fz pow 2) (mod &p_521) /\
          (M3p * (v * lam) pow 3 == Fz pow 3) (mod &p_521) /\
          (mi == lam pow 2) (mod &p_521) /\ (li == lam pow 3) (mod &p_521) /\
          (xi == xq * v pow 2) (mod &p_521) /\ (ni == yq * v pow 3) (mod &p_521)`,
   mk_imp(p521_kp_tback_hyps,
     mk_comb(`p521_kp_backrep Fz v xq yq`, p521_kp_tback_out))),
  REWRITE_TAC[p521_kp_backrep] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(M2 * v pow 2 == Fz pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`M2:int`; `mi:int`] THEN
    UNDISCH_TAC `(M2p * (v * lam) pow 2 == Fz pow 2) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(M3 * v pow 3 == Fz pow 3) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`M3:int`; `li:int`] THEN
    UNDISCH_TAC `(M3p * (v * lam) pow 3 == Fz pow 3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [P521_KP_SUBST_TAC [`x1:int`; `xi:int`] THEN
    UNDISCH_TAC `(M2 * v pow 2 == Fz pow 2) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    P521_KP_SUBST_TAC [`n1:int`; `ni:int`; `M3x2:int`] THEN
    UNDISCH_TAC `(M3 * v pow 3 == Fz pow 3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The post-table part: (M2,M3) of entry 0 (z_0 = Zi * 2 Yi) give F0^2 and   *)
(* F0^3; the start state from a looked-up entry representing R.              *)
(* ------------------------------------------------------------------------- *)

let p521_kp_tpost_hyps, p521_kp_tpost_out = p521_kp_chain_hyps p521_kp_tpost;;

let P521_KP_TPOST_CONG = prove
 (mk_imp(`(Z2 * E4 == z0 pow 2) (mod &p_521) /\
          (Zi * Y2y == z0) (mod &p_521) /\
          (M2 * z0 pow 2 == Fz pow 2) (mod &p_521) /\
          (M3 * z0 pow 3 == Fz pow 3) (mod &p_521) /\
          p521_kp_jac R (tx,tn,Fz)`,
   mk_imp(p521_kp_tpost_hyps,
     mk_comb(`p521_kp_postrep Fz R`, p521_kp_tpost_out))),
  REWRITE_TAC[p521_kp_postrep; p521_kp_rep; p521_kp_scales] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(F0sq == Fz pow 2) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`F0sq:int`; `ZE:int`; `Z2 * E4`] THEN
    UNDISCH_TAC `(M2 * z0 pow 2 == Fz pow 2) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(F0cu == Fz pow 3) (mod &p_521)` ASSUME_TAC THENL
   [P521_KP_SUBST_TAC [`F0cu:int`; `ZYc:int`; `ZY:int`; `ZE:int`;
                       `Zi * Y2y`; `Z2 * E4`] THEN
    UNDISCH_TAC `(M3 * z0 pow 3 == Fz pow 3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p521_kp_jac R (tx,tn,Fz)` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P521_KP_JAC_CONG THEN REWRITE_TAC[INT_CONG_REFL] THEN
    REWRITE_TAC[INT_MUL_LID; INT_CONG_REFL];
    P521_KP_SUBST_TAC [`f:int`; `U:int`; `V:int`; `F0sq:int`] THEN
    P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`F2s:int`; `F0sq:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`F4s:int`; `F0sq:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`F4c:int`; `F0cu:int`] THEN P521_KP_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The chain forms.                                                          *)
(* ------------------------------------------------------------------------- *)

let P521_KP_TINIT = prove
 (`!Xi Yi Zi xP yP xD yD xb lt lc.
        (Xi == xP * Zi pow 2) (mod &p_521) /\
        (Yi == yP * Zi pow 3) (mod &p_521) /\
        (lt * (&2 * yP) == &3 * xP pow 2 - &3) (mod &p_521) /\
        (xD == lt pow 2 - &2 * xP) (mod &p_521) /\
        (yD == lt * (xP - xD) - yP) (mod &p_521) /\
        (yP == yD + lc * (xP - xD)) (mod &p_521) /\
        (xb == lc pow 2 - xD - xP) (mod &p_521)
        ==> p521_kp_initrep (xP,yP,xD,yD,xb) Yi Zi (p521_kp_tinit (Xi,Yi,Zi))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tinit P521_KP_TINIT_CONG));;

let P521_KP_TSTEP_P = prove
 (`!xD yD xa ya xb yb xc sg z lam0 la lb s.
        p521_kp_fwdrep (xD,yD,xa,ya,xb) sg z lam0 s /\ sg = &1 /\
        (ya == yD + la * (xa - xD)) (mod &p_521) /\
        (yb == la * (xD - xb) - yD) (mod &p_521) /\
        (yb == yD + lb * (xb - xD)) (mod &p_521) /\
        (xc == lb pow 2 - xD - xb) (mod &p_521)
        ==> p521_kp_fwdrep (xD,yD,xb,yb,xc) (--sg) (z * lam0) (p521_kp_flam s)
              (p521_kp_tstep_p s)`,
  REPLICATE_TAC 12 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; p521_kp_flam] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tstep_p P521_KP_TSTEP_P_CONG));;

let P521_KP_TSTEP_M = prove
 (`!xD yD xa ya xb yb xc sg z lam0 la lb s.
        p521_kp_fwdrep (xD,yD,xa,ya,xb) sg z lam0 s /\ sg = -- &1 /\
        (ya == yD + la * (xa - xD)) (mod &p_521) /\
        (yb == la * (xD - xb) - yD) (mod &p_521) /\
        (yb == yD + lb * (xb - xD)) (mod &p_521) /\
        (xc == lb pow 2 - xD - xb) (mod &p_521)
        ==> p521_kp_fwdrep (xD,yD,xb,yb,xc) (--sg) (z * lam0) (p521_kp_flam s)
              (p521_kp_tstep_m s)`,
  REPLICATE_TAC 12 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; p521_kp_flam] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tstep_m P521_KP_TSTEP_M_CONG));;

let P521_KP_TMID = prove
 (`!xD yD xa ya xb yb z lam0 la s.
        p521_kp_fwdrep (xD,yD,xa,ya,xb) (&1) z lam0 s /\
        (ya == yD + la * (xa - xD)) (mod &p_521) /\
        (yb == la * (xD - xb) - yD) (mod &p_521)
        ==> (p521_kp_tmid s == -- &1 * yb * (z * lam0) pow 3) (mod &p_521)`,
  REPLICATE_TAC 9 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tmid P521_KP_TMID_CONG));;

let P521_KP_TBACK = prove
 (`!M2p M3p xi ni mi li Fz v lam xq yq.
        (M2p * (v * lam) pow 2 == Fz pow 2) (mod &p_521) /\
        (M3p * (v * lam) pow 3 == Fz pow 3) (mod &p_521) /\
        (mi == lam pow 2) (mod &p_521) /\ (li == lam pow 3) (mod &p_521) /\
        (xi == xq * v pow 2) (mod &p_521) /\ (ni == yq * v pow 3) (mod &p_521)
        ==> p521_kp_backrep Fz v xq yq (p521_kp_tback (M2p,M3p) (xi,ni,mi,li))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tback P521_KP_TBACK_CONG));;

let P521_KP_TPOST = prove
 (`!Z2 E4 Y2y Zi M2 M3 tx tn z0 Fz R.
        (Z2 * E4 == z0 pow 2) (mod &p_521) /\
        (Zi * Y2y == z0) (mod &p_521) /\
        (M2 * z0 pow 2 == Fz pow 2) (mod &p_521) /\
        (M3 * z0 pow 3 == Fz pow 3) (mod &p_521) /\
        p521_kp_jac R (tx,tn,Fz)
        ==> p521_kp_postrep Fz R
              (p521_kp_tpost (Z2,E4,Y2y) Zi (M2,M3) (tx,tn))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC (P521_KP_CHAIN_RULE p521_kp_tpost P521_KP_TPOST_CONG));;

(* ========================================================================= *)
(* Part 7: points, multiples, and the table theorems.                        *)
(* ========================================================================= *)

prioritize_int();;

let p521_kp_px = define
 `p521_kp_px (NONE:(int#int)option) = &0 /\
  p521_kp_px (SOME(x:int,y:int)) = x`;;

let p521_kp_py = define
 `p521_kp_py (NONE:(int#int)option) = &0 /\
  p521_kp_py (SOME(x:int,y:int)) = y`;;

let p521_kp_sg = new_definition
 `p521_kp_sg i = if EVEN i then &1 else -- &1:int`;;

let P521_KP_SG_SUC = prove
 (`!i. p521_kp_sg (SUC i) = --(p521_kp_sg i)`,
  GEN_TAC THEN REWRITE_TAC[p521_kp_sg; EVEN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_NEG_NEG]);;

let P521_KP_AFFINE = prove
 (`!R. ~(R = NONE) ==> R = SOME(p521_kp_px R,p521_kp_py R)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              p521_kp_px; p521_kp_py]);;

let P521_KP_REM_ZERO = prove
 (`!x. x rem &p_521 = &0 <=> (x == &0) (mod &p_521)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of a point P <> NONE (of order n_521).                          *)
(* ------------------------------------------------------------------------- *)

let P521_KP_ZPOW_EQ = prove
 (`!P a b. P IN group_carrier p521_group /\ ~(P = NONE)
           ==> (group_zpow p521_group P a = group_zpow p521_group P b <=>
                (a == b) (mod &n_521))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ; P521_GROUP_ELEMENT_ORDER; P521_KP_GROUP_ID]);;

let P521_KP_ZPOW_NONE = prove
 (`!P a. P IN group_carrier p521_group /\ ~(P = NONE)
         ==> (group_zpow p521_group P a = NONE <=> (a == &0) (mod &n_521))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `&0:int`] P521_KP_ZPOW_EQ) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_0; P521_KP_GROUP_ID]);;

let P521_KP_SMALL_CONG_N = prove
 (`!a b. a < n_521 /\ b < n_521 /\ ~(a = b) ==> ~((&a:int == &b) (mod &n_521))`,
  REWRITE_TAC[GSYM num_congruent] THEN MESON_TAC[CONG_IMP_EQ]);;

(* Two affine points with the same x are equal or opposite. *)

let P521_KP_SAME_X = prove
 (`!x y1 y2. SOME(x,y1) IN group_carrier p521_group /\
             SOME(x,y2) IN group_carrier p521_group
             ==> SOME(x,y2) = SOME(x,y1) \/
                 SOME(x,y2) = group_inv p521_group (SOME(x,y1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_KP_NEG; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[P521_KP_CURVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((y2 - y1) * (y2 + y1) == &0) (mod &p_521)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(y1 pow 2 == x pow 3 - &3 * x + &b_521) (mod &p_521)`;
      `(y2 pow 2 == x pow 3 - &3 * x + &b_521) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(y2 - y1 == &0) (mod &p_521)` THENL
   [DISCH_TAC THEN DISJ1_TAC THEN
    MP_TAC(SPECL [`y2:int`; `y1:int`] P521_KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(y2 - y1 == &0) (mod &p_521)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(y2 + y1 == &0) (mod &p_521)` THENL
   [DISCH_TAC THEN DISJ2_TAC THEN
    MP_TAC(SPECL [`y2:int`; `(--y1) rem &p_521`] P521_KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[P521_KP_REM_RANGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `--y1:int` P521_KP_REM_CONG) THEN
    UNDISCH_TAC `(y2 + y1 == &0) (mod &p_521)` THEN CONV_TAC INTEGER_RULE;
    ASM_MESON_TAC[P521_KP_NZ_MUL]]);;

(* The doubling D = 2P. *)

let P521_KP_TANGENT_STEP = prove
 (`!P. P IN group_carrier p521_group /\ ~(P = NONE)
       ==> ?lt. (lt * (&2 * p521_kp_py P) == &3 * p521_kp_px P pow 2 - &3)
                (mod &p_521) /\
                (p521_kp_px (group_zpow p521_group P (&2)) ==
                 lt pow 2 - &2 * p521_kp_px P) (mod &p_521) /\
                (p521_kp_py (group_zpow p521_group P (&2)) ==
                 lt * (p521_kp_px P - p521_kp_px (group_zpow p521_group P (&2))) -
                 p521_kp_py P) (mod &p_521)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_KP_AFFINE) THEN
  SPEC_TAC(`p521_kp_px P`,`x:int`) THEN SPEC_TAC(`p521_kp_py P`,`y:int`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_2] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KP_Y_NZ) THEN
  SUBGOAL_THEN `?l. (l * (&2 * y) == &3 * x pow 2 - &3) (mod &p_521)`
  (X_CHOOSE_TAC `l:int`) THENL
   [MP_TAC(ISPECL [`&2 * y`; `&3 * x pow 2 - &3`; `&p_521`] INT_CONG_SOLVE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC P521_KP_COPRIME THEN
      ASM_SIMP_TAC[P521_KP_NZ_MUL; P521_KP_TWO_NZ];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  EXISTS_TAC `l:int` THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `l:int`] P521_KP_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p521_kp_px; p521_kp_py] THEN
  MP_TAC(ISPEC `l pow 2 - &2 * x` P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `l * (x - (l pow 2 - &2 * x)) - y` P521_KP_REM_CONG) THEN
  UNDISCH_TAC `(l * (&2 * y) == &3 * x pow 2 - &3) (mod &p_521)` THEN
  CONV_TAC INTEGER_RULE);;

(* The addition T_(k+1) = D + T_k, T_k = (2k+1)P, with slope l. *)

let P521_KP_CHORD_STEP = prove
 (`!P k. P IN group_carrier p521_group /\ ~(P = NONE) /\ 2 * k + 3 < n_521
         ==> ~((p521_kp_px (group_zpow p521_group P (&(2 * k + 1))) -
                p521_kp_px (group_zpow p521_group P (&2)) == &0) (mod &p_521)) /\
             ?l. (p521_kp_py (group_zpow p521_group P (&(2 * k + 1))) ==
                  p521_kp_py (group_zpow p521_group P (&2)) +
                  l * (p521_kp_px (group_zpow p521_group P (&(2 * k + 1))) -
                       p521_kp_px (group_zpow p521_group P (&2)))) (mod &p_521) /\
                 (p521_kp_py (group_zpow p521_group P (&(2 * k + 3))) ==
                  l * (p521_kp_px (group_zpow p521_group P (&2)) -
                       p521_kp_px (group_zpow p521_group P (&(2 * k + 3)))) -
                  p521_kp_py (group_zpow p521_group P (&2))) (mod &p_521) /\
                 (p521_kp_px (group_zpow p521_group P (&(2 * k + 3))) ==
                  l pow 2 - p521_kp_px (group_zpow p521_group P (&2)) -
                  p521_kp_px (group_zpow p521_group P (&(2 * k + 1)))) (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow p521_group P (&(2 * k + 3)) =
    group_mul p521_group (group_zpow p521_group P (&2))
                         (group_zpow p521_group P (&(2 * k + 1)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; INT_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_zpow p521_group P (&2) = NONE) /\
    ~(group_zpow p521_group P (&(2 * k + 1)) = NONE) /\
    ~(group_zpow p521_group P (&(2 * k + 1)) = group_zpow p521_group P (&2)) /\
    ~(group_zpow p521_group P (&(2 * k + 1)) =
      group_inv p521_group (group_zpow p521_group P (&2)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; P521_KP_ZPOW_NONE; P521_KP_ZPOW_EQ] THEN
    REWRITE_TAC[INTEGER_RULE
     `(a:int == --b) (mod n) <=> (a + b == &0) (mod n)`] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; ARITH_RULE `2 * k + 1 + 2 = 2 * (k:num) + 3`] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC P521_KP_SMALL_CONG_N THEN
    ASM_CASES_TAC `k = 0` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow p521_group P (&2) IN group_carrier p521_group /\
    group_zpow p521_group P (&(2 * k + 1)) IN group_carrier p521_group`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  SPEC_TAC(`group_zpow p521_group P (&(2 * k + 1))`,`Tq:(int#int)option`) THEN
  SPEC_TAC(`group_zpow p521_group P (&2)`,`Dq:(int#int)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; p521_kp_px; p521_kp_py;
              option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`xD:int`; `yD:int`; `xk:int`; `yk:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(xk:int = xD)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`xD:int`; `yD:int`; `yk:int`] P521_KP_SAME_X) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((xk - xD == &0) (mod &p_521))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INTEGER_RULE
     `(a - b:int == &0) (mod n) <=> (a == b) (mod n)`] THEN
    UNDISCH_TAC `SOME(xD:int,yD:int) IN group_carrier p521_group` THEN
    UNDISCH_TAC `SOME(xk:int,yk:int) IN group_carrier p521_group` THEN
    REWRITE_TAC[P521_KP_CURVE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xk:int`; `xD:int`] P521_KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`xk - xD:int`; `yk - yD:int`; `&p_521`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC P521_KP_COPRIME THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `l:int`)] THEN
  EXISTS_TAC `l:int` THEN
  MP_TAC(SPECL [`xD:int`; `yD:int`; `xk:int`; `yk:int`; `l:int`]
    P521_KP_CHORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((xk - xD) * l == yk - yD) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[p521_kp_px; p521_kp_py] THEN
  MP_TAC(ISPEC `l pow 2 - xD - xk` P521_KP_REM_CONG) THEN
  MP_TAC(ISPEC `l * (xD - (l pow 2 - xD - xk)) - yD` P521_KP_REM_CONG) THEN
  UNDISCH_TAC `((xk - xD) * l == yk - yD) (mod &p_521)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The input in Jacobian form, and the Jacobian form of a result.            *)
(* ------------------------------------------------------------------------- *)

let P521_KP_FIELD = prove
 (`field(integer_mod_ring p_521)`,
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521]);;

let P521_KP_IN_RING = prove
 (`!a. (a rem &p_521) IN ring_carrier(integer_mod_ring p_521)`,
  GEN_TAC THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; P521_KP_P521_NZ] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[p_521] THEN ARITH_TAC);;

let P521_KP_FIELD_DIV = prove
 (`!a b. ~((b == &0) (mod &p_521))
         ==> (ring_div (integer_mod_ring p_521) (a rem &p_521) (b rem &p_521) * b
              == a) (mod &p_521)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring p_521)
     (ring_div (integer_mod_ring p_521) (a rem &p_521) (b rem &p_521))
     (b rem &p_521) = a rem &p_521`
  MP_TAC THENL
   [SUBGOAL_THEN `~(b rem &p_521 = ring_0(integer_mod_ring p_521))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; P521_KP_REM_ZERO]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; P521_KP_IN_RING;
                 FIELD_MUL_LINV; P521_KP_FIELD; RING_MUL_RID];
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ] THEN
    MP_TAC(SPEC `b:int` P521_KP_REM_CONG) THEN CONV_TAC INTEGER_RULE]);;

let P521_KP_FIELD_DIV_EQ = prove
 (`!a b c. ~((b == &0) (mod &p_521)) /\ &0 <= c /\ c < &p_521 /\
           (a == c * b) (mod &p_521)
           ==> ring_div (integer_mod_ring p_521) (a rem &p_521) (b rem &p_521) = c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
  REWRITE_TAC[P521_KP_FIELD; P521_KP_IN_RING] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; P521_KP_REM_ZERO;
                  IN_INTEGER_MOD_RING_CARRIER; P521_KP_P521_NZ; INT_REM_EQ] THEN
  MP_TAC(SPEC `b:int` P521_KP_REM_CONG) THEN
  UNDISCH_TAC `(a == c * b) (mod &p_521)` THEN CONV_TAC INTEGER_RULE);;

let P521_KP_INPUT = prove
 (`!P Xi Yi Zi.
        weierstrass_of_jacobian (integer_mod_ring p_521)
          (Xi rem &p_521,Yi rem &p_521,Zi rem &p_521) = P
        ==> if (Zi == &0) (mod &p_521) then P = NONE
            else ~(P = NONE) /\
                 (Xi == p521_kp_px P * Zi pow 2) (mod &p_521) /\
                 (Yi == p521_kp_py P * Zi pow 3) (mod &p_521)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES;
              P521_KP_REM_ZERO] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; p521_kp_px; p521_kp_py] THEN
  SUBGOAL_THEN `~((Zi rem &p_521 == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_KP_CONG_NZ THEN EXISTS_TAC `Zi:int` THEN
    ASM_REWRITE_TAC[P521_KP_REM_CONG];
    ALL_TAC] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!d z z'. (d * z' == a) (mod n) /\ (z' == z) (mod n)
             ==> (a == d * z) (mod n)`) THENL
   [EXISTS_TAC `(Zi rem &p_521) pow 2`; EXISTS_TAC `(Zi rem &p_521) pow 3`] THEN
  ASM_SIMP_TAC[P521_KP_FIELD_DIV; P521_KP_NZ_POW] THEN
  MATCH_MP_TAC INT_CONG_POW THEN REWRITE_TAC[P521_KP_REM_CONG]);;

(* A point given by a Jacobian-type triple (exact Y = y z^3, not 2 y z^3). *)

let P521_KP_WEIER_OF_JAC = prove
 (`!R X Y Z.
        (if (Z == &0) (mod &p_521) then R = NONE
         else ?x y. R = SOME(x,y) /\ R IN group_carrier p521_group /\
                    (X == x * Z pow 2) (mod &p_521) /\
                    (Y == y * Z pow 3) (mod &p_521))
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
              (X rem &p_521,Y rem &p_521,Z rem &p_521) = R`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES;
              P521_KP_REM_ZERO] THEN
  COND_CASES_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [P521_KP_CURVE]) THEN
  SUBGOAL_THEN `~((Z rem &p_521 == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_KP_CONG_NZ THEN EXISTS_TAC `Z:int` THEN
    ASM_REWRITE_TAC[P521_KP_REM_CONG];
    ALL_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
  MATCH_MP_TAC P521_KP_FIELD_DIV_EQ THEN ASM_SIMP_TAC[P521_KP_NZ_POW] THEN
  MP_TAC(SPEC `Z:int` P521_KP_REM_CONG) THENL
   [UNDISCH_TAC `(X == x * Z pow 2) (mod &p_521)`;
    UNDISCH_TAC `(Y == y * Z pow 3) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* Part 8: the co-Z table, geometric part.                                   *)
(*                                                                           *)
(* For the input point P = SOME(xP,yP) given by (Xi,Yi,Zi) (Xi == xP Zi^2,   *)
(* Yi == yP Zi^3, Zi <> 0): the forward state after step i represents        *)
(* D = 2P, T_i = (2i+1)P and T_(i+1) at the scale z_i; the entries i = 0 .. *)
(* t (t odd) represent sigma_i T_i (p521_kp_entpt) at the common scale       *)
(* F0 = z_t <> 0; the start state and the final scales. For Zi == 0 the      *)
(* scale F0 is 0 and the start state represents NONE.                         *)
(* ========================================================================= *)

prioritize_int();;

let p521_kp_inp = new_definition
 `p521_kp_inp P (Xi:int) (Yi:int) (Zi:int) <=>
    P IN group_carrier p521_group /\ ~(P = NONE) /\
    ~((Zi == &0) (mod &p_521)) /\
    (Xi == p521_kp_px P * Zi pow 2) (mod &p_521) /\
    (Yi == p521_kp_py P * Zi pow 3) (mod &p_521)`;;

let p521_kp_entpt = new_definition
 `p521_kp_entpt P i =
    group_zpow p521_group P (p521_kp_sg i * &(2 * i + 1))`;;

(* ------------------------------------------------------------------------- *)
(* Clauses and projections.                                                  *)
(* ------------------------------------------------------------------------- *)

let P521_KP_LAM_1 = prove
 (`!Xi Yi Zi. p521_kp_lam Xi Yi Zi (SUC 0) =
              SND(FST(SND(p521_kp_tinit (Xi,Yi,Zi))))`,
  REWRITE_TAC[p521_kp_lam] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_KP_LAM_SS = prove
 (`!Xi Yi Zi i. p521_kp_lam Xi Yi Zi (SUC(SUC i)) =
                p521_kp_flam (p521_kp_fwd Xi Yi Zi i)`,
  REWRITE_TAC[p521_kp_lam;
    ARITH_RULE `~(SUC(SUC i) = 0) /\ ~(SUC(SUC i) = 1) /\ SUC(SUC i) - 2 = i`]);;

let P521_KP_Z_SUC = CONJUNCT2 p521_kp_z;;

let P521_KP_FWDREP_PROJ = prove
 (`!xD yD xa ya xb sg z lam0 s.
        p521_kp_fwdrep (xD,yD,xa,ya,xb) sg z lam0 s
        ==> (lam0 == (xa - xD) * z pow 2) (mod &p_521) /\
            (p521_kp_fm s == lam0 pow 2) (mod &p_521) /\
            (p521_kp_fn s == sg * ya * z pow 3) (mod &p_521) /\
            (p521_kp_fl s == lam0 pow 3) (mod &p_521) /\
            (p521_kp_fx s == xb * (z * lam0) pow 2) (mod &p_521) /\
            (p521_kp_flam s == (xb - xD) * (z * lam0) pow 2) (mod &p_521)`,
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_fwdrep; p521_kp_fm; p521_kp_fn;
              p521_kp_fl; p521_kp_fx; p521_kp_flam] THEN
  SIMP_TAC[]);;

let P521_KP_INITREP_PROJ = prove
 (`!xP yP xD yD xb Yi Zi w.
        p521_kp_initrep (xP,yP,xD,yD,xb) Yi Zi w
        ==> (FST(FST(SND w)) == xP * (Zi * (&2 * Yi)) pow 2) (mod &p_521) /\
            p521_kp_fwdrep (xD,yD,xP,yP,xb) (&1) (Zi * (&2 * Yi))
                           (SND(FST(SND w))) (SND(SND w))`,
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_initrep] THEN SIMP_TAC[]);;

let P521_KP_BACKREP_PROJ = prove
 (`!Fz v xq yq w.
        p521_kp_backrep Fz v xq yq w <=>
        (FST(FST w) * v pow 2 == Fz pow 2) (mod &p_521) /\
        (SND(FST w) * v pow 3 == Fz pow 3) (mod &p_521) /\
        (FST(SND w) == xq * Fz pow 2) (mod &p_521) /\
        (SND(SND w) == &2 * yq * Fz pow 3) (mod &p_521)`,
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_backrep]);;

let P521_KP_TBACK_PROJ = prove
 (`!mm e Fz v lam xq yq.
        (FST mm * (v * lam) pow 2 == Fz pow 2) (mod &p_521) /\
        (SND mm * (v * lam) pow 3 == Fz pow 3) (mod &p_521) /\
        (FST(SND(SND e)) == lam pow 2) (mod &p_521) /\
        (SND(SND(SND e)) == lam pow 3) (mod &p_521) /\
        (FST e == xq * v pow 2) (mod &p_521) /\
        (FST(SND e) == yq * v pow 3) (mod &p_521)
        ==> p521_kp_backrep Fz v xq yq (p521_kp_tback mm e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P521_KP_TBACK THEN EXISTS_TAC `lam:int` THEN
  ASM_REWRITE_TAC[]);;

let P521_KP_TPOST_PROJ = prove
 (`!w Zi mm e z0 Fz R.
        (FST w * FST(SND w) == z0 pow 2) (mod &p_521) /\
        (Zi * SND(SND w) == z0) (mod &p_521) /\
        (FST mm * z0 pow 2 == Fz pow 2) (mod &p_521) /\
        (SND mm * z0 pow 3 == Fz pow 3) (mod &p_521) /\
        p521_kp_jac R (FST e,SND e,Fz)
        ==> p521_kp_postrep Fz R (p521_kp_tpost w Zi mm e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P521_KP_TPOST THEN EXISTS_TAC `z0:int` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scales of the init hold for any input.                                *)
(* ------------------------------------------------------------------------- *)

let p521_kp_tscales = new_definition
 `p521_kp_tscales (Yi:int) (Zi:int)
                  ((Z2:int,E4:int,Y2y:int),(x0:int,lam1:int),
                   (s:int#int#int#int#int#int#int#int)) <=>
    (Z2 * E4 == (Zi * (&2 * Yi)) pow 2) (mod &p_521) /\
    (Zi * Y2y == Zi * (&2 * Yi)) (mod &p_521)`;;

let P521_KP_TSCALES_CONG = prove
 (mk_imp(`T`,
   mk_imp(p521_kp_tinit_hyps,
     mk_comb(`p521_kp_tscales Yi Zi`, p521_kp_tinit_out))),
  REWRITE_TAC[p521_kp_tscales] THEN STRIP_TAC THEN CONJ_TAC THENL
   [P521_KP_SUBST_TAC [`Z2:int`; `E4:int`; `Eb:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`Y2y:int`] THEN P521_KP_RING_TAC]);;

let P521_KP_TSCALES = prove
 (`!Xi Yi Zi.
        (FST(FST(p521_kp_tinit (Xi,Yi,Zi))) *
         FST(SND(FST(p521_kp_tinit (Xi,Yi,Zi)))) ==
         (Zi * (&2 * Yi)) pow 2) (mod &p_521) /\
        (Zi * SND(SND(FST(p521_kp_tinit (Xi,Yi,Zi)))) == Zi * (&2 * Yi))
        (mod &p_521)`,
  REPEAT GEN_TAC THEN
  MP_TAC(MP (P521_KP_CHAIN_RULE p521_kp_tinit P521_KP_TSCALES_CONG) TRUTH) THEN
  SPEC_TAC(`p521_kp_tinit (Xi,Yi,Zi)`,
   `w:(int#int#int)#(int#int)#(int#int#int#int#int#int#int#int)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_tscales]);;

(* ------------------------------------------------------------------------- *)
(* Points: the input P = SOME(px P, py P), py P <> 0, the signed entries.    *)
(* ------------------------------------------------------------------------- *)

let P521_KP_PY_NZ = prove
 (`!P. P IN group_carrier p521_group /\ ~(P = NONE)
       ==> ~((p521_kp_py P == &0) (mod &p_521))`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              p521_kp_py] THEN
  REWRITE_TAC[P521_KP_Y_NZ]);;

let P521_KP_SIGNED_PT = prove
 (`!Q b. Q IN group_carrier p521_group /\ ~(Q = NONE)
         ==> ?y. (if b then group_inv p521_group Q else Q) =
                 SOME(p521_kp_px Q,y) /\
                 (y == (if b then -- &1 else &1) * p521_kp_py Q) (mod &p_521)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              p521_kp_px; p521_kp_py] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `b:bool`] THEN DISCH_TAC THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[P521_KP_NEG; option_INJ; PAIR_EQ] THENL
   [EXISTS_TAC `(--y) rem &p_521` THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `--y:int` P521_KP_REM_CONG) THEN CONV_TAC INTEGER_RULE;
    EXISTS_TAC `y:int` THEN REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]);;

let P521_KP_TI_NONE = prove
 (`!P i. P IN group_carrier p521_group /\ ~(P = NONE) /\ 2 * i + 1 < n_521
         ==> ~(group_zpow p521_group P (&(2 * i + 1)) = NONE)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `&(2 * i + 1):int`] P521_KP_ZPOW_NONE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC P521_KP_SMALL_CONG_N THEN ASM_ARITH_TAC);;

let P521_KP_ENTPT_ALT = prove
 (`!P i. P IN group_carrier p521_group
         ==> p521_kp_entpt P i =
             if ODD i then group_inv p521_group
                             (group_zpow p521_group P (&(2 * i + 1)))
             else group_zpow p521_group P (&(2 * i + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_entpt; p521_kp_sg] THEN
  ASM_CASES_TAC `EVEN i` THEN
  ASM_SIMP_TAC[GSYM NOT_EVEN; INT_MUL_LID; INT_MUL_LNEG; GROUP_ZPOW_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The init and the forward states.                                          *)
(* ------------------------------------------------------------------------- *)

let P521_KP_TINIT_GEOM = prove
 (`!P Xi Yi Zi.
        p521_kp_inp P Xi Yi Zi
        ==> p521_kp_initrep
             (p521_kp_px P,p521_kp_py P,
              p521_kp_px (group_zpow p521_group P (&2)),
              p521_kp_py (group_zpow p521_group P (&2)),
              p521_kp_px (group_zpow p521_group P (&3)))
             Yi Zi (p521_kp_tinit (Xi,Yi,Zi))`,
  REWRITE_TAC[p521_kp_inp] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `P:(int#int)option` P521_KP_TANGENT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lt:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `0`] P521_KP_CHORD_STEP) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
  ANTS_TAC THENL [REWRITE_TAC[n_521] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `lc:int` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC P521_KP_TINIT THEN
  MAP_EVERY EXISTS_TAC [`lt:int`; `lc:int`] THEN ASM_REWRITE_TAC[]);;

let P521_KP_FWD = prove
 (`!P Xi Yi Zi i.
        p521_kp_inp P Xi Yi Zi /\ 2 * i + 3 < n_521
        ==> p521_kp_fwdrep
              (p521_kp_px (group_zpow p521_group P (&2)),
               p521_kp_py (group_zpow p521_group P (&2)),
               p521_kp_px (group_zpow p521_group P (&(2 * i + 1))),
               p521_kp_py (group_zpow p521_group P (&(2 * i + 1))),
               p521_kp_px (group_zpow p521_group P (&(2 * i + 3))))
              (p521_kp_sg i) (p521_kp_z Xi Yi Zi i)
              (p521_kp_lam Xi Yi Zi (SUC i)) (p521_kp_fwd Xi Yi Zi i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[p521_kp_fwd; p521_kp_sg; EVEN; p521_kp_z; P521_KP_LAM_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
    MP_TAC(SPEC_ALL P521_KP_TINIT_GEOM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P521_KP_INITREP_PROJ) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `i:num`] P521_KP_CHORD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `la:int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `SUC i`] P521_KP_CHORD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC i + 1 = 2 * i + 3 /\ 2 * SUC i + 3 = 2 * i + 5`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `lb:int` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[p521_kp_fwd; P521_KP_Z_SUC; P521_KP_LAM_SS; P521_KP_SG_SUC;
    ARITH_RULE `2 * SUC i + 1 = 2 * i + 3 /\ 2 * SUC i + 3 = 2 * i + 5`] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC P521_KP_TSTEP_P; MATCH_MP_TAC P521_KP_TSTEP_M] THEN
  MAP_EVERY EXISTS_TAC
   [`p521_kp_px (group_zpow p521_group P (&(2 * i + 1)))`;
    `p521_kp_py (group_zpow p521_group P (&(2 * i + 1)))`;
    `la:int`; `lb:int`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p521_kp_sg] THEN ASM_REWRITE_TAC[]);;

let P521_KP_FWD_PROJ = prove
 (`!P Xi Yi Zi i.
        p521_kp_inp P Xi Yi Zi /\ 2 * i + 3 < n_521
        ==> (p521_kp_lam Xi Yi Zi (SUC i) ==
             (p521_kp_px (group_zpow p521_group P (&(2 * i + 1))) -
              p521_kp_px (group_zpow p521_group P (&2))) *
             p521_kp_z Xi Yi Zi i pow 2) (mod &p_521) /\
            (p521_kp_fm (p521_kp_fwd Xi Yi Zi i) ==
             p521_kp_lam Xi Yi Zi (SUC i) pow 2) (mod &p_521) /\
            (p521_kp_fn (p521_kp_fwd Xi Yi Zi i) ==
             p521_kp_sg i *
             p521_kp_py (group_zpow p521_group P (&(2 * i + 1))) *
             p521_kp_z Xi Yi Zi i pow 3) (mod &p_521) /\
            (p521_kp_fl (p521_kp_fwd Xi Yi Zi i) ==
             p521_kp_lam Xi Yi Zi (SUC i) pow 3) (mod &p_521) /\
            (p521_kp_fx (p521_kp_fwd Xi Yi Zi i) ==
             p521_kp_px (group_zpow p521_group P (&(2 * SUC i + 1))) *
             p521_kp_z Xi Yi Zi (SUC i) pow 2) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_KP_FWDREP_PROJ o MATCH_MP P521_KP_FWD) THEN
  REWRITE_TAC[P521_KP_Z_SUC; ARITH_RULE `2 * SUC i + 1 = 2 * i + 3`] THEN
  SIMP_TAC[]);;

(* The scales z_i are nonzero (Zi <> 0, the x of T_i differs from that of D). *)

let P521_KP_Z_NZ = prove
 (`!P Xi Yi Zi i.
        p521_kp_inp P Xi Yi Zi /\ 2 * i + 1 < n_521
        ==> ~((p521_kp_z Xi Yi Zi i == &0) (mod &p_521))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[p521_kp_z] THEN
    MATCH_MP_TAC P521_KP_CONG_NZ THEN
    EXISTS_TAC `&2 * p521_kp_py P * Zi pow 4` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(Yi == p521_kp_py P * Zi pow 3) (mod &p_521)` THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC P521_KP_NZ_MUL THEN REWRITE_TAC[P521_KP_TWO_NZ] THEN
      MATCH_MP_TAC P521_KP_NZ_MUL THEN ASM_SIMP_TAC[P521_KP_NZ_POW; P521_KP_PY_NZ]];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[P521_KP_Z_SUC] THEN MATCH_MP_TAC P521_KP_NZ_MUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `i:num`]
    P521_KP_FWD_PROJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC P521_KP_CONG_NZ THEN
  EXISTS_TAC `(p521_kp_px (group_zpow p521_group P (&(2 * i + 1))) -
               p521_kp_px (group_zpow p521_group P (&2))) *
              p521_kp_z Xi Yi Zi i pow 2` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC P521_KP_NZ_MUL THEN
  ASM_SIMP_TAC[P521_KP_NZ_POW] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `i:num`] P521_KP_CHORD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]]);;

let P521_KP_Z_ZERO = prove
 (`!Xi Yi Zi i. (Zi == &0) (mod &p_521)
                ==> (p521_kp_z Xi Yi Zi i == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[p521_kp_z] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The entries before the rescaling.                                         *)
(* ------------------------------------------------------------------------- *)

let P521_KP_PRE = prove
 (`!P Xi Yi Zi t i.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521 /\ i <= t
        ==> (FST(p521_kp_pre t Xi Yi Zi i) ==
             p521_kp_px (group_zpow p521_group P (&(2 * i + 1))) *
             p521_kp_z Xi Yi Zi i pow 2) (mod &p_521) /\
            (FST(SND(p521_kp_pre t Xi Yi Zi i)) ==
             p521_kp_sg i *
             p521_kp_py (group_zpow p521_group P (&(2 * i + 1))) *
             p521_kp_z Xi Yi Zi i pow 3) (mod &p_521) /\
            (FST(SND(SND(p521_kp_pre t Xi Yi Zi i))) ==
             (if i < t then p521_kp_lam Xi Yi Zi (SUC i) else &1) pow 2)
            (mod &p_521) /\
            (SND(SND(SND(p521_kp_pre t Xi Yi Zi i))) ==
             (if i < t then p521_kp_lam Xi Yi Zi (SUC i) else &1) pow 3)
            (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  SUBGOAL_THEN `~(t = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD t` THEN ASM_REWRITE_TAC[ODD];
    ALL_TAC] THEN
  REWRITE_TAC[p521_kp_pre] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `i:num` num_CASES) THENL
   [ASM_REWRITE_TAC[ARITH_RULE `0 < t <=> ~(t:num = 0)`] THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `0`]
      P521_KP_FWD_PROJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC_ALL P521_KP_TINIT_GEOM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP P521_KP_INITREP_PROJ) THEN
    REWRITE_TAC[p521_kp_z; p521_kp_sg; EVEN] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[GROUP_ZPOW_1];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_SUC; ARITH_RULE `SUC k - 1 = k`] THEN
  ASM_CASES_TAC `SUC k < t` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `k:num`]
      P521_KP_FWD_PROJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `SUC k`]
      P521_KP_FWD_PROJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = SUC k` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC k - 1 = k`] THEN
  SUBGOAL_THEN `EVEN k` ASSUME_TAC THENL
   [UNDISCH_TAC `ODD(SUC k)` THEN REWRITE_TAC[ODD; NOT_ODD]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `k:num`]
    P521_KP_FWD_PROJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
  REWRITE_TAC[INT_POW_ONE; INT_CONG_REFL] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `k:num`] P521_KP_CHORD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `la:int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `k:num`]
    P521_KP_FWD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p521_kp_sg] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`p521_kp_px (group_zpow p521_group P (&2))`;
    `p521_kp_py (group_zpow p521_group P (&2))`;
    `p521_kp_px (group_zpow p521_group P (&(2 * k + 1)))`;
    `p521_kp_py (group_zpow p521_group P (&(2 * k + 1)))`;
    `p521_kp_px (group_zpow p521_group P (&(2 * k + 3)))`;
    `p521_kp_py (group_zpow p521_group P (&(2 * k + 3)))`;
    `p521_kp_z Xi Yi Zi k`; `p521_kp_lam Xi Yi Zi (SUC k)`; `la:int`;
    `p521_kp_fwd Xi Yi Zi k`] P521_KP_TMID) THEN
  ASM_REWRITE_TAC[P521_KP_Z_SUC; EVEN; ARITH_RULE `2 * SUC k + 1 = 2 * k + 3`]);;

(* ------------------------------------------------------------------------- *)
(* The backward pass and the entries.                                        *)
(* ------------------------------------------------------------------------- *)

let P521_KP_BWD = prove
 (`!P Xi Yi Zi t j.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521 /\ j <= t
        ==> p521_kp_backrep (p521_kp_z Xi Yi Zi t) (p521_kp_z Xi Yi Zi (t - j))
              (p521_kp_px (group_zpow p521_group P (&(2 * (t - j) + 1))))
              (p521_kp_sg (t - j) *
               p521_kp_py (group_zpow p521_group P (&(2 * (t - j) + 1))))
              (p521_kp_tback (p521_kp_bwd t Xi Yi Zi j)
                             (p521_kp_pre t Xi Yi Zi (t - j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; p521_kp_bwd] THEN
    MATCH_MP_TAC P521_KP_TBACK_PROJ THEN EXISTS_TAC `&1:int` THEN
    REWRITE_TAC[INT_MUL_RID; INT_MUL_LID; INT_POW_ONE; INT_CONG_REFL] THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`;
                  `t:num`] P521_KP_PRE) THEN
    ASM_REWRITE_TAC[LE_REFL; LT_REFL; INT_POW_ONE] THEN
    REWRITE_TAC[INT_MUL_ASSOC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `i = t - SUC j` THEN
  SUBGOAL_THEN `t - j = SUC i /\ i < t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[p521_kp_bwd] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [P521_KP_BACKREP_PROJ]) THEN
  MATCH_MP_TAC P521_KP_TBACK_PROJ THEN
  EXISTS_TAC `p521_kp_lam Xi Yi Zi (SUC i)` THEN
  REWRITE_TAC[GSYM P521_KP_Z_SUC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`;
                `i:num`] P521_KP_PRE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_MUL_ASSOC] THEN SIMP_TAC[]);;

let P521_KP_BWD_END = prove
 (`!P Xi Yi Zi t.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521
        ==> (FST(p521_kp_bwd t Xi Yi Zi (SUC t)) * (Zi * (&2 * Yi)) pow 2 ==
             p521_kp_z Xi Yi Zi t pow 2) (mod &p_521) /\
            (SND(p521_kp_bwd t Xi Yi Zi (SUC t)) * (Zi * (&2 * Yi)) pow 3 ==
             p521_kp_z Xi Yi Zi t pow 3) (mod &p_521)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`;
                `t:num`] P521_KP_BWD) THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; P521_KP_BACKREP_PROJ] THEN
  REWRITE_TAC[p521_kp_bwd; p521_kp_z; SUB_REFL] THEN SIMP_TAC[]);;

let P521_KP_ENT = prove
 (`!P Xi Yi Zi t i.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521 /\ i <= t
        ==> p521_kp_jac (p521_kp_entpt P i)
              (FST(p521_kp_ent t Xi Yi Zi i),SND(p521_kp_ent t Xi Yi Zi i),
               p521_kp_z Xi Yi Zi t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`;
                `t - i:num`] P521_KP_BWD) THEN
  ASM_SIMP_TAC[ARITH_RULE `i:num <= t ==> t - (t - i) = i`; ARITH_RULE `t - i:num <= t`;
               P521_KP_BACKREP_PROJ] THEN
  REWRITE_TAC[GSYM p521_kp_ent] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 * i + 1 < n_521` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p521_kp_jac] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`]
    P521_KP_Z_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[P521_KP_ENTPT_ALT] THEN
  MP_TAC(ISPECL [`group_zpow p521_group P (&(2 * i + 1))`; `ODD i`]
    P521_KP_SIGNED_PT) THEN
  ASM_SIMP_TAC[GROUP_ZPOW; P521_KP_TI_NONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(if ODD i then group_inv p521_group (group_zpow p521_group P (&(2 * i + 1)))
     else group_zpow p521_group P (&(2 * i + 1))) IN group_carrier p521_group`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`p521_kp_px (group_zpow p521_group P (&(2 * i + 1)))`; `y:int`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(SND(p521_kp_ent t Xi Yi Zi i) ==
     &2 * (p521_kp_sg i *
           p521_kp_py (group_zpow p521_group P (&(2 * i + 1)))) *
     p521_kp_z Xi Yi Zi t pow 3) (mod &p_521)` THEN
  UNDISCH_TAC
   `(y == (if ODD i then -- &1 else &1) *
          p521_kp_py (group_zpow p521_group P (&(2 * i + 1)))) (mod &p_521)` THEN
  REWRITE_TAC[p521_kp_sg] THEN ASM_CASES_TAC `EVEN i` THEN
  ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN CONV_TAC INTEGER_RULE);;

(* The lookup: the entry, or its negative. *)

let P521_KP_LOOK_JAC = prove
 (`!R X N Fz b.
        p521_kp_jac R (X,N,Fz)
        ==> p521_kp_jac (if b then group_inv p521_group R else R)
                        (X,(if b then (--N) rem &p_521 else N),Fz)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[p521_kp_jac] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[P521_KP_INV_NONE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_inv p521_group R IN group_carrier p521_group` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[P521_KP_NEG] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `(--y) rem &p_521`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--N:int` P521_KP_REM_CONG) THEN
  MP_TAC(SPEC `--y:int` P521_KP_REM_CONG) THEN
  UNDISCH_TAC `(N == &2 * y * Fz pow 3) (mod &p_521)` THEN
  CONV_TAC INTEGER_RULE);;

let P521_KP_LOOK = prove
 (`!P Xi Yi Zi t i b.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521 /\ i <= t
        ==> p521_kp_jac
              (if b then group_inv p521_group (p521_kp_entpt P i)
               else p521_kp_entpt P i)
              (FST(p521_kp_look t Xi Yi Zi i b),
               SND(p521_kp_look t Xi Yi Zi i b),
               p521_kp_z Xi Yi Zi t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_look] THEN
  MATCH_MP_TAC P521_KP_LOOK_JAC THEN MATCH_MP_TAC P521_KP_ENT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The start state and the final scales.                                     *)
(* ------------------------------------------------------------------------- *)

let P521_KP_START = prove
 (`!P Xi Yi Zi t e R.
        p521_kp_inp P Xi Yi Zi /\ ODD t /\ 2 * t + 1 < n_521 /\
        p521_kp_jac R (FST e,SND e,p521_kp_z Xi Yi Zi t)
        ==> p521_kp_postrep (p521_kp_z Xi Yi Zi t) R
                            (p521_kp_start t Xi Yi Zi e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `t:num`]
    P521_KP_BWD_END) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`] P521_KP_TSCALES) THEN
  STRIP_TAC THEN REWRITE_TAC[p521_kp_start] THEN
  MATCH_MP_TAC P521_KP_TPOST_PROJ THEN EXISTS_TAC `Zi * (&2 * Yi)` THEN
  ASM_REWRITE_TAC[]);;

let P521_KP_START0 = prove
 (`!Xi Yi Zi t e.
        (Zi == &0) (mod &p_521)
        ==> (p521_kp_z Xi Yi Zi t == &0) (mod &p_521) /\
            p521_kp_postrep (p521_kp_z Xi Yi Zi t) NONE
                            (p521_kp_start t Xi Yi Zi e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `t:num`] P521_KP_Z_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`] P521_KP_TSCALES) THEN
  STRIP_TAC THEN REWRITE_TAC[p521_kp_start] THEN
  MATCH_MP_TAC P521_KP_TPOST_PROJ THEN EXISTS_TAC `Zi * (&2 * Yi)` THEN
  ASM_REWRITE_TAC[P521_KP_JAC_NONE] THEN
  CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(Zi == &0) (mod &p_521)`; `(p521_kp_z Xi Yi Zi t == &0) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* Part 9: the CT recoding.                                                  *)
(*                                                                           *)
(* K = p521_kp_K s (odd, 1 <= K <= n), K' = K DIV 2. The window values      *)
(* a_w = 2 (K' DIV 2^(6w)) + 1 (a_0 = K) and the digits d_w = 2 e_w - 63    *)
(* (e_w = p521_kp_e s w, the 6-bit window of K' + 2^521 that the code       *)
(* reads) satisfy a_w = 64 a_(w+1) + d_w (w <= 85) and a_86 = d_86, so      *)
(* K = sum_w d_w 2^(6w) with d_w odd, |d_w| <= 63 and d_86 > 0.            *)
(*                                                                           *)
(* Window u (0 .. 86, the top digit first): the looked-up entry represents  *)
(* p521_kp_dig s u times P (d_86 for u = 0, then (-1)^(u-1) d_(86-u)); the  *)
(* state after window u represents p521_kp_c s u = (-1)^u a_(86-u) times P; *)
(* c_0 = dig_0 and c_(u+1) = -(64 c_u + dig_(u+1)). The additions are not  *)
(* exceptional: 64 c_u <> 0 and 64 c_u <> dig_(u+1) (mod n) for u <= 85.    *)
(* ========================================================================= *)

prioritize_num();;

let p521_kp_a = new_definition
 `p521_kp_a s w = 2 * (p521_kp_K s DIV 2 DIV 2 EXP (6 * w)) + 1`;;

let p521_kp_d = new_definition
 `p521_kp_d s w:int = &2 * &(p521_kp_e s w) - &63`;;

let p521_kp_dig = new_definition
 `p521_kp_dig s u:int =
    if u = 0 then p521_kp_d s 86
    else if EVEN u then --(p521_kp_d s (86 - u)) else p521_kp_d s (86 - u)`;;

let p521_kp_c = new_definition
 `p521_kp_c s u:int =
    if EVEN u then &(p521_kp_a s (86 - u)) else --(&(p521_kp_a s (86 - u)))`;;

(* ------------------------------------------------------------------------- *)
(* The group order and K.                                                    *)
(* ------------------------------------------------------------------------- *)

let P521_KP_N_ODD = prove
 (`ODD n_521`,
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_KP_N_BOUNDS = prove
 (`2 EXP 520 < n_521 /\ n_521 < 2 EXP 521 /\
   n_521 = 128 * 53631231719770388398296099992823384509917463282369573510894245774887056120294182767539513643228259355726281221651275946202068504784690471409162569474273480 + 9`,
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_KP_K_RANGE = prove
 (`!s. ODD(p521_kp_K s) /\ 1 <= p521_kp_K s /\ p521_kp_K s <= n_521`,
  GEN_TAC THEN REWRITE_TAC[p521_kp_K; p521_kp_flip] THEN
  SUBGOAL_THEN `s MOD n_521 < n_521` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[ODD_SUB; P521_KP_N_ODD] THEN
    ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
    SUBGOAL_THEN `~(s MOD n_521 = 0)` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~EVEN(s MOD n_521)` THEN
      ASM_REWRITE_TAC[EVEN];
      ASM_ARITH_TAC]]);;

let P521_KP_KP_BOUND = prove
 (`!s. p521_kp_K s DIV 2 < 2 EXP 520`,
  GEN_TAC THEN MP_TAC(SPEC `s:num` P521_KP_K_RANGE) THEN
  MP_TAC P521_KP_N_BOUNDS THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The recurrence.                                                           *)
(* ------------------------------------------------------------------------- *)

let P521_KP_E_LOW = prove
 (`!s w. w <= 85
         ==> p521_kp_e s w = (p521_kp_K s DIV 2 DIV 2 EXP (6 * w)) MOD 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_e] THEN
  SUBGOAL_THEN `2 EXP 521 = 2 EXP (6 * w) * 64 * 2 EXP (515 - 6 * w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 6`); GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; MOD_MULT_ADD]);;

let P521_KP_A_STEP = prove
 (`!s w. w <= 85
         ==> &(p521_kp_a s w):int =
             &64 * &(p521_kp_a s (w + 1)) + p521_kp_d s w`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p521_kp_a; p521_kp_d; P521_KP_E_LOW] THEN
  REWRITE_TAC[ARITH_RULE `6 * (w + 1) = 6 * w + 6`; EXP_ADD; GSYM DIV_DIV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`p521_kp_K s DIV 2 DIV 2 EXP (6 * w)`,`q:num`) THEN GEN_TAC THEN
  MATCH_MP_TAC(INT_ARITH `a + &63:int = b + &2 * c ==> a = b + &2 * c - &63`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ARITH_TAC);;

let P521_KP_A_TOP = prove
 (`!s. &(p521_kp_a s 86):int = p521_kp_d s 86`,
  GEN_TAC THEN REWRITE_TAC[p521_kp_a; p521_kp_d; p521_kp_e] THEN
  SUBGOAL_THEN `2 EXP 521 = 2 EXP (6 * 86) * 32` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `p521_kp_K s DIV 2 DIV 2 EXP (6 * 86) < 32` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPEC `s:num` P521_KP_KP_BOUND) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p521_kp_K s DIV 2 DIV 2 EXP (6 * 86) + 32) MOD 64 =
    p521_kp_K s DIV 2 DIV 2 EXP (6 * 86) + 32`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

let P521_KP_A_0 = prove
 (`!s. p521_kp_a s 0 = p521_kp_K s`,
  GEN_TAC THEN REWRITE_TAC[p521_kp_a; MULT_CLAUSES; EXP; DIV_1] THEN
  MP_TAC(SPEC `s:num` P521_KP_K_RANGE) THEN REWRITE_TAC[ODD_MOD] THEN
  ARITH_TAC);;

(* K is the sum of the digits. *)

let P521_KP_DIGIT_SUM = prove
 (`!s. isum (0..86) (\w. p521_kp_d s w * &2 pow (6 * w)) = &(p521_kp_K s)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!m. m <= 85
        ==> &(p521_kp_K s):int =
            isum (0..m) (\w. p521_kp_d s w * &2 pow (6 * w)) +
            &2 pow (6 * (m + 1)) * &(p521_kp_a s (m + 1))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; GSYM P521_KP_A_0] THEN
      MP_TAC(SPECL [`s:num`; `0`] P521_KP_A_STEP) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN REWRITE_TAC[ADD1] THEN
      MP_TAC(SPECL [`s:num`; `m + 1`] P521_KP_A_STEP) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ARITH_RULE `6 * ((m + 1) + 1) = 6 * (m + 1) + 6`;
                  INT_POW_ADD] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `85`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[P521_KP_A_TOP] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
     [ARITH_RULE `86 = SUC 85`] THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bounds.                                                                   *)
(* ------------------------------------------------------------------------- *)

let P521_KP_E_RANGE = prove
 (`!s w. p521_kp_e s w < 64`,
  REWRITE_TAC[p521_kp_e; MOD_LT_EQ; ARITH_EQ]);;

let P521_KP_A_POS = prove
 (`!s w. 1 <= p521_kp_a s w`,
  REWRITE_TAC[p521_kp_a] THEN ARITH_TAC);;

let P521_KP_A_BOUND = prove
 (`!s w. (1 <= w ==> p521_kp_a s w <= 2 EXP 516) /\
         (2 <= w ==> p521_kp_a s w <= 2 EXP 510)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_kp_a] THEN CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `p521_kp_K s DIV 2 DIV 2 EXP (6 * w) <= p521_kp_K s DIV 2 DIV 2 EXP 6`
    MP_TAC THENL
     [MATCH_MP_TAC DIV_MONO2 THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ; LE_EXP] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p521_kp_K s DIV 2 DIV 2 EXP 6 < 2 EXP 514` MP_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      MP_TAC(SPEC `s:num` P521_KP_KP_BOUND) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      ALL_TAC];
    SUBGOAL_THEN
     `p521_kp_K s DIV 2 DIV 2 EXP (6 * w) <= p521_kp_K s DIV 2 DIV 2 EXP 12`
    MP_TAC THENL
     [MATCH_MP_TAC DIV_MONO2 THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ; LE_EXP] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p521_kp_K s DIV 2 DIV 2 EXP 12 < 2 EXP 508` MP_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      MP_TAC(SPEC `s:num` P521_KP_KP_BOUND) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      ALL_TAC]] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The looked-up entries: sign and index as the code computes them.          *)
(* ------------------------------------------------------------------------- *)

let P521_KP_RED_CONV =
  TOP_DEPTH_CONV
   (NUM_RED_CONV ORELSEC INT_RED_CONV ORELSEC
    GEN_REWRITE_CONV I [COND_CLAUSES; EQ_CLAUSES; NOT_CLAUSES; AND_CLAUSES;
                        REFL_CLAUSE]);;

let P521_KP_SIGN_TABLE = prove
 (`!b e. e < 64
         ==> (if ((e < 32 <=> ODD(if 32 <= e then e - 32 else 31 - e)) <=> b)
              then -- &1 else &1) *
             (if EVEN(if 32 <= e then e - 32 else 31 - e) then &1 else -- &1) *
             &(2 * (if 32 <= e then e - 32 else 31 - e) + 1):int =
             (if b then --(&2 * &e - &63) else &2 * &e - &63)`,
  REWRITE_TAC[FORALL_BOOL_THM] THEN CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC P521_KP_RED_CONV);;

let P521_KP_IDX_RANGE = prove
 (`!s u. p521_kp_idx s u < 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_kp_idx] THEN
  MP_TAC(SPECL [`s:num`; `86 - u`] P521_KP_E_RANGE) THEN ARITH_TAC);;

let P521_KP_DIG_ALT = prove
 (`!s u. u <= 86
         ==> p521_kp_dig s u =
             if 2 <= u /\ EVEN u then --(p521_kp_d s (86 - u))
             else p521_kp_d s (86 - u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_dig] THEN
  ASM_CASES_TAC `u = 0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC P521_KP_RED_CONV; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `u = 1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC P521_KP_RED_CONV;
    ASM_SIMP_TAC[ARITH_RULE `~(u = 0) /\ ~(u = 1) ==> 2 <= u`]]);;

let P521_KP_LOOKSIGN = prove
 (`!s u. u <= 86
         ==> (if p521_kp_neg s u then -- &1 else &1) *
             p521_kp_sg (p521_kp_idx s u) * &(2 * p521_kp_idx s u + 1) =
             p521_kp_dig s u`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_KP_DIG_ALT] THEN
  REWRITE_TAC[p521_kp_neg; p521_kp_idx; p521_kp_sg; p521_kp_d] THEN
  MATCH_MP_TAC P521_KP_SIGN_TABLE THEN REWRITE_TAC[P521_KP_E_RANGE]);;

(* ------------------------------------------------------------------------- *)
(* The window values.                                                        *)
(* ------------------------------------------------------------------------- *)

let P521_KP_C_0 = prove
 (`!s. p521_kp_c s 0 = p521_kp_dig s 0`,
  REWRITE_TAC[p521_kp_c; p521_kp_dig; EVEN; SUB_0; P521_KP_A_TOP]);;

let P521_KP_C_SUC = prove
 (`!s u. u <= 85
         ==> p521_kp_c s (SUC u) =
             --(&64 * p521_kp_c s u + p521_kp_dig s (SUC u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_kp_c; p521_kp_dig; NOT_SUC; EVEN] THEN
  SUBGOAL_THEN `86 - SUC u = 85 - u /\ 86 - u = (85 - u) + 1`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`s:num`; `85 - u`] P521_KP_A_STEP) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `EVEN u` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P521_KP_C_86 = prove
 (`!s. p521_kp_c s 86 = &(p521_kp_K s)`,
  REWRITE_TAC[p521_kp_c; P521_KP_A_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[P521_KP_A_0]);;

(* ------------------------------------------------------------------------- *)
(* No exceptional addition.                                                  *)
(* ------------------------------------------------------------------------- *)

let P521_KP_COPRIME_64 = prove
 (`coprime(&64:int,&n_521)`,
  REWRITE_TAC[GSYM num_coprime; GSYM(NUM_REDUCE_CONV `2 EXP 6`);
              COPRIME_LEXP; COPRIME_2; P521_KP_N_ODD]);;

let P521_KP_CONG64_0 = prove
 (`!x. (&64 * x == &0) (mod &n_521) <=> (x == &0) (mod &n_521)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`&64:int`; `&n_521:int`; `x:int`; `&0:int`]
    INT_CONG_MUL_LCANCEL_EQ) THEN
  REWRITE_TAC[P521_KP_COPRIME_64; INT_MUL_RZERO]);;

let P521_KP_NOEXC_NONE = prove
 (`!s u. u <= 85 ==> ~((&64 * p521_kp_c s u == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[P521_KP_CONG64_0; p521_kp_c] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[INTEGER_RULE `(--x:int == &0) (mod n) <=> (x == &0) (mod n)`] THEN
  MATCH_MP_TAC P521_KP_SMALL_CONG_N THEN
  MP_TAC(SPECL [`s:num`; `86 - u`] P521_KP_A_POS) THEN
  MP_TAC(CONJUNCT1(SPECL [`s:num`; `86 - u`] P521_KP_A_BOUND)) THEN
  MP_TAC P521_KP_N_BOUNDS THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The last window: K - 2 d_0 is not 0 or n (mod n). *)

let P521_KP_W0_LEMMA = prove
 (`!q r m. r < 64 /\ 2 * (64 * q + r) + 1 <= n_521 /\
           &(2 * (64 * q + r) + 1) - &2 * (&2 * &r - &63):int = &n_521 * m
           ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL; n_521] THEN
  MP_TAC(SPEC `q:num` INT_POS) THEN MP_TAC(SPEC `r:num` INT_POS) THEN
  SPEC_TAC(`&q:int`,`x:int`) THEN SPEC_TAC(`&r:int`,`y:int`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m:int = &1` SUBST_ALL_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `x:int < &53631231719770388398296099992823384509917463282369573510894245774887056120294182767539513643228259355726281221651275946202068504784690471409162569474273480` THEN
  ASM_INT_ARITH_TAC);;

let P521_KP_NOT_DIVIDES = prove
 (`!x:int. &0 < x /\ x < &n_521 ==> ~(&n_521 divides x)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_INT_ARITH_TAC);;

let P521_KP_NOEXC_PT = prove
 (`!s u. u <= 85
         ==> ~((&64 * p521_kp_c s u == p521_kp_dig s (SUC u)) (mod &n_521))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P521_KP_DIG_ALT; ARITH_RULE `u <= 85 ==> SUC u <= 86`] THEN
  REWRITE_TAC[p521_kp_c; EVEN; ARITH_RULE `2 <= SUC u <=> ~(u = 0)`] THEN
  ASM_CASES_TAC `u = 85` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s:num`; `0`] P521_KP_A_STEP) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[P521_KP_A_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `~((&(p521_kp_K s) - &2 * p521_kp_d s 0:int == &0) (mod &n_521))`
    MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN
      UNDISCH_TAC
       `&(p521_kp_K s):int = &64 * &(p521_kp_a s 1) + p521_kp_d s 0` THEN
      CONV_TAC INTEGER_RULE] THEN
    MP_TAC(SPEC `s:num` P521_KP_K_RANGE) THEN
    REWRITE_TAC[p521_kp_d] THEN
    MP_TAC(SPECL [`s:num`; `0`] P521_KP_E_LOW) THEN
    REWRITE_TAC[ARITH_RULE `0 <= 85`; MULT_CLAUSES; EXP; DIV_1] THEN
    DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p521_kp_K s DIV 2`; `64`] DIVISION) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    SPEC_TAC(`p521_kp_K s DIV 2 MOD 64`,`r:num`) THEN
    SPEC_TAC(`p521_kp_K s DIV 2 DIV 64`,`q:num`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `p521_kp_K s = 2 * (64 * q + r) + 1` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ODD(p521_kp_K s)` THEN REWRITE_TAC[ODD_MOD] THEN
      UNDISCH_TAC `p521_kp_K s DIV 2 = q * 64 + r` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides; NOT_EXISTS_THM] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC P521_KP_W0_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `r:num`; `m:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((&64 * &(p521_kp_a s (86 - u)) - p521_kp_d s (86 - SUC u):int == &0)
      (mod &n_521))`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN
    ASM_CASES_TAC `EVEN u` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[EVEN]; ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]]] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES] THEN MATCH_MP_TAC P521_KP_NOT_DIVIDES THEN
  MP_TAC(SPECL [`s:num`; `86 - u`] P521_KP_A_POS) THEN
  MP_TAC(CONJUNCT2(SPECL [`s:num`; `86 - u`] P521_KP_A_BOUND)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`s:num`; `86 - SUC u`] P521_KP_E_RANGE) THEN
  MP_TAC(SPEC `p521_kp_e s (86 - SUC u)` INT_POS) THEN
  MP_TAC(CONJUNCT1 P521_KP_N_BOUNDS) THEN
  REWRITE_TAC[p521_kp_d; GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Part 10: the CT window loop and the end-to-end theorem.                   *)
(*                                                                           *)
(* With F0 = z_31 (the common scale of the table, nonzero for Zi <> 0):     *)
(* the looked-up entry of window u represents dig_u P, the state after      *)
(* window u represents c_u P (p521_kp_c s 86 = K); the final mapping with   *)
(* the flip gives (s mod n) P. For Zi == 0 the final z is 0 (NONE).         *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Group algebra for multiples of P.                                         *)
(* ------------------------------------------------------------------------- *)

let P521_KP_ZPOW_SIGN = prove
 (`!P m b. P IN group_carrier p521_group
           ==> (if b then group_inv p521_group (group_zpow p521_group P m)
                else group_zpow p521_group P m) =
               group_zpow p521_group P ((if b then -- &1 else &1) * m)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; INT_MUL_LID; INT_MUL_LNEG]);;

let P521_KP_ZPOW_DBL = prove
 (`!P m. P IN group_carrier p521_group
         ==> group_inv p521_group
              (group_mul p521_group (group_zpow p521_group P m)
                                    (group_zpow p521_group P m)) =
             group_zpow p521_group P (-- &2 * m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; GSYM GROUP_ZPOW_NEG] THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

let P521_KP_ZPOW_NEGSUM = prove
 (`!P a b. P IN group_carrier p521_group
           ==> group_inv p521_group
                (group_mul p521_group (group_zpow p521_group P a)
                                      (group_zpow p521_group P b)) =
               group_zpow p521_group P (--(a + b))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; GSYM GROUP_ZPOW_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The doublings and the addition in projection form.                        *)
(* ------------------------------------------------------------------------- *)

let P521_KP_DBL_ITER = prove
 (`!P F0 m k s.
        P IN group_carrier p521_group /\
        p521_kp_rep F0 (group_zpow p521_group P m) s
        ==> p521_kp_rep F0 (group_zpow p521_group P ((-- &2) pow k * m))
                        (ITER k p521_kp_dbl s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER; INT_POW; INT_MUL_LID] THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`ITER k p521_kp_dbl s`,`w:int#int#int#int#int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_KP_DBL) THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_DBL; INT_MUL_ASSOC]);;

let P521_KP_DBLADD_PROJ = prove
 (`!F0 R Pt s e.
        p521_kp_rep F0 R s /\ p521_kp_jac Pt (FST e,SND e,F0) /\
        ~((F0 == &0) (mod &p_521)) /\
        ~(group_inv p521_group (group_mul p521_group R R) = NONE) /\
        ~(group_inv p521_group (group_mul p521_group R R) = Pt)
        ==> p521_kp_rep F0
              (group_inv p521_group
                (group_mul p521_group
                  (group_inv p521_group (group_mul p521_group R R)) Pt))
              (p521_kp_dbladd s e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[P521_KP_DBLADD]);;

(* ------------------------------------------------------------------------- *)
(* The looked-up entries and the windows.                                    *)
(* ------------------------------------------------------------------------- *)

let P521_KP_LK = prove
 (`!P Xi Yi Zi s u.
        p521_kp_inp P Xi Yi Zi /\ u <= 86
        ==> p521_kp_jac (group_zpow p521_group P (p521_kp_dig s u))
              (FST(p521_kp_lk Xi Yi Zi s u),SND(p521_kp_lk Xi Yi Zi s u),
               p521_kp_z Xi Yi Zi 31)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `31`;
                `p521_kp_idx s u`; `p521_kp_neg s u`] P521_KP_LOOK) THEN
  ASM_REWRITE_TAC[GSYM p521_kp_lk] THEN
  MP_TAC(SPECL [`s:num`; `u:num`] P521_KP_IDX_RANGE) THEN
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE `x < 32 ==> x <= 31`] THEN
  ASM_SIMP_TAC[p521_kp_entpt; P521_KP_ZPOW_SIGN; P521_KP_LOOKSIGN]);;

let P521_KP_WINDOW = prove
 (`!P Xi Yi Zi s u.
        p521_kp_inp P Xi Yi Zi /\ u <= 86
        ==> p521_kp_rep (p521_kp_z Xi Yi Zi 31)
              (group_zpow p521_group P (p521_kp_c s u))
              (p521_kp_st Xi Yi Zi s u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  SPEC_TAC(`u:num`,`u:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[p521_kp_st; P521_KP_C_0] THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `31`;
                  `p521_kp_lk Xi Yi Zi s 0`;
                  `group_zpow p521_group P (p521_kp_dig s 0)`] P521_KP_START) THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `s:num`;
                  `0`] P521_KP_LK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SPEC_TAC(`p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0)`,
             `w:(int#int#int#int#int#int)#(int#int#int)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; p521_kp_postrep] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[p521_kp_st] THEN
  ASM_SIMP_TAC[P521_KP_C_SUC; ARITH_RULE `SUC u <= 86 ==> u <= 85`] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `p521_kp_z Xi Yi Zi 31`;
                `p521_kp_c s u`; `5`; `p521_kp_st Xi Yi Zi s u`]
    P521_KP_DBL_ITER) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `--(&64 * p521_kp_c s u + p521_kp_dig s (SUC u)) =
    --(-- &2 * (-- &32 * p521_kp_c s u) + p521_kp_dig s (SUC u))`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM P521_KP_ZPOW_NEGSUM; GSYM P521_KP_ZPOW_DBL] THEN
  MATCH_MP_TAC P521_KP_DBLADD_PROJ THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_DBL; P521_KP_ZPOW_NONE; P521_KP_ZPOW_EQ] THEN
  REWRITE_TAC[INT_ARITH `-- &2 * -- &32 * x:int = &64 * x`] THEN
  ASM_SIMP_TAC[P521_KP_LK; P521_KP_NOEXC_NONE; P521_KP_NOEXC_PT;
               ARITH_RULE `SUC u <= 86 ==> u <= 85`] THEN
  MATCH_MP_TAC P521_KP_Z_NZ THEN EXISTS_TAC `P:(int#int)option` THEN
  ASM_REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* For u <= 85 the state has a nonzero z; at u = 86 the z is zero iff K = n *)
(* (the last addition is then -T + T).                                       *)

let P521_KP_WINDOW_Z = prove
 (`!P Xi Yi Zi s u.
        p521_kp_inp P Xi Yi Zi /\ u <= 86
        ==> ((FST(SND(SND(p521_kp_st Xi Yi Zi s u))) * p521_kp_z Xi Yi Zi 31
              == &0) (mod &p_521) <=>
             u = 86 /\ p521_kp_K s = n_521)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  SUBGOAL_THEN
   `group_zpow p521_group P (p521_kp_c s u) = NONE <=>
    u = 86 /\ p521_kp_K s = n_521`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[P521_KP_ZPOW_NONE] THEN ASM_CASES_TAC `u = 86` THENL
     [ASM_REWRITE_TAC[P521_KP_C_86; INT_CONG_0_DIVIDES; GSYM num_divides] THEN
      MP_TAC(SPEC `s:num` P521_KP_K_RANGE) THEN STRIP_TAC THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_REFL]];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`s:num`; `u:num`] P521_KP_NOEXC_NONE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL P521_KP_WINDOW) THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM(SUBST1_TAC o SYM) THEN
  SPEC_TAC(`p521_kp_st Xi Yi Zi s u`,`w:int#int#int#int#int#int`) THEN
  SPEC_TAC(`group_zpow p521_group P (p521_kp_c s u)`,`R:(int#int)option`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_rep; p521_kp_jac] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The final mapping, with the flip.                                         *)
(* ------------------------------------------------------------------------- *)

let P521_KP_FINAL = prove
 (`!F0 R s sc b X Y Z.
        p521_kp_rep F0 R s /\ p521_kp_scales F0 sc /\
        (X == FST(p521_kp_flipy b (p521_kp_final s sc))) (mod &p_521) /\
        (Y == FST(SND(p521_kp_flipy b (p521_kp_final s sc)))) (mod &p_521) /\
        (Z == SND(SND(p521_kp_flipy b (p521_kp_final s sc)))) (mod &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
              (X rem &p_521,Y rem &p_521,Z rem &p_521) =
            (if b then group_inv p521_group R else R)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`F0:int`; `R:(int#int)option`; `Xs:int`; `Ns:int`; `Zs:int`; `Us:int`;
    `Vs:int`; `fs:int`; `F2s:int`; `F4s:int`; `F4c:int`; `b:bool`;
    `X:int`; `Y:int`; `Z:int`] THEN
  REWRITE_TAC[p521_kp_rep; p521_kp_scales; P521_KP_CHAIN_EVAL p521_kp_final;
              p521_kp_flipy] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(Z == Zs * &2 * F0 pow 2) (mod &p_521)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `Zs * F2s:int` P521_KP_REM_CONG) THEN
    MAP_EVERY UNDISCH_TAC
     [`(Z == (Zs * F2s) rem &p_521) (mod &p_521)`;
      `(F2s == &2 * F0 pow 2) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(X == Xs * &4 * F0 pow 2) (mod &p_521)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `Xs * F4s:int` P521_KP_REM_CONG) THEN
    MAP_EVERY UNDISCH_TAC
     [`(X == (Xs * F4s) rem &p_521) (mod &p_521)`;
      `(F4s == &4 * F0 pow 2) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Y == (if b then -- &1 else &1) * Ns * &4 * F0 pow 3) (mod &p_521)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `Ns * F4c:int` P521_KP_REM_CONG) THEN
    MP_TAC(ISPEC `--((Ns * F4c) rem &p_521):int` P521_KP_REM_CONG) THEN
    UNDISCH_TAC `(F4c == &4 * F0 pow 3) (mod &p_521)` THEN
    UNDISCH_TAC
     `(Y == (if b then (--((Ns * F4c) rem &p_521)) rem &p_521
             else (Ns * F4c) rem &p_521)) (mod &p_521)` THEN
    COND_CASES_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC P521_KP_WEIER_OF_JAC THEN
  UNDISCH_TAC `p521_kp_jac R (Xs,Ns,Zs * F0)` THEN REWRITE_TAC[p521_kp_jac] THEN
  ASM_CASES_TAC `(Zs * F0 == &0) (mod &p_521)` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(Z == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC
       [`(Z == Zs * &2 * F0 pow 2) (mod &p_521)`;
        `(Zs * F0 == &0) (mod &p_521)`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[P521_KP_INV_NONE; COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((F0 == &0) (mod &p_521))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((Zs * F0 == &0) (mod &p_521))` THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `(F0 == &0) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Z == &0) (mod &p_521))` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC P521_KP_CONG_NZ THEN EXISTS_TAC `&2 * (Zs * F0) * F0` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(Z == Zs * &2 * F0 pow 2) (mod &p_521)` THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[P521_KP_NZ_MUL; P521_KP_TWO_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(if b then group_inv p521_group R else R) IN group_carrier p521_group`
  ASSUME_TAC THENL [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `if b then (--y) rem &p_521 else y`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[P521_KP_NEG];
    P521_KP_SUBST_TAC [`X:int`; `Xs:int`; `Z:int`] THEN P521_KP_RING_TAC;
    P521_KP_SUBST_TAC [`Y:int`; `Ns:int`; `Z:int`] THEN
    COND_CASES_TAC THENL
     [MP_TAC(SPEC `--y:int` P521_KP_REM_CONG) THEN CONV_TAC INTEGER_RULE;
      P521_KP_RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The end-to-end theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let P521_KP_POSTREP_PROJ = prove
 (`!F0 R w. p521_kp_postrep F0 R w <=>
            p521_kp_rep F0 R (FST w) /\ p521_kp_scales F0 (SND w)`,
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_postrep]);;

let P521_KP_SCALES_PROJ = prove
 (`!F0 sc. p521_kp_scales F0 sc <=>
           (FST sc == &2 * F0 pow 2) (mod &p_521) /\
           (FST(SND sc) == &4 * F0 pow 2) (mod &p_521) /\
           (SND(SND sc) == &4 * F0 pow 3) (mod &p_521)`,
  REWRITE_TAC[FORALL_PAIR_THM; p521_kp_scales]);;

let P521_KP_FINAL_Z = prove
 (`!b w sc. SND(SND(p521_kp_flipy b (p521_kp_final w sc))) =
            (FST(SND(SND w)) * FST sc) rem &p_521`,
  REWRITE_TAC[FORALL_PAIR_THM; P521_KP_CHAIN_EVAL p521_kp_final;
              p521_kp_flipy]);;

let P521_KP_RESULT = prove
 (`!P Xi Yi Zi s X Y Z.
        P IN group_carrier p521_group /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
          (Xi rem &p_521,Yi rem &p_521,Zi rem &p_521) = P /\
        (X == FST(p521_kp_result Xi Yi Zi s)) (mod &p_521) /\
        (Y == FST(SND(p521_kp_result Xi Yi Zi s))) (mod &p_521) /\
        (Z == SND(SND(p521_kp_result Xi Yi Zi s))) (mod &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
              (X rem &p_521,Y rem &p_521,Z rem &p_521) =
            group_pow p521_group P s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_KP_INPUT) THEN
  COND_CASES_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM P521_KP_GROUP_ID; GROUP_POW_ID] THEN
    REWRITE_TAC[P521_KP_GROUP_ID] THEN
    MATCH_MP_TAC P521_KP_WEIER_OF_JAC THEN
    SUBGOAL_THEN `(Z == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `(Z == SND(SND(p521_kp_result Xi Yi Zi s))) (mod &p_521)` THEN
    REWRITE_TAC[p521_kp_result; P521_KP_FINAL_Z] THEN
    MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `31`;
                  `p521_kp_lk Xi Yi Zi s 0`] P521_KP_START0) THEN
    ASM_REWRITE_TAC[P521_KP_POSTREP_PROJ; P521_KP_SCALES_PROJ] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `FST(SND(SND(p521_kp_st Xi Yi Zi s 86))) *
                  FST(SND(p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0)))`
      P521_KP_REM_CONG) THEN
    MAP_EVERY UNDISCH_TAC
     [`(p521_kp_z Xi Yi Zi 31 == &0) (mod &p_521)`;
      `(FST(SND(p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0))) ==
        &2 * p521_kp_z Xi Yi Zi 31 pow 2) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p521_kp_inp P Xi Yi Zi` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p521_kp_inp]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `s:num`;
                `86`] P521_KP_WINDOW) THEN
  ASM_REWRITE_TAC[LE_REFL; P521_KP_C_86] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `31`;
                `p521_kp_lk Xi Yi Zi s 0`;
                `group_zpow p521_group P (p521_kp_dig s 0)`] P521_KP_START) THEN
  ASM_SIMP_TAC[P521_KP_LK; LE_0] THEN
  ANTS_TAC THENL [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[P521_KP_POSTREP_PROJ] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p521_kp_result]) THEN
  MP_TAC(SPECL
   [`p521_kp_z Xi Yi Zi 31`;
    `group_zpow p521_group P (&(p521_kp_K s))`;
    `p521_kp_st Xi Yi Zi s 86`;
    `SND(p521_kp_start 31 Xi Yi Zi (p521_kp_lk Xi Yi Zi s 0))`;
    `p521_kp_flip s`; `X:int`; `Y:int`; `Z:int`] P521_KP_FINAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_SIGN; P521_KP_ZPOW_EQ] THEN
  SUBGOAL_THEN `(&(s MOD n_521):int == &s) (mod &n_521)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_congruent; CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `s MOD n_521 <= n_521` MP_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[p521_kp_K] THEN COND_CASES_TAC THEN
  SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* Part 11: the VT kP (kpvt, in p521_jscalarmuldouble_VARIABLE_TIME_alt).    *)
(*                                                                           *)
(* The table is the CT table with t = 15 (entries 0 .. 15, at the common     *)
(* scale F0 = z_15), its backward step p521_kpvt_tback also writing          *)
(* m = -n; the start, the doubling, the doubling + addition and the final   *)
(* mapping are the CT chains.                                                *)
(*                                                                           *)
(* A program is (tp,nrec,rc,trail,ng): the top entry tp = (i,b) (b: m = -n),*)
(* nrec records rc r = (g1,i,b) (g1 + 1 doublings, the last one fused with   *)
(* the addition of entry i, negated if b), trail doublings and the final     *)
(* negation flag ng. p521_kpvt_c gives the multiple of P that the state     *)
(* represents after r records.                                               *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The VT table entry (x, n, m = -n) and the looked-up values.              *)
(* ------------------------------------------------------------------------- *)

let p521_kpvt_ent = new_definition
 `p521_kpvt_ent Xi Yi Zi i =
    SND(p521_kpvt_tback (p521_kp_bwd 15 Xi Yi Zi (15 - i))
                        (p521_kp_pre 15 Xi Yi Zi i))`;;

let P521_KPVT_TBACK = prove
 (`!a b. p521_kpvt_tback a b =
         (FST(p521_kp_tback a b),
          (FST(SND(p521_kp_tback a b)),SND(SND(p521_kp_tback a b)),
           (--(SND(SND(p521_kp_tback a b)))) rem &p_521))`,
  REWRITE_TAC[FORALL_PAIR_THM; P521_KP_CHAIN_EVAL p521_kpvt_tback;
              P521_KP_CHAIN_EVAL p521_kp_tback]);;

let P521_KPVT_ENT = prove
 (`!Xi Yi Zi i.
        p521_kpvt_ent Xi Yi Zi i =
        (FST(p521_kp_ent 15 Xi Yi Zi i),SND(p521_kp_ent 15 Xi Yi Zi i),
         (--(SND(p521_kp_ent 15 Xi Yi Zi i))) rem &p_521)`,
  REWRITE_TAC[p521_kpvt_ent; p521_kp_ent; P521_KPVT_TBACK]);;

let P521_KPVT_LOOK = prove
 (`!Xi Yi Zi i b.
        p521_kp_look 15 Xi Yi Zi i b =
        (FST(p521_kpvt_ent Xi Yi Zi i),
         if b then SND(SND(p521_kpvt_ent Xi Yi Zi i))
         else FST(SND(p521_kpvt_ent Xi Yi Zi i)))`,
  REWRITE_TAC[P521_KPVT_ENT; p521_kp_look]);;

(* ------------------------------------------------------------------------- *)
(* The program semantics.                                                    *)
(* ------------------------------------------------------------------------- *)

let p521_kpvt_st = define
 `p521_kpvt_st Xi Yi Zi (tp:num#bool) (rc:num->num#num#bool) 0 =
    FST(p521_kp_start 15 Xi Yi Zi (p521_kp_look 15 Xi Yi Zi (FST tp) (SND tp))) /\
  p521_kpvt_st Xi Yi Zi tp rc (SUC r) =
    p521_kp_dbladd (ITER (FST(rc r)) p521_kp_dbl (p521_kpvt_st Xi Yi Zi tp rc r))
                   (p521_kp_look 15 Xi Yi Zi (FST(SND(rc r))) (SND(SND(rc r))))`;;

let p521_kpvt_result = new_definition
 `p521_kpvt_result Xi Yi Zi
    (tp:num#bool,nrec:num,rc:num->num#num#bool,trail:num,ng:bool) =
    p521_kp_flipy ng
     (p521_kp_final (ITER trail p521_kp_dbl (p521_kpvt_st Xi Yi Zi tp rc nrec))
                    (SND(p521_kp_start 15 Xi Yi Zi
                          (p521_kp_look 15 Xi Yi Zi (FST tp) (SND tp)))))`;;

let p521_kpvt_mult = new_definition
 `p521_kpvt_mult (i:num,b:bool) =
    (if b then -- &1 else &1) * p521_kp_sg i * &(2 * i + 1)`;;

let p521_kpvt_c = define
 `p521_kpvt_c (tp:num#bool) (rc:num->num#num#bool) 0 = p521_kpvt_mult tp /\
  p521_kpvt_c tp rc (SUC r) =
    --((-- &2) pow (FST(rc r) + 1) * p521_kpvt_c tp rc r +
       p521_kpvt_mult (SND(rc r)))`;;

(* The entry indices are in range and no addition is exceptional. *)

let p521_kpvt_ok = new_definition
 `p521_kpvt_ok (tp:num#bool) nrec (rc:num->num#num#bool) <=>
    FST tp <= 15 /\
    !r. r < nrec
        ==> FST(SND(rc r)) <= 15 /\
            ~(((-- &2) pow (FST(rc r) + 1) * p521_kpvt_c tp rc r == &0)
              (mod &n_521)) /\
            ~(((-- &2) pow (FST(rc r) + 1) * p521_kpvt_c tp rc r ==
               p521_kpvt_mult (SND(rc r))) (mod &n_521))`;;

(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

let P521_KPVT_LK = prove
 (`!P Xi Yi Zi e.
        p521_kp_inp P Xi Yi Zi /\ FST e <= 15
        ==> p521_kp_jac (group_zpow p521_group P (p521_kpvt_mult e))
              (FST(p521_kp_look 15 Xi Yi Zi (FST e) (SND e)),
               SND(p521_kp_look 15 Xi Yi Zi (FST e) (SND e)),
               p521_kp_z Xi Yi Zi 15)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`;
                       `i:num`; `b:bool`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `15`;
                `i:num`; `b:bool`] P521_KP_LOOK) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[p521_kp_entpt; P521_KP_ZPOW_SIGN; p521_kpvt_mult]);;

let P521_KPVT_WINDOW = prove
 (`!P Xi Yi Zi tp nrec rc r.
        p521_kp_inp P Xi Yi Zi /\ p521_kpvt_ok tp nrec rc /\ r <= nrec
        ==> p521_kp_rep (p521_kp_z Xi Yi Zi 15)
              (group_zpow p521_group P (p521_kpvt_c tp rc r))
              (p521_kpvt_st Xi Yi Zi tp rc r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kp_inp]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kpvt_ok]) THEN
  UNDISCH_TAC `r:num <= nrec` THEN SPEC_TAC(`r:num`,`r:num`) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[p521_kpvt_st; p521_kpvt_c] THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `15`;
                  `p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp)`;
                  `group_zpow p521_group P (p521_kpvt_mult tp)`]
      P521_KP_START) THEN
    MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`;
                  `tp:num#bool`] P521_KPVT_LK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SPEC_TAC(`p521_kp_start 15 Xi Yi Zi
               (p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp))`,
             `w:(int#int#int#int#int#int)#(int#int#int)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; p521_kp_postrep] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[p521_kpvt_st; p521_kpvt_c] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `p521_kp_z Xi Yi Zi 15`;
                `p521_kpvt_c tp rc r`; `FST(rc(r:num):num#num#bool)`;
                `p521_kpvt_st Xi Yi Zi tp rc r`]
    P521_KP_DBL_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(-- &2) pow (FST(rc(r:num):num#num#bool) + 1) * p521_kpvt_c tp rc r =
    -- &2 * ((-- &2) pow (FST(rc r)) * p521_kpvt_c tp rc r)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM P521_KP_ZPOW_NEGSUM; GSYM P521_KP_ZPOW_DBL] THEN
  MATCH_MP_TAC P521_KP_DBLADD_PROJ THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_DBL; P521_KP_ZPOW_NONE; P521_KP_ZPOW_EQ] THEN
  ASM_SIMP_TAC[P521_KPVT_LK] THEN
  MATCH_MP_TAC P521_KP_Z_NZ THEN EXISTS_TAC `P:(int#int)option` THEN
  ASM_REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The result for any program satisfying p521_kpvt_ok (and any input when   *)
(* Zi == 0).                                                                 *)
(* ------------------------------------------------------------------------- *)

let P521_KPVT_GENERIC = prove
 (`!P Xi Yi Zi tp nrec rc trail ng X Y Z.
        P IN group_carrier p521_group /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
          (Xi rem &p_521,Yi rem &p_521,Zi rem &p_521) = P /\
        p521_kpvt_ok tp nrec rc /\
        (X == FST(p521_kpvt_result Xi Yi Zi (tp,nrec,rc,trail,ng))) (mod &p_521) /\
        (Y == FST(SND(p521_kpvt_result Xi Yi Zi (tp,nrec,rc,trail,ng))))
        (mod &p_521) /\
        (Z == SND(SND(p521_kpvt_result Xi Yi Zi (tp,nrec,rc,trail,ng))))
        (mod &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
              (X rem &p_521,Y rem &p_521,Z rem &p_521) =
            group_zpow p521_group P
             ((if ng then -- &1 else &1) * (-- &2) pow trail *
              p521_kpvt_c tp rc nrec)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_KP_INPUT) THEN
  COND_CASES_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM P521_KP_GROUP_ID; GROUP_ZPOW_ID] THEN
    REWRITE_TAC[P521_KP_GROUP_ID] THEN
    MATCH_MP_TAC P521_KP_WEIER_OF_JAC THEN
    SUBGOAL_THEN `(Z == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC
     `(Z == SND(SND(p521_kpvt_result Xi Yi Zi (tp,nrec,rc,trail,ng))))
      (mod &p_521)` THEN
    REWRITE_TAC[p521_kpvt_result; P521_KP_FINAL_Z] THEN
    MP_TAC(SPECL [`Xi:int`; `Yi:int`; `Zi:int`; `15`;
                  `p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp)`]
      P521_KP_START0) THEN
    ASM_REWRITE_TAC[P521_KP_POSTREP_PROJ; P521_KP_SCALES_PROJ] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC
     `FST(SND(SND(ITER trail p521_kp_dbl (p521_kpvt_st Xi Yi Zi tp rc nrec)))) *
      FST(SND(p521_kp_start 15 Xi Yi Zi
               (p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp))))`
      P521_KP_REM_CONG) THEN
    MAP_EVERY UNDISCH_TAC
     [`(p521_kp_z Xi Yi Zi 15 == &0) (mod &p_521)`;
      `(FST(SND(p521_kp_start 15 Xi Yi Zi
                 (p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp)))) ==
        &2 * p521_kp_z Xi Yi Zi 15 pow 2) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p521_kp_inp P Xi Yi Zi` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p521_kp_inp]; ALL_TAC] THEN
  SUBGOAL_THEN `FST(tp:num#bool) <= 15` ASSUME_TAC THENL
   [ASM_MESON_TAC[p521_kpvt_ok]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`;
                `tp:num#bool`; `nrec:num`; `rc:num->num#num#bool`; `nrec:num`]
    P521_KPVT_WINDOW) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `p521_kp_z Xi Yi Zi 15`;
                `p521_kpvt_c tp rc nrec`; `trail:num`;
                `p521_kpvt_st Xi Yi Zi tp rc nrec`] P521_KP_DBL_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`; `15`;
                `p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp)`;
                `group_zpow p521_group P (p521_kpvt_mult tp)`] P521_KP_START) THEN
  ASM_SIMP_TAC[P521_KPVT_LK] THEN
  ANTS_TAC THENL [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[P521_KP_POSTREP_PROJ] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p521_kpvt_result]) THEN
  MP_TAC(SPECL
   [`p521_kp_z Xi Yi Zi 15`;
    `group_zpow p521_group P ((-- &2) pow trail * p521_kpvt_c tp rc nrec)`;
    `ITER trail p521_kp_dbl (p521_kpvt_st Xi Yi Zi tp rc nrec)`;
    `SND(p521_kp_start 15 Xi Yi Zi
          (p521_kp_look 15 Xi Yi Zi (FST(tp:num#bool)) (SND tp)))`;
    `ng:bool`; `X:int`; `Y:int`; `Z:int`] P521_KP_FINAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_SIGN]);;

(* ========================================================================= *)
(* Part 12: the VT recoding.                                                 *)
(*                                                                           *)
(* The dmul's recoder takes 0 < k < n, sets flip = (n + 1) / 2 <= k and      *)
(* kk = flip ? n - k : k, so kk <= (n - 1) / 2, and writes a signed-digit    *)
(* representation of kk from the bottom: m pairs (p j, d j), j < m, with    *)
(* kk = sum_j d j * 2^(p j), each d j odd with |d j| <= 31 and              *)
(* p j + 6 <= p (j + 1) (p521_kpvt_valid; the sum is p521_kpvt_low). The    *)
(* program is then made from the top (p521_kpvt_prog): the top entry for    *)
(* d (m - 1), m - 1 records, the record r (r < m - 1) for the digit         *)
(* j = m - 2 - r, the trail p 0 and the negation flag. The entry of a digit *)
(* e is i = (|e| - 1) / 2, and the slot m = -n is used iff an odd number of *)
(* e < 0, the running sign and ODD i hold; the running sign at record r is  *)
(* ODD(p (m - 1) - p (m - 2 - r) + r) (each doubling and each addition      *)
(* negates).                                                                 *)
(*                                                                           *)
(* With B r the value of the top r + 1 digits (B 0 = d (m - 1),             *)
(* B (r + 1) = 2^gap B r + d (m - 2 - r)), the state after r records        *)
(* represents (+-) B r times P, 1 <= B r <= kk, and the additions are not   *)
(* exceptional because 0 < 2^gap B r < n and 0 < 2^gap B r - d < n.          *)
(* ========================================================================= *)

prioritize_num();;

let p521_kpvt_flip = new_definition
 `p521_kpvt_flip k <=> (n_521 + 1) DIV 2 <= k`;;

let p521_kpvt_kk = new_definition
 `p521_kpvt_kk k = if p521_kpvt_flip k then n_521 - k else k`;;

prioritize_int();;

let p521_kpvt_low = define
 `p521_kpvt_low (p:num->num) (d:num->int) 0 = &0 /\
  p521_kpvt_low p d (SUC t) = p521_kpvt_low p d t + d t * &2 pow (p t)`;;

let p521_kpvt_valid = new_definition
 `p521_kpvt_valid (kk:num) (m:num) (p:num->num) (d:num->int) <=>
    1 <= m /\
    (!j. j < m ==> abs(d j) <= &31 /\ ODD(num_of_int(abs(d j)))) /\
    (!j. j + 1 < m ==> p j + 6 <= p(j + 1)) /\
    p521_kpvt_low p d m = &kk`;;

let p521_kpvt_ix = new_definition
 `p521_kpvt_ix (e:int) = (num_of_int(abs e) - 1) DIV 2`;;

let p521_kpvt_sl = new_definition
 `p521_kpvt_sl (e:int) s <=> ((e < &0 <=> s) <=> ODD(p521_kpvt_ix e))`;;

let p521_kpvt_prog = new_definition
 `p521_kpvt_prog flip (m:num) (p:num->num) (d:num->int) =
    ((p521_kpvt_ix (d(m - 1)),p521_kpvt_sl (d(m - 1)) F),
     m - 1,
     (\r. p(m - 1 - r) - p(m - 2 - r) - 1,
          p521_kpvt_ix (d(m - 2 - r)),
          p521_kpvt_sl (d(m - 2 - r)) (ODD(p(m - 1) - p(m - 2 - r) + r))),
     p 0,
     ~(ODD(p(m - 1) + (m - 1)) <=> flip))`;;

let p521_kpvt_B = define
 `p521_kpvt_B (m:num) (p:num->num) (d:num->int) 0 = d(m - 1) /\
  p521_kpvt_B m p d (SUC r) =
    &2 pow (p(m - 1 - r) - p(m - 2 - r)) * p521_kpvt_B m p d r + d(m - 2 - r)`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts.                                                              *)
(* ------------------------------------------------------------------------- *)

let P521_KPVT_VALID_DIG = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !j. j < m ==> abs(d j) <= &31 /\ ODD(num_of_int(abs(d j)))`,
  SIMP_TAC[p521_kpvt_valid]);;

let P521_KPVT_VALID_GAP = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !j. j + 1 < m ==> p j + 6 <= p(j + 1)`,
  SIMP_TAC[p521_kpvt_valid]);;

let P521_KPVT_MONO = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !i j. i <= j /\ j < m ==> p i <= p j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP P521_KPVT_VALID_GAP) THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LE; LE_REFL]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `i = SUC j` THEN ASM_REWRITE_TAC[LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  REWRITE_TAC[ADD1] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

let P521_KPVT_POW_GAP = prove
 (`!a b. a + 6 <= b ==> &64 * &2 pow a <= &2 pow b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow (a + 6) <= &2 pow b` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

let P521_KPVT_POW_POS = prove
 (`!a. &0 < &2 pow a`,
  GEN_TAC THEN MATCH_MP_TAC INT_POW_LT THEN INT_ARITH_TAC);;

(* The lower digits are small. *)

let P521_KPVT_LOW_LT = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !t. t < m ==> &2 * abs(p521_kpvt_low p d t) < &2 pow (p t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_VALID_DIG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_VALID_GAP) THEN
  INDUCT_TAC THEN REWRITE_TAC[p521_kpvt_low] THENL
   [DISCH_TAC THEN REWRITE_TAC[INT_ABS_NUM; INT_MUL_RZERO; P521_KPVT_POW_POS];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN REWRITE_TAC[ADD1] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o MATCH_MP P521_KPVT_POW_GAP)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  UNDISCH_TAC `&2 * abs(p521_kpvt_low p d t) < &2 pow (p t)` THEN
  MP_TAC(SPEC `p(t:num):num` P521_KPVT_POW_POS) THEN
  SPEC_TAC(`&2 pow (p(t + 1))`,`b:int`) THEN
  SPEC_TAC(`&2 pow (p(t:num))`,`a:int`) THEN
  SPEC_TAC(`p521_kpvt_low p d t`,`l:int`) THEN
  SPEC_TAC(`(d:num->int) t`,`e:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs(e * a) <= &31 * a` MP_TAC THENL
   [ASM_SIMP_TAC[INT_ABS_MUL; INT_ARITH `&0 < a ==> abs a = a:int`] THEN
    MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* The top-down partial values. *)

let P521_KPVT_B_IDENT = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !r. r < m
                      ==> &2 pow (p(m - 1 - r)) * p521_kpvt_B m p d r +
                          p521_kpvt_low p d (m - 1 - r) = &kk`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_MONO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kpvt_valid]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[p521_kpvt_B; SUB_0] THEN
    UNDISCH_TAC `p521_kpvt_low p d m = &kk` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `m = SUC(m - 1)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p521_kpvt_low] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `?q. m - 2 - r = q /\ m - 1 - SUC r = q /\ m - 1 - r = SUC q`
  STRIP_ASSUME_TAC THENL [EXISTS_TAC `m - 2 - r` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(p:num->num) q <= p(SUC q)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[p521_kpvt_B; p521_kpvt_low] THEN
  SUBGOAL_THEN `&2 pow (p(SUC q)) = &2 pow (p q) * &2 pow (p(SUC q) - p q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    CONV_TAC INT_RING]);;

let P521_KPVT_TOPDIG = prove
 (`!kk m p d. p521_kpvt_valid kk m p d ==> &1 <= d(m - 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `m - 1` o MATCH_MP P521_KPVT_LOW_LT) THEN
  FIRST_ASSUM(MP_TAC o SPEC `m - 1` o MATCH_MP P521_KPVT_VALID_DIG) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kpvt_valid]) THEN
  SUBGOAL_THEN `(m:num) - 1 < m` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `~(d(m - 1) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD(num_of_int(abs(d(m - 1))))` THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; ODD];
    ALL_TAC] THEN
  UNDISCH_TAC `p521_kpvt_low p d m = &kk` THEN
  SUBGOAL_THEN `m = SUC(m - 1)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p521_kpvt_low] THEN
  MP_TAC(SPEC `kk:num` INT_POS) THEN
  MP_TAC(SPEC `p(m - 1):num` P521_KPVT_POW_POS) THEN
  UNDISCH_TAC `&2 * abs(p521_kpvt_low p d (m - 1)) < &2 pow (p(m - 1))` THEN
  UNDISCH_TAC `~(d(m - 1) = &0)` THEN
  SPEC_TAC(`&2 pow (p(m - 1))`,`a:int`) THEN
  SPEC_TAC(`p521_kpvt_low p d (m - 1)`,`l:int`) THEN
  SPEC_TAC(`(d:num->int)(m - 1)`,`e:int`) THEN
  SPEC_TAC(`&kk:int`,`k:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `&1 <= e` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `e * a <= -- &1 * a` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let P521_KPVT_B_POS = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !r. r < m ==> &1 <= p521_kpvt_B m p d r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_TOPDIG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_VALID_DIG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_VALID_GAP) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[p521_kpvt_B] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 2 - r`) THEN
  SUBGOAL_THEN `(m - 2 - r) + 1 = (m:num) - 1 - r` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `a + 6 <= b ==> 6 <= b - a`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&64 <= &2 pow (p(m - 1 - r) - p(m - 2 - r))` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&2 pow 6` THEN CONJ_TAC THENL
     [CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 2 - r`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  UNDISCH_TAC `&1 <= p521_kpvt_B m p d r` THEN
  SPEC_TAC(`&2 pow (p(m - 1 - r) - p(m - 2 - r))`,`a:int`) THEN
  SPEC_TAC(`p521_kpvt_B m p d r`,`b:int`) THEN
  SPEC_TAC(`(d:num->int)(m - 2 - r)`,`e:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&64 * &1 <= a * b` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL2 THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let P521_KPVT_B_LE = prove
 (`!kk m p d. p521_kpvt_valid kk m p d
              ==> !r. r < m ==> p521_kpvt_B m p d r <= &kk`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num` o MATCH_MP P521_KPVT_B_IDENT) THEN
  FIRST_ASSUM(MP_TAC o SPEC `m - 1 - r` o MATCH_MP P521_KPVT_LOW_LT) THEN
  ASM_SIMP_TAC[ARITH_RULE `r < m ==> m - 1 - r < m`] THEN
  MP_TAC(SPEC `p(m - 1 - r):num` P521_KPVT_POW_POS) THEN
  MP_TAC(SPEC `kk:num` INT_POS) THEN
  SPEC_TAC(`&2 pow (p(m - 1 - r))`,`a:int`) THEN
  SPEC_TAC(`p521_kpvt_low p d (m - 1 - r)`,`l:int`) THEN
  SPEC_TAC(`p521_kpvt_B m p d r`,`b:int`) THEN
  SPEC_TAC(`&kk:int`,`k:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `a * b < a * (k + &1)` MP_TAC THENL
   [SUBGOAL_THEN `&1 * k <= a * k` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC];
    ASM_SIMP_TAC[INT_LT_LMUL_EQ] THEN INT_ARITH_TAC]);;

(* Entries and signs of the digits. *)

let P521_KPVT_IX = prove
 (`!e. ODD(num_of_int(abs e)) ==> &(2 * p521_kpvt_ix e + 1) = abs e`,
  GEN_TAC THEN REWRITE_TAC[p521_kpvt_ix] THEN
  MP_TAC(SPEC `abs e:int` INT_OF_NUM_OF_INT) THEN REWRITE_TAC[INT_ABS_POS] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
  SPEC_TAC(`num_of_int(abs e)`,`a:num`) THEN
  GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ; ODD_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUC_SUB1] THEN SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC);;

let P521_KPVT_IX_LE = prove
 (`!e. abs e <= &31 ==> p521_kpvt_ix e <= 15`,
  GEN_TAC THEN REWRITE_TAC[p521_kpvt_ix] THEN
  MP_TAC(SPEC `abs e:int` INT_OF_NUM_OF_INT) THEN REWRITE_TAC[INT_ABS_POS] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN
  SPEC_TAC(`num_of_int(abs e)`,`a:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC LE_TRANS `(31 - 1) DIV 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIV_MONO THEN ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let P521_KPVT_MULT = prove
 (`!e s. ODD(num_of_int(abs e))
         ==> p521_kpvt_mult (p521_kpvt_ix e,p521_kpvt_sl e s) =
             if s then --e else e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_kpvt_mult; p521_kpvt_sl; p521_kp_sg] THEN
  ASM_SIMP_TAC[P521_KPVT_IX] THEN
  SPEC_TAC(`p521_kpvt_ix e`,`i:num`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM NOT_EVEN] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_CASES_TAC `e < &0` THEN
  ASM_CASES_TAC `s:bool` THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P521_KPVT_ALG = prove
 (`!g b s. (-- &2) pow g * (if s then --b else b) =
           if (EVEN g <=> s) then --(&2 pow g * b) else &2 pow g * b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_POW_NEG] THEN
  ASM_CASES_TAC `EVEN g` THEN ASM_CASES_TAC `s:bool` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The state after r records represents +-B r times P. *)

let P521_KPVT_C_FORM = prove
 (`!kk m p d.
        p521_kpvt_valid kk m p d
        ==> !r. r < m
                ==> p521_kpvt_c
                     (p521_kpvt_ix (d(m - 1)),p521_kpvt_sl (d(m - 1)) F)
                     (\r. p(m - 1 - r) - p(m - 2 - r) - 1,
                          p521_kpvt_ix (d(m - 2 - r)),
                          p521_kpvt_sl (d(m - 2 - r))
                                       (ODD(p(m - 1) - p(m - 2 - r) + r))) r =
                    if ODD(p(m - 1) - p(m - 1 - r) + r)
                    then --(p521_kpvt_B m p d r) else p521_kpvt_B m p d r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_MONO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kpvt_valid]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[p521_kpvt_c; p521_kpvt_B; SUB_0; SUB_REFL; ADD_CLAUSES; ODD] THEN
    MP_TAC(SPEC `(m:num) - 1` (MATCH_MP P521_KPVT_VALID_DIG
      (ASSUME `p521_kpvt_valid kk m p d`))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[P521_KPVT_MULT]];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[p521_kpvt_c; p521_kpvt_B; BETA_THM] THEN
  SUBGOAL_THEN `(p:num->num)(m - 2 - r) + 6 <= p(m - 1 - r) /\
                p(m - 1 - r) <= p(m - 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(m:num) - 1 - r = (m - 2 - r) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `(m:num) - 2 - r` (MATCH_MP P521_KPVT_VALID_DIG
    (ASSUME `p521_kpvt_valid kk m p d`))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[P521_KPVT_MULT; P521_KPVT_ALG;
               ARITH_RULE `a + 6 <= b ==> b - a - 1 + 1 = b - a`] THEN
  SUBGOAL_THEN `(m:num) - 1 - SUC r = m - 2 - r` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:num->num)(m - 1) - p(m - 2 - r) + r =
    (p(m - 1) - p(m - 1 - r) + r) + (p(m - 1 - r) - p(m - 2 - r)) /\
    p(m - 1) - p(m - 2 - r) + SUC r =
    SUC((p(m - 1) - p(m - 1 - r) + r) + (p(m - 1 - r) - p(m - 2 - r)))`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`p521_kpvt_B m p d r`,`b:int`) THEN
  SPEC_TAC(`(d:num->int)(m - 2 - r)`,`e:int`) THEN
  SPEC_TAC(`(p:num->num)(m - 1) - p(m - 1 - r) + r`,`x:num`) THEN
  SPEC_TAC(`(p:num->num)(m - 1 - r) - p(m - 2 - r)`,`g:num`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_ADD; ODD; GSYM NOT_EVEN] THEN
  ASM_CASES_TAC `EVEN x` THEN ASM_CASES_TAC `EVEN g` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The program built from a valid representation.                           *)
(* ------------------------------------------------------------------------- *)

let P521_KPVT_NOEXC_ARITH = prove
 (`!X e kk. &64 <= X /\ X + e <= &kk /\ abs e <= &31 /\ kk + 62 < n_521
            ==> ~((X == &0) (mod &n_521)) /\ ~((--X == &0) (mod &n_521)) /\
                ~((X == e) (mod &n_521)) /\ ~((--X == --e) (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((X == &0) (mod &n_521)) /\ ~((X - e == &0) (mod &n_521))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_CONG_0_DIVIDES] THEN
    UNDISCH_TAC `kk + 62 < n_521` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD] THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC P521_KP_NOT_DIVIDES THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    UNDISCH_TAC `~((X == &0) (mod &n_521))`;
    UNDISCH_TAC `~((X - e == &0) (mod &n_521))`;
    UNDISCH_TAC `~((X - e == &0) (mod &n_521))`] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN CONV_TAC INTEGER_RULE);;

let P521_KPVT_PROG = prove
 (`!flip kk m p d tp nrec rc trail ng.
        p521_kpvt_valid kk m p d /\ kk + 62 < n_521 /\
        p521_kpvt_prog flip m p d = (tp,nrec,rc,trail,ng)
        ==> p521_kpvt_ok tp nrec rc /\
            (!r. r < nrec ==> 5 <= FST(rc r)) /\
            (if ng then -- &1 else &1) * (-- &2) pow trail *
            p521_kpvt_c tp rc nrec =
            (if flip then --(&kk) else &kk)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[p521_kpvt_prog; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_KPVT_MONO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p521_kpvt_valid]) THEN
  REWRITE_TAC[p521_kpvt_ok; BETA_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P521_KPVT_IX_LE THEN
    MP_TAC(SPEC `(m:num) - 1` (MATCH_MP P521_KPVT_VALID_DIG
      (ASSUME `p521_kpvt_valid kk m p d`))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `(m:num) - 2 - r` (MATCH_MP P521_KPVT_VALID_DIG
      (ASSUME `p521_kpvt_valid kk m p d`))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[P521_KPVT_IX_LE] THEN
    MP_TAC(SPEC `r:num` (MATCH_MP P521_KPVT_C_FORM
      (ASSUME `p521_kpvt_valid kk m p d`))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(p:num->num)(m - 2 - r) + 6 <= p(m - 1 - r) /\
                  p(m - 1 - r) <= p(m - 1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(m:num) - 1 - r = (m - 2 - r) + 1` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[P521_KPVT_MULT; P521_KPVT_ALG;
                 ARITH_RULE `a + 6 <= b ==> b - a - 1 + 1 = b - a`] THEN
    MP_TAC(SPECL
     [`&2 pow ((p:num->num)(m - 1 - r) - p(m - 2 - r)) * p521_kpvt_B m p d r`;
      `(d:num->int)(m - 2 - r)`; `kk:num`] P521_KPVT_NOEXC_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPEC `r:num` (MATCH_MP P521_KPVT_B_POS
          (ASSUME `p521_kpvt_valid kk m p d`))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
        SUBGOAL_THEN `&64 <= &2 pow ((p:num->num)(m - 1 - r) - p(m - 2 - r))`
        MP_TAC THENL
         [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&2 pow 6` THEN
          CONJ_TAC THENL
           [CONV_TAC INT_REDUCE_CONV;
            MATCH_MP_TAC INT_POW_MONO THEN CONJ_TAC THENL
             [INT_ARITH_TAC; ASM_ARITH_TAC]];
          DISCH_TAC THEN
          SUBGOAL_THEN
           `&64 * &1 <= &2 pow ((p:num->num)(m - 1 - r) - p(m - 2 - r)) *
                        p521_kpvt_B m p d r`
          MP_TAC THENL
           [MATCH_MP_TAC INT_LE_MUL2 THEN ASM_INT_ARITH_TAC; INT_ARITH_TAC]];
        MP_TAC(SPEC `SUC r` (MATCH_MP P521_KPVT_B_LE
          (ASSUME `p521_kpvt_valid kk m p d`))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[p521_kpvt_B]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:num->num)(m - 1) - p(m - 2 - r) + r =
      (p(m - 1) - p(m - 1 - r) + r) + (p(m - 1 - r) - p(m - 2 - r))`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`&2 pow ((p:num->num)(m - 1 - r) - p(m - 2 - r)) *
              p521_kpvt_B m p d r`,`X:int`) THEN
    SPEC_TAC(`(d:num->int)(m - 2 - r)`,`e:int`) THEN
    SPEC_TAC(`(p:num->num)(m - 1) - p(m - 1 - r) + r`,`x:num`) THEN
    SPEC_TAC(`(p:num->num)(m - 1 - r) - p(m - 2 - r)`,`g:num`) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ODD_ADD; GSYM NOT_EVEN] THEN
    ASM_CASES_TAC `EVEN x` THEN ASM_CASES_TAC `EVEN g` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `(m:num) - 2 - r` (MATCH_MP P521_KPVT_VALID_GAP
      (ASSUME `p521_kpvt_valid kk m p d`))) THEN
    SUBGOAL_THEN `(m:num) - 2 - r + 1 = m - 1 - r` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `(m:num) - 1` (MATCH_MP P521_KPVT_C_FORM
    (ASSUME `p521_kpvt_valid kk m p d`))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC `(m:num) - 1` (MATCH_MP P521_KPVT_B_IDENT
    (ASSUME `p521_kpvt_valid kk m p d`))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_REFL; p521_kpvt_low; INT_ADD_RID] THEN DISCH_TAC THEN
  REWRITE_TAC[P521_KPVT_ALG] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:num->num) 0 <= p(m - 1)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:num->num)(m - 1) + (m - 1) = (p(m - 1) - p 0 + (m - 1)) + p 0`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`(p:num->num)(m - 1) - p 0 + (m - 1)`,`x:num`) THEN
  SPEC_TAC(`(p:num->num) 0`,`y:num`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_ADD; GSYM NOT_EVEN] THEN
  ASM_CASES_TAC `EVEN x` THEN ASM_CASES_TAC `EVEN y` THEN
  ASM_CASES_TAC `flip:bool` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end-to-end VT theorem: for 0 < k < n and any valid representation of *)
(* kk (as the dmul's recoder writes), the result represents k P.            *)
(* ------------------------------------------------------------------------- *)

let P521_KPVT_KK_BOUND = prove
 (`!k. k < n_521 ==> p521_kpvt_kk k + 62 < n_521`,
  GEN_TAC THEN REWRITE_TAC[p521_kpvt_kk; p521_kpvt_flip; n_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P521_KPVT_RESULT = prove
 (`!P Xi Yi Zi k m p d X Y Z.
        P IN group_carrier p521_group /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
          (Xi rem &p_521,Yi rem &p_521,Zi rem &p_521) = P /\
        k < n_521 /\
        p521_kpvt_valid (p521_kpvt_kk k) m p d /\
        (X == FST(p521_kpvt_result Xi Yi Zi
                   (p521_kpvt_prog (p521_kpvt_flip k) m p d))) (mod &p_521) /\
        (Y == FST(SND(p521_kpvt_result Xi Yi Zi
                   (p521_kpvt_prog (p521_kpvt_flip k) m p d)))) (mod &p_521) /\
        (Z == SND(SND(p521_kpvt_result Xi Yi Zi
                   (p521_kpvt_prog (p521_kpvt_flip k) m p d)))) (mod &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
              (X rem &p_521,Y rem &p_521,Z rem &p_521) =
            group_pow p521_group P k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?tp nrec rc trail ng.
       p521_kpvt_prog (p521_kpvt_flip k) m p d = (tp,nrec,rc,trail,ng)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(p521_kpvt_prog (p521_kpvt_flip k) m p d)`;
      `FST(SND(p521_kpvt_prog (p521_kpvt_flip k) m p d))`;
      `FST(SND(SND(p521_kpvt_prog (p521_kpvt_flip k) m p d)))`;
      `FST(SND(SND(SND(p521_kpvt_prog (p521_kpvt_flip k) m p d))))`;
      `SND(SND(SND(SND(p521_kpvt_prog (p521_kpvt_flip k) m p d))))`] THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p521_kpvt_flip k`; `p521_kpvt_kk k`; `m:num`; `p:num->num`;
                `d:num->int`; `tp:num#bool`; `nrec:num`;
                `rc:num->num#num#bool`; `trail:num`; `ng:bool`]
    P521_KPVT_PROG) THEN
  ASM_SIMP_TAC[P521_KPVT_KK_BOUND] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Xi:int`; `Yi:int`; `Zi:int`;
                `tp:num#bool`; `nrec:num`; `rc:num->num#num#bool`;
                `trail:num`; `ng:bool`; `X:int`; `Y:int`; `Z:int`]
    P521_KPVT_GENERIC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `p521_kpvt_prog (p521_kpvt_flip k) m p d = (tp,nrec,rc,trail,ng)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_CASES_TAC `P:(int#int)option = NONE` THENL
   [ASM_REWRITE_TAC[GSYM P521_KP_GROUP_ID; GROUP_ZPOW_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_KP_ZPOW_EQ] THEN
  REWRITE_TAC[p521_kpvt_kk] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The words of a program as the dmul's recoder writes them and kpvt reads  *)
(* them (j < 5 + 3 * nrec): the top x and n/m offsets into the table (entry *)
(* i at 320 i: x, n, m = -n, l), nrec, trail, the negation flag, then per   *)
(* record g1 and the x and n/m offsets.                                      *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

let p521_kpvt_word = new_definition
 `p521_kpvt_word (tp:num#bool,nrec:num,rc:num->num#num#bool,trail:num,ng:bool) j =
    if j = 0 then 320 * FST tp
    else if j = 1 then 320 * FST tp + (if SND tp then 160 else 80)
    else if j = 2 then nrec
    else if j = 3 then trail
    else if j = 4 then (if ng then 1 else 0)
    else if (j - 5) MOD 3 = 0 then FST(rc((j - 5) DIV 3))
    else if (j - 5) MOD 3 = 1 then 320 * FST(SND(rc((j - 5) DIV 3)))
    else 320 * FST(SND(rc((j - 5) DIV 3))) +
         (if SND(SND(rc((j - 5) DIV 3))) then 160 else 80)`;;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The output z is 0 iff the result is the point at infinity.               *)
(* ------------------------------------------------------------------------- *)

let P521_KP_WEIER_NONE = prove
 (`!X Y Z. weierstrass_of_jacobian (integer_mod_ring p_521)
             (X rem &p_521,Y rem &p_521,Z rem &p_521) = NONE <=>
           (Z == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES;
              P521_KP_REM_ZERO] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

prioritize_num();;
