// Compiled from Linux 6.18.64: copyright Jason A. Donenfeld and the
// other authors of its files (see README.md), whose licences are
// GPL-2.0, GPL-2.0 OR MIT and GPL-2.0-or-later.
// SPDX-License-Identifier: GPL-2.0

// ----------------------------------------------------------------------------
// The code and read-only data of the WireGuard handshake (gcc 13, -O2)
//
// This is a transcription of the binary wireguard.elf for x86-64 built by
// build.sh (see README.md), as it is loaded at the address 0x400000 that it
// is linked for: its bytes from that address up to the end of the read-only
// data, which are its first two loaded segments and the start of the third,
// with the padding between them. The ELF header and dynamic linking
// information at the start, the padding and the read-only data are given as
// data, while the procedure linkage table and the code are given as
// instructions. The instructions that the assembler would encode
// differently, or not accept in the form that the disassembler shows, are
// given as bytes. The labels are named after the addresses in the binary.
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(wireguard_gcc13_O2)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(wireguard_gcc13_O2)
        .text

S2N_BN_SYMBOL(wireguard_gcc13_O2):

// ELF header and dynamic linking information, and padding
// (0x400000 to 0x401000)

        .quad   0x00010102464c457f
        .quad   0x0000000000000000
        .quad   0x00000001003e0002
        .quad   0x0000000000000000
        .quad   0x0000000000000040
        .quad   0x000000000000aa80
        .quad   0x0038004000000000
        .quad   0x0014001500400007
        .quad   0x0000000400000001
        .quad   0x0000000000000000
        .quad   0x0000000000400000
        .quad   0x0000000000400000
        .quad   0x0000000000000b60
        .quad   0x0000000000000b60
        .quad   0x0000000000001000
        .quad   0x0000000500000001
        .quad   0x0000000000001000
        .quad   0x0000000000401000
        .quad   0x0000000000401000
        .quad   0x0000000000005db1
        .quad   0x0000000000005db1
        .quad   0x0000000000001000
        .quad   0x0000000400000001
        .quad   0x0000000000007000
        .quad   0x0000000000407000
        .quad   0x0000000000407000
        .quad   0x0000000000000148
        .quad   0x0000000000000148
        .quad   0x0000000000001000
        .quad   0x0000000600000001
        .quad   0x0000000000007ec8
        .quad   0x0000000000408ec8
        .quad   0x0000000000408ec8
        .quad   0x00000000000012b8
        .quad   0x0000000000004138
        .quad   0x0000000000001000
        .quad   0x0000000600000002
        .quad   0x0000000000007ec8
        .quad   0x0000000000408ec8
        .quad   0x0000000000408ec8
        .quad   0x0000000000000120
        .quad   0x0000000000000120
        .quad   0x0000000000000008
        .quad   0x000000066474e551
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000010
        .quad   0x000000046474e552
        .quad   0x0000000000007ec8
        .quad   0x0000000000408ec8
        .quad   0x0000000000408ec8
        .quad   0x0000000000000138
        .quad   0x0000000000000138
        .quad   0x0000000000000001
        .quad   0x0000002300000011
        .quad   0x0000001900000017
        .quad   0x0000000200000021
        .quad   0x0000001d00000000
        .quad   0x0000001f00000000
        .quad   0x0000000e00000004
        .quad   0x0000002000000000
        .quad   0x0000001b0000001c
        .quad   0x0000002200000013
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000300000000
        .quad   0x0000000000000005
        .quad   0x000000000000000a
        .quad   0x000000090000000b
        .quad   0x0000000f00000007
        .quad   0x0000001100000008
        .quad   0x000000010000000c
        .quad   0x0000000600000000
        .quad   0x0000000000000015
        .quad   0x0000001400000000
        .quad   0x000000120000001a
        .quad   0x0000001000000016
        .quad   0x0000000d00000000
        .quad   0x000000180000001e
        .quad   0x0000000100000001
        .quad   0x0000000000000001
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000005d
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000008e
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001cf
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001b7
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000013e
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000178
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001a3
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000f4
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000ab
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001be
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000122
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000b6
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000001
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000018f
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000012d
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000006a
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000e7
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000007f
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000011
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000020
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000155
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000134
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001e4
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000102
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000c4
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000169
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001ed
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000000db
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001ff
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000027
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000030
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001200000046
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x00000012000001c7
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x000000120000010f
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x735f656572666b00
        .quad   0x6576697469736e65
        .quad   0x79706f635f677300
        .quad   0x007265666675625f
        .quad   0x73007465736d656d
        .quad   0x0073746e656e5f67
        .quad   0x726f665f74696177
        .quad   0x5f6d6f646e61725f
        .quad   0x5f5f007365747962
        .quad   0x636f6c6c616d766b
        .quad   0x6f6e5f65646f6e5f
        .quad   0x695f5f00666f7270
        .quad   0x657377725f74696e
        .quad   0x61636f6c5f5f006d
        .quad   0x616e655f68625f6c
        .quad   0x730070695f656c62
        .quad   0x5f726574696d5f67
        .quad   0x746b007472617473
        .quad   0x5f7465675f656d69
        .quad   0x775f657372616f63
        .quad   0x7366666f5f687469
        .quad   0x5f6e776f64007465
        .quad   0x6773006574697277
        .quad   0x735f726574696d5f
        .quad   0x6d6b5f5f00706f74
        .quad   0x61635f636f6c6c61
        .quad   0x72706f6e5f656863
        .quad   0x65705f677700666f
        .quad   0x5f007475705f7265
        .quad   0x695f786574756d5f
        .quad   0x6d5f67730074696e
        .quad   0x78656e5f72657469
        .quad   0x5f786574756d0074
        .quad   0x63006b636f6c6e75
        .quad   0x3135353265767275
        .quad   0x6972656e65675f39
        .quad   0x5f786574756d0063
        .quad   0x6d656d006b636f6c
        .quad   0x6e776f6400706d63
        .quad   0x677700646165725f
        .quad   0x65675f726565705f
        .quad   0x5f656279616d5f74
        .quad   0x735f5f006f72657a
        .quad   0x755f687361687069
        .quad   0x64656e67696c616e
        .quad   0x6e61725f74656700
        .quad   0x003233755f6d6f64
        .quad   0x746e756f63666572
        .quad   0x61735f6e7261775f
        .quad   0x6b00657461727574
        .quad   0x7465675f656d6974
        .quad   0x73745f6c6165725f
        .quad   0x5f7761725f003436
        .quad   0x6c6e755f6e697073
        .quad   0x6d0068625f6b636f
        .quad   0x7075007970636d65
        .quad   0x750065746972775f
        .quad   0x7700646165725f70
        .quad   0x696c657461725f67
        .quad   0x6c615f726574696d
        .quad   0x6c6c616300776f6c
        .quad   0x61725f007563725f
        .quad   0x6c5f6e6970735f77
        .quad   0x670068625f6b636f
        .quad   0x6f646e61725f7465
        .quad   0x0073657479625f6d
        .quad   0x656e72656b62696c
        .quad   0x2e73627574735f6c
        .quad   0x0000000000006f73
        .quad   0x0000000000409000
        .quad   0x0000000100000007
        .quad   0x0000000000000000
        .quad   0x0000000000409008
        .quad   0x0000000200000007
        .quad   0x0000000000000000
        .quad   0x0000000000409010
        .quad   0x0000000300000007
        .quad   0x0000000000000000
        .quad   0x0000000000409018
        .quad   0x0000000400000007
        .quad   0x0000000000000000
        .quad   0x0000000000409020
        .quad   0x0000000500000007
        .quad   0x0000000000000000
        .quad   0x0000000000409028
        .quad   0x0000000600000007
        .quad   0x0000000000000000
        .quad   0x0000000000409030
        .quad   0x0000000700000007
        .quad   0x0000000000000000
        .quad   0x0000000000409038
        .quad   0x0000000800000007
        .quad   0x0000000000000000
        .quad   0x0000000000409040
        .quad   0x0000000900000007
        .quad   0x0000000000000000
        .quad   0x0000000000409048
        .quad   0x0000000a00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409050
        .quad   0x0000000b00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409058
        .quad   0x0000000c00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409060
        .quad   0x0000000d00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409068
        .quad   0x0000000e00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409070
        .quad   0x0000000f00000007
        .quad   0x0000000000000000
        .quad   0x0000000000409078
        .quad   0x0000001000000007
        .quad   0x0000000000000000
        .quad   0x0000000000409080
        .quad   0x0000001100000007
        .quad   0x0000000000000000
        .quad   0x0000000000409088
        .quad   0x0000001200000007
        .quad   0x0000000000000000
        .quad   0x0000000000409090
        .quad   0x0000001300000007
        .quad   0x0000000000000000
        .quad   0x0000000000409098
        .quad   0x0000001400000007
        .quad   0x0000000000000000
        .quad   0x00000000004090a0
        .quad   0x0000001500000007
        .quad   0x0000000000000000
        .quad   0x00000000004090a8
        .quad   0x0000001600000007
        .quad   0x0000000000000000
        .quad   0x00000000004090b0
        .quad   0x0000001700000007
        .quad   0x0000000000000000
        .quad   0x00000000004090b8
        .quad   0x0000001800000007
        .quad   0x0000000000000000
        .quad   0x00000000004090c0
        .quad   0x0000001900000007
        .quad   0x0000000000000000
        .quad   0x00000000004090c8
        .quad   0x0000001a00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090d0
        .quad   0x0000001b00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090d8
        .quad   0x0000001c00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090e0
        .quad   0x0000001d00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090e8
        .quad   0x0000001e00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090f0
        .quad   0x0000001f00000007
        .quad   0x0000000000000000
        .quad   0x00000000004090f8
        .quad   0x0000002000000007
        .quad   0x0000000000000000
        .quad   0x0000000000409100
        .quad   0x0000002100000007
        .quad   0x0000000000000000
        .quad   0x0000000000409108
        .quad   0x0000002200000007
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000

// The procedure linkage table and the code (0x401000 to 0x406db1)

// .plt

L401000:
        push    QWORD PTR [rip+0x7fea]  // 408ff0 <_GLOBAL_OFFSET_TABLE_+0x8>
        jmp     QWORD PTR [rip+0x7fec]  // 408ff8 <_GLOBAL_OFFSET_TABLE_+0x10>
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00
L401010:
        jmp     QWORD PTR [rip+0x7fea]  // 409000 <__init_rwsem>
        // push 0x0
        .byte   0x68,0x00,0x00,0x00,0x00
        {disp32} jmp     L401000
L401020:
        jmp     QWORD PTR [rip+0x7fe2]  // 409008 <ktime_get_coarse_with_offset>
        // push 0x1
        .byte   0x68,0x01,0x00,0x00,0x00
        {disp32} jmp     L401000
L401030:
        jmp     QWORD PTR [rip+0x7fda]  // 409010 <wg_ratelimiter_allow>
        // push 0x2
        .byte   0x68,0x02,0x00,0x00,0x00
        {disp32} jmp     L401000
L401040:
        jmp     QWORD PTR [rip+0x7fd2]  // 409018 <memcpy>
        // push 0x3
        .byte   0x68,0x03,0x00,0x00,0x00
        {disp32} jmp     L401000
L401050:
        jmp     QWORD PTR [rip+0x7fca]  // 409020 <wg_peer_get_maybe_zero>
        // push 0x4
        .byte   0x68,0x04,0x00,0x00,0x00
        {disp32} jmp     L401000
L401060:
        jmp     QWORD PTR [rip+0x7fc2]  // 409028 <refcount_warn_saturate>
        // push 0x5
        .byte   0x68,0x05,0x00,0x00,0x00
        {disp32} jmp     L401000
L401070:
        jmp     QWORD PTR [rip+0x7fba]  // 409030 <_raw_spin_unlock_bh>
        // push 0x6
        .byte   0x68,0x06,0x00,0x00,0x00
        {disp32} jmp     L401000
L401080:
        jmp     QWORD PTR [rip+0x7fb2]  // 409038 <sg_miter_next>
        // push 0x7
        .byte   0x68,0x07,0x00,0x00,0x00
        {disp32} jmp     L401000
L401090:
        jmp     QWORD PTR [rip+0x7faa]  // 409040 <down_write>
        // push 0x8
        .byte   0x68,0x08,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010a0:
        jmp     QWORD PTR [rip+0x7fa2]  // 409048 <up_write>
        // push 0x9
        .byte   0x68,0x09,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010b0:
        jmp     QWORD PTR [rip+0x7f9a]  // 409050 <mutex_lock>
        // push 0xa
        .byte   0x68,0x0a,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010c0:
        jmp     QWORD PTR [rip+0x7f92]  // 409058 <sg_miter_stop>
        // push 0xb
        .byte   0x68,0x0b,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010d0:
        jmp     QWORD PTR [rip+0x7f8a]  // 409060 <kfree_sensitive>
        // push 0xc
        .byte   0x68,0x0c,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010e0:
        jmp     QWORD PTR [rip+0x7f82]  // 409068 <ktime_get_real_ts64>
        // push 0xd
        .byte   0x68,0x0d,0x00,0x00,0x00
        {disp32} jmp     L401000
L4010f0:
        jmp     QWORD PTR [rip+0x7f7a]  // 409070 <memcmp>
        // push 0xe
        .byte   0x68,0x0e,0x00,0x00,0x00
        {disp32} jmp     L401000
L401100:
        jmp     QWORD PTR [rip+0x7f72]  // 409078 <__local_bh_enable_ip>
        // push 0xf
        .byte   0x68,0x0f,0x00,0x00,0x00
        {disp32} jmp     L401000
L401110:
        jmp     QWORD PTR [rip+0x7f6a]  // 409080 <__mutex_init>
        // push 0x10
        .byte   0x68,0x10,0x00,0x00,0x00
        {disp32} jmp     L401000
L401120:
        jmp     QWORD PTR [rip+0x7f62]  // 409088 <sg_miter_start>
        // push 0x11
        .byte   0x68,0x11,0x00,0x00,0x00
        {disp32} jmp     L401000
L401130:
        jmp     QWORD PTR [rip+0x7f5a]  // 409090 <sg_copy_buffer>
        // push 0x12
        .byte   0x68,0x12,0x00,0x00,0x00
        {disp32} jmp     L401000
L401140:
        jmp     QWORD PTR [rip+0x7f52]  // 409098 <memset>
        // push 0x13
        .byte   0x68,0x13,0x00,0x00,0x00
        {disp32} jmp     L401000
L401150:
        jmp     QWORD PTR [rip+0x7f4a]  // 4090a0 <__siphash_unaligned>
        // push 0x14
        .byte   0x68,0x14,0x00,0x00,0x00
        {disp32} jmp     L401000
L401160:
        jmp     QWORD PTR [rip+0x7f42]  // 4090a8 <down_read>
        // push 0x15
        .byte   0x68,0x15,0x00,0x00,0x00
        {disp32} jmp     L401000
L401170:
        jmp     QWORD PTR [rip+0x7f3a]  // 4090b0 <call_rcu>
        // push 0x16
        .byte   0x68,0x16,0x00,0x00,0x00
        {disp32} jmp     L401000
L401180:
        jmp     QWORD PTR [rip+0x7f32]  // 4090b8 <mutex_unlock>
        // push 0x17
        .byte   0x68,0x17,0x00,0x00,0x00
        {disp32} jmp     L401000
L401190:
        jmp     QWORD PTR [rip+0x7f2a]  // 4090c0 <__kmalloc_cache_noprof>
        // push 0x18
        .byte   0x68,0x18,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011a0:
        jmp     QWORD PTR [rip+0x7f22]  // 4090c8 <get_random_u32>
        // push 0x19
        .byte   0x68,0x19,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011b0:
        jmp     QWORD PTR [rip+0x7f1a]  // 4090d0 <_raw_spin_lock_bh>
        // push 0x1a
        .byte   0x68,0x1a,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011c0:
        jmp     QWORD PTR [rip+0x7f12]  // 4090d8 <wg_peer_put>
        // push 0x1b
        .byte   0x68,0x1b,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011d0:
        jmp     QWORD PTR [rip+0x7f0a]  // 4090e0 <get_random_bytes>
        // push 0x1c
        .byte   0x68,0x1c,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011e0:
        jmp     QWORD PTR [rip+0x7f02]  // 4090e8 <sg_nents>
        // push 0x1d
        .byte   0x68,0x1d,0x00,0x00,0x00
        {disp32} jmp     L401000
L4011f0:
        jmp     QWORD PTR [rip+0x7efa]  // 4090f0 <wait_for_random_bytes>
        // push 0x1e
        .byte   0x68,0x1e,0x00,0x00,0x00
        {disp32} jmp     L401000
L401200:
        jmp     QWORD PTR [rip+0x7ef2]  // 4090f8 <__kvmalloc_node_noprof>
        // push 0x1f
        .byte   0x68,0x1f,0x00,0x00,0x00
        {disp32} jmp     L401000
L401210:
        jmp     QWORD PTR [rip+0x7eea]  // 409100 <up_read>
        // push 0x20
        .byte   0x68,0x20,0x00,0x00,0x00
        {disp32} jmp     L401000
L401220:
        jmp     QWORD PTR [rip+0x7ee2]  // 409108 <curve25519_generic>
        // push 0x21
        .byte   0x68,0x21,0x00,0x00,0x00
        {disp32} jmp     L401000

// handshake_zero (0xb3 bytes)

L401230:
        mov     QWORD PTR [rdi+0x38],0x0
        mov     QWORD PTR [rdi+0x40],0x0
        mov     QWORD PTR [rdi+0x48],0x0
        mov     QWORD PTR [rdi+0x50],0x0
        mov     QWORD PTR [rdi+0x78],0x0
        mov     QWORD PTR [rdi+0x80],0x0
        mov     QWORD PTR [rdi+0x88],0x0
        mov     QWORD PTR [rdi+0x90],0x0
        mov     QWORD PTR [rdi+0xd8],0x0
        mov     QWORD PTR [rdi+0xe0],0x0
        mov     QWORD PTR [rdi+0xe8],0x0
        mov     QWORD PTR [rdi+0xf0],0x0
        mov     QWORD PTR [rdi+0xf8],0x0
        mov     QWORD PTR [rdi+0x100],0x0
        mov     QWORD PTR [rdi+0x108],0x0
        mov     QWORD PTR [rdi+0x110],0x0
        mov     DWORD PTR [rdi+0x124],0x0
        mov     DWORD PTR [rdi+0x20],0x0
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// keypair_free_rcu (0xc bytes)

L4012f0:
        sub     rdi,0x4a8
        {disp32} jmp     L4010d0
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// blake2s.constprop.0 (0x88 bytes)

L401300:
        push    rbx
        xor     eax,eax
        mov     ecx,0xf
        mov     edx,0x25
        mov     rsi,0x4070a0
        sub     rsp,0x78
        mov     rbx,rsp
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,rbx
        movabs  rax,0xbb67ae856b08e647
        mov     QWORD PTR [rsp],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x10],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x18],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x70],rax
        call    L405300
        mov     rdi,rbx
        mov     rsi,0x409120
        call    L4053b0
        add     rsp,0x78
        pop     rbx
        ret
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// mix_hash (0xa1 bytes)

L401390:
        push    r13
        xor     eax,eax
        mov     ecx,0xf
        mov     r13,rdx
        push    r12
        mov     edx,0x20
        mov     r12,rsi
        push    rbp
        mov     rbp,rdi
        push    rbx
        mov     rsi,rbp
        sub     rsp,0x78
        mov     rbx,rsp
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,rbx
        movabs  rax,0xbb67ae856b08e647
        mov     QWORD PTR [rsp],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x10],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x18],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x70],rax
        call    L405300
        mov     rdx,r13
        mov     rsi,r12
        mov     rdi,rbx
        call    L405300
        mov     rsi,rbp
        mov     rdi,rbx
        call    L4053b0
        add     rsp,0x78
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// handshake_init (0x69 bytes)

L401440:
        mov     rax,rdi
        mov     rdi,rsi
        mov     rsi,rdx
        mov     rdx,QWORD PTR [rip+0x7cf0]  // 409140 <handshake_init_hash>
        mov     QWORD PTR [rdi],rdx
        mov     rdx,QWORD PTR [rip+0x7cee]  // 409148 <handshake_init_hash+0x8>
        mov     QWORD PTR [rdi+0x8],rdx
        mov     rdx,QWORD PTR [rip+0x7ceb]  // 409150 <handshake_init_hash+0x10>
        mov     QWORD PTR [rdi+0x10],rdx
        mov     rdx,QWORD PTR [rip+0x7ce8]  // 409158 <handshake_init_hash+0x18>
        mov     QWORD PTR [rdi+0x18],rdx
        mov     rdx,QWORD PTR [rip+0x7ca5]  // 409120 <handshake_init_chaining_key>
        mov     QWORD PTR [rax],rdx
        mov     rdx,QWORD PTR [rip+0x7ca3]  // 409128 <handshake_init_chaining_key+0x8>
        mov     QWORD PTR [rax+0x8],rdx
        mov     rdx,QWORD PTR [rip+0x7ca0]  // 409130 <handshake_init_chaining_key+0x10>
        mov     QWORD PTR [rax+0x10],rdx
        mov     rdx,QWORD PTR [rip+0x7c9d]  // 409138 <handshake_init_chaining_key+0x18>
        mov     QWORD PTR [rax+0x18],rdx
        mov     edx,0x20
        {disp32} jmp     L401390
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00

// hmac.constprop.0 (0x254 bytes)

L4014b0:
        push    r15
        xor     eax,eax
        mov     r15,rdi
        push    r14
        push    r13
        mov     r13,rcx
        mov     ecx,0xf
        push    r12
        mov     r12,rsi
        push    rbp
        push    rbx
        sub     rsp,0xd8
        lea     rbp,[rsp+0x60]
        lea     r14,[rsp+0x20]
        mov     QWORD PTR [rsp+0x40],0x0
        mov     rdi,rbp
        mov     rbx,r14
        mov     QWORD PTR [rsp+0x48],0x0
        rep     stos QWORD PTR es:[rdi],rax
        mov     rax,QWORD PTR [rdx]
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x20],rax
        mov     rax,QWORD PTR [rdx+0x8]
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x28],rax
        mov     rax,QWORD PTR [rdx+0x10]
        mov     QWORD PTR [rsp+0x8],0x0
        mov     QWORD PTR [rsp+0x30],rax
        mov     rax,QWORD PTR [rdx+0x18]
        movabs  rdx,0x3636363636363636
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x38],rax
        mov     rax,r14
L40155b:
        xor     QWORD PTR [rax],rdx
        add     rax,0x8
        cmp     rbp,rax
        jne     L40155b
        movabs  rax,0xbb67ae856b08e647
        mov     edx,0x40
        mov     rsi,r14
        mov     rdi,rbp
        mov     QWORD PTR [rsp+0x60],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x68],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x70],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x78],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0xd0],rax
        mov     QWORD PTR [rsp+0x80],0x0
        mov     QWORD PTR [rsp+0x88],0x0
        call    L405300
        mov     rsi,r12
        mov     rdx,r13
        mov     rdi,rbp
        call    L405300
        mov     rdi,rbp
        mov     r12,rsp
        mov     rsi,r12
        call    L4053b0
        movabs  rax,0x6a6a6a6a6a6a6a6a
L401603:
        xor     QWORD PTR [rbx],rax
        add     rbx,0x8
        cmp     rbp,rbx
        jne     L401603
        movabs  rax,0xbb67ae856b08e647
        mov     rsi,r14
        mov     rdi,rbp
        mov     edx,0x40
        mov     QWORD PTR [rsp+0x60],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x68],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x70],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x78],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0xd0],rax
        mov     QWORD PTR [rsp+0x80],0x0
        mov     QWORD PTR [rsp+0x88],0x0
        call    L405300
        mov     edx,0x20
        mov     rsi,r12
        mov     rdi,rbp
        call    L405300
        mov     rdi,rbp
        mov     rsi,r12
        call    L4053b0
        mov     rax,QWORD PTR [rsp]
        mov     rdi,r14
        mov     ecx,0x8
        mov     QWORD PTR [r15],rax
        mov     rax,QWORD PTR [rsp+0x8]
        mov     QWORD PTR [r15+0x8],rax
        mov     rax,QWORD PTR [rsp+0x10]
        mov     QWORD PTR [r15+0x10],rax
        mov     rax,QWORD PTR [rsp+0x18]
        mov     QWORD PTR [r15+0x18],rax
        xor     eax,eax
        rep     stos QWORD PTR es:[rdi],rax
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x8],0x0
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rsp+0x18],0x0
        add     rsp,0xd8
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// kdf.constprop.0 (0x1d1 bytes)

L401710:
        push    r15
        mov     r15,rdi
        push    r14
        mov     r14,r8
        push    r13
        push    r12
        mov     r12,rdx
        push    rbp
        push    rbx
        mov     rbx,rsi
        mov     rsi,rcx
        sub     rsp,0x50
        lea     rbp,[rsp+0xf]
        mov     rcx,QWORD PTR [rsp+0x88]
        mov     QWORD PTR [rsp],r9
        lea     r13,[rsp+0x2f]
        mov     rdx,QWORD PTR [rsp+0x90]
        mov     rdi,rbp
        mov     QWORD PTR [rsp+0x2f],0x0
        mov     QWORD PTR [rsp+0x37],0x0
        mov     QWORD PTR [rsp+0x3f],0x0
        mov     QWORD PTR [rsp+0x47],0x0
        mov     BYTE PTR [rsp+0x4f],0x0
        mov     QWORD PTR [rsp+0xf],0x0
        mov     QWORD PTR [rsp+0x17],0x0
        mov     QWORD PTR [rsp+0x1f],0x0
        mov     QWORD PTR [rsp+0x27],0x0
        call    L4014b0
        test    r15,r15
        jne     L401801
L4017a5:
        mov     QWORD PTR [rsp+0xf],0x0
        mov     QWORD PTR [rsp+0x17],0x0
        mov     QWORD PTR [rsp+0x1f],0x0
        mov     QWORD PTR [rsp+0x27],0x0
        mov     QWORD PTR [rsp+0x2f],0x0
        mov     QWORD PTR [rsp+0x37],0x0
        mov     QWORD PTR [rsp+0x3f],0x0
        mov     QWORD PTR [rsp+0x47],0x0
        mov     BYTE PTR [rsp+0x4f],0x0
        add     rsp,0x50
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L401801:
        mov     rdx,rbp
        mov     ecx,0x1
        mov     rsi,r13
        mov     rdi,r13
        mov     BYTE PTR [rsp+0x2f],0x1
        call    L4014b0
        mov     rdx,QWORD PTR [rsp+0x2f]
        mov     QWORD PTR [r15],rdx
        mov     rdx,QWORD PTR [rsp+0x37]
        mov     QWORD PTR [r15+0x8],rdx
        mov     rdx,QWORD PTR [rsp+0x3f]
        mov     QWORD PTR [r15+0x10],rdx
        mov     rdx,QWORD PTR [rsp+0x47]
        mov     QWORD PTR [r15+0x18],rdx
        test    rbx,rbx
        {disp32} je      L4017a5
        test    r14,r14
        {disp32} je      L4017a5
        mov     ecx,0x21
        mov     rdx,rbp
        mov     rsi,r13
        mov     rdi,r13
        mov     BYTE PTR [rsp+0x4f],0x2
        call    L4014b0
        mov     rax,QWORD PTR [rsp+0x2f]
        mov     QWORD PTR [rbx],rax
        mov     rax,QWORD PTR [rsp+0x37]
        mov     QWORD PTR [rbx+0x8],rax
        mov     rax,QWORD PTR [rsp+0x3f]
        mov     QWORD PTR [rbx+0x10],rax
        mov     rax,QWORD PTR [rsp+0x47]
        mov     QWORD PTR [rbx+0x18],rax
        test    r12,r12
        {disp32} je      L4017a5
        cmp     QWORD PTR [rsp],0x0
        {disp32} je      L4017a5
        mov     ecx,0x21
        mov     rdx,rbp
        mov     rsi,r13
        mov     rdi,r13
        mov     BYTE PTR [rsp+0x4f],0x3
        call    L4014b0
        mov     rax,QWORD PTR [rsp+0x2f]
        mov     QWORD PTR [r12],rax
        mov     rax,QWORD PTR [rsp+0x37]
        mov     QWORD PTR [r12+0x8],rax
        mov     rax,QWORD PTR [rsp+0x3f]
        mov     QWORD PTR [r12+0x10],rax
        mov     rax,QWORD PTR [rsp+0x47]
        mov     QWORD PTR [r12+0x18],rax
        {disp32} jmp     L4017a5
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// mix_dh (0x9a bytes)

L4018f0:
        push    r13
        push    r12
        mov     r12,rsi
        mov     rsi,rdx
        mov     rdx,rcx
        push    rbp
        mov     rbp,rdi
        push    rbx
        sub     rsp,0x20
        mov     r13,rsp
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x8],0x0
        mov     rdi,r13
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rsp+0x18],0x0
        call    L406b40
        mov     ebx,eax
        test    al,al
        je      L40197d
        push    rbp
        xor     r9d,r9d
        mov     r8d,0x20
        mov     rcx,r13
        push    0x20
        xor     edx,edx
        mov     rsi,r12
        mov     rdi,rbp
        call    L401710
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        mov     rsp,r13
L40197d:
        add     rsp,0x20
        mov     eax,ebx
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        ret
        // nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x0f,0x1f,0x44,0x00,0x00

// message_ephemeral (0x5b bytes)

L401990:
        mov     rax,rdi
        push    rbp
        mov     rdi,rcx
        mov     rbp,rdx
        push    rbx
        mov     rbx,rsi
        cmp     rax,rsi
        je      L4019c1
        mov     rdx,QWORD PTR [rsi]
        mov     QWORD PTR [rax],rdx
        mov     rdx,QWORD PTR [rsi+0x8]
        mov     QWORD PTR [rax+0x8],rdx
        mov     rdx,QWORD PTR [rsi+0x10]
        mov     QWORD PTR [rax+0x10],rdx
        mov     rdx,QWORD PTR [rsi+0x18]
        mov     QWORD PTR [rax+0x18],rdx
L4019c1:
        mov     rsi,rbx
        mov     edx,0x20
        call    L401390
        mov     rcx,rbx
        xor     edx,edx
        mov     rdi,rbp
        push    rbp
        xor     r9d,r9d
        xor     r8d,r8d
        xor     esi,esi
        push    0x20
        call    L401710
        pop     rax
        pop     rdx
        pop     rbx
        pop     rbp
        ret
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// wg_noise_precompute_static_static (0x83 bytes)

L4019f0:
        push    r12
        lea     r12,[rdi+0x218]
        push    rbp
        push    rbx
        mov     rbx,rdi
        mov     rdi,r12
        call    L401090
        mov     rsi,QWORD PTR [rbx+0x120]
        cmp     BYTE PTR [rsi+0x68],0x0
        jne     L401a49
        lea     rbp,[rbx+0x188]
L401a1a:
        mov     QWORD PTR [rbx+0x188],0x0
        mov     rdi,r12
        mov     QWORD PTR [rbp+0x8],0x0
        mov     QWORD PTR [rbp+0x10],0x0
        mov     QWORD PTR [rbp+0x18],0x0
        pop     rbx
        pop     rbp
        pop     r12
        {disp32} jmp     L4010a0
L401a49:
        lea     rbp,[rbx+0x188]
        add     rsi,0x20
        lea     rdx,[rbx+0x148]
        mov     rdi,rbp
        call    L406b40
        test    al,al
        je      L401a1a
        pop     rbx
        mov     rdi,r12
        pop     rbp
        pop     r12
        {disp32} jmp     L4010a0
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// wg_noise_handshake_init (0xd9 bytes)

L401a80:
        push    r14
        xor     eax,eax
        mov     r14,r8
        push    r13
        mov     r13,rsi
        mov     rsi,0x407000
        push    r12
        mov     r12,rcx
        push    rbp
        mov     rbp,rdx
        mov     rdx,0x40b020
        push    rbx
        mov     rbx,rdi
        add     rdi,0x8
        mov     QWORD PTR [rdi-0x8],0x0
        mov     rcx,rbx
        mov     QWORD PTR [rdi+0x140],0x0
        and     rdi,0xfffffffffffffff8
        sub     rcx,rdi
        add     ecx,0x150
        shr     ecx,0x3
        rep     stos QWORD PTR es:[rdi],rax
        lea     rdi,[rbx+0x128]
        call    L401010
        mov     DWORD PTR [rbx+0x18],0x1
        mov     QWORD PTR [rbx],r14
        mov     rdx,QWORD PTR [rbp+0x0]
        mov     QWORD PTR [rbx+0x58],rdx
        mov     rdx,QWORD PTR [rbp+0x8]
        mov     QWORD PTR [rbx+0x60],rdx
        mov     rdx,QWORD PTR [rbp+0x10]
        mov     QWORD PTR [rbx+0x68],rdx
        mov     rdx,QWORD PTR [rbp+0x18]
        mov     QWORD PTR [rbx+0x70],rdx
        test    r12,r12
        je      L401b3e
        mov     rdx,QWORD PTR [r12]
        mov     QWORD PTR [rbx+0xb8],rdx
        mov     rdx,QWORD PTR [r12+0x8]
        mov     QWORD PTR [rbx+0xc0],rdx
        mov     rdx,QWORD PTR [r12+0x10]
        mov     QWORD PTR [rbx+0xc8],rdx
        mov     rdx,QWORD PTR [r12+0x18]
        mov     QWORD PTR [rbx+0xd0],rdx
L401b3e:
        mov     QWORD PTR [rbx+0x30],r13
        mov     rdi,r14
        mov     DWORD PTR [rbx+0x20],0x0
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        {disp32} jmp     L4019f0
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00

// wg_noise_handshake_clear (0x3b bytes)

L401b60:
        push    rbp
        lea     rbp,[rdi+0x128]
        push    rbx
        mov     rbx,rdi
        mov     rdi,rbp
        call    L401090
        mov     rax,QWORD PTR [rbx]
        mov     rsi,rbx
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403e60
        mov     rdi,rbx
        call    L401230
        mov     rdi,rbp
        pop     rbx
        pop     rbp
        {disp32} jmp     L4010a0
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// wg_noise_keypair_put (0x79 bytes)

L401ba0:
        test    rdi,rdi
        je      L401c18
        push    rbx
        mov     rbx,rdi
        test    sil,sil
        jne     L401c01
L401bae:
        lea     rdi,[rbx+0x4a0]
        mov     eax,0xffffffff
        lock    xadd DWORD PTR [rbx+0x4a0],eax
        cmp     eax,0x1
        je      L401bcd
        test    eax,eax
        jle     L401bf6
        pop     rbx
        ret
L401bcd:
        mov     rax,QWORD PTR [rbx]
        mov     rsi,rbx
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403e60
        lea     rdi,[rbx+0x4a8]
        pop     rbx
        mov     rsi,0x4012f0
        {disp32} jmp     L401170
L401bf6:
        mov     esi,0x3
        pop     rbx
        {disp32} jmp     L401060
L401c01:
        mov     rax,QWORD PTR [rdi]
        mov     rsi,rbx
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403e60
        jmp     L401bae
L401c18:
        ret
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00

// wg_noise_keypair_get (0x42 bytes)

L401c20:
        test    rdi,rdi
        je      L401c5f
        push    rbx
        mov     rbx,rdi
        lea     rdi,[rdi+0x4a0]
        mov     edx,DWORD PTR [rbx+0x4a0]
L401c36:
        test    edx,edx
        je      L401c4e
        lea     ecx,[rdx+0x1]
        mov     eax,edx
        lock    cmpxchg DWORD PTR [rdi],ecx
        jne     L401c5b
        or      edx,ecx
        js      L401c52
L401c49:
        mov     rax,rbx
        pop     rbx
        ret
L401c4e:
        xor     eax,eax
        pop     rbx
        ret
L401c52:
        xor     esi,esi
        call    L401060
        jmp     L401c49
L401c5b:
        mov     edx,eax
        jmp     L401c36
L401c5f:
        xor     eax,eax
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// wg_noise_keypairs_clear (0x5b bytes)

L401c70:
        push    rbp
        lea     rbp,[rdi+0x18]
        push    rbx
        mov     rbx,rdi
        mov     rdi,rbp
        call    L4011b0
        mov     rdi,QWORD PTR [rbx+0x10]
        mov     esi,0x1
        mov     QWORD PTR [rbx+0x10],0x0
        call    L401ba0
        mov     rdi,QWORD PTR [rbx+0x8]
        mov     esi,0x1
        mov     QWORD PTR [rbx+0x8],0x0
        call    L401ba0
        mov     rdi,QWORD PTR [rbx]
        mov     QWORD PTR [rbx],0x0
        mov     esi,0x1
        call    L401ba0
        mov     rdi,rbp
        pop     rbx
        pop     rbp
        {disp32} jmp     L401070
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// wg_noise_expire_current_peer_keypairs (0x9f bytes)

L401cd0:
        push    r12
        lea     r12,[rdi+0xf0]
        push    rbp
        lea     rbp,[rdi+0x218]
        push    rbx
        mov     rbx,rdi
        mov     rdi,rbp
        call    L401090
        mov     rax,QWORD PTR [rbx+0xf0]
        mov     rsi,r12
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403e60
        mov     rdi,r12
        call    L401230
        mov     rdi,rbp
        lea     rbp,[rbx+0xa0]
        call    L4010a0
        mov     edi,0x1
        call    L401020
        mov     rdi,rbp
        movabs  rdx,0xfffffffe9a5f4400
        add     rax,rdx
        mov     QWORD PTR [rbx+0x240],rax
        call    L4011b0
        mov     rax,QWORD PTR [rbx+0x98]
        test    rax,rax
        je      L401d53
        mov     BYTE PTR [rax+0x48],0x0
L401d53:
        mov     rax,QWORD PTR [rbx+0x88]
        test    rax,rax
        je      L401d63
        mov     BYTE PTR [rax+0x48],0x0
L401d63:
        pop     rbx
        mov     rdi,rbp
        pop     rbp
        pop     r12
        {disp32} jmp     L401070
        nop

// wg_noise_received_with_keypair (0x64 bytes)

L401d70:
        push    r12
        push    rbp
        push    rbx
        mov     rbp,QWORD PTR [rdi+0x10]
        cmp     rbp,rsi
        je      L401d81
        xor     eax,eax
        jmp     L401dc3
L401d81:
        lea     r12,[rdi+0x18]
        mov     rbx,rdi
        mov     rdi,r12
        call    L4011b0
        cmp     rbp,QWORD PTR [rbx+0x10]
        jne     L401dc8
        mov     rdi,QWORD PTR [rbx+0x8]
        mov     rax,QWORD PTR [rbx]
        mov     QWORD PTR [rbx+0x8],rax
        mov     esi,0x1
        call    L401ba0
        mov     QWORD PTR [rbx],rbp
        mov     rdi,r12
        mov     QWORD PTR [rbx+0x10],0x0
        call    L401070
        mov     eax,0x1
L401dc3:
        pop     rbx
        pop     rbp
        pop     r12
        ret
L401dc8:
        mov     rdi,r12
        call    L401070
        xor     eax,eax
        jmp     L401dc3
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_noise_set_static_identity_private_key (0x41 bytes)

L401de0:
        mov     rax,QWORD PTR [rsi]
        push    rbx
        mov     rbx,rdi
        mov     QWORD PTR [rdi+0x20],rax
        mov     rax,QWORD PTR [rsi+0x8]
        mov     QWORD PTR [rdi+0x28],rax
        mov     rax,QWORD PTR [rsi+0x10]
        mov     QWORD PTR [rdi+0x30],rax
        mov     rcx,QWORD PTR [rsi+0x18]
        and     BYTE PTR [rdi+0x20],0xf8
        mov     rax,rcx
        mov     QWORD PTR [rdi+0x38],rcx
        shr     rax,0x38
        and     eax,0x3f
        or      eax,0x40
        mov     BYTE PTR [rdi+0x3f],al
        call    L406b70
        mov     BYTE PTR [rbx+0x68],al
        pop     rbx
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// wg_noise_handshake_create_initiation (0x284 bytes)

L401e30:
        push    r15
        mov     r15,rsi
        push    r14
        push    r13
        push    r12
        push    rbp
        push    rbx
        mov     rbx,rdi
        sub     rsp,0x58
        mov     QWORD PTR [rsp+0x1c],0x0
        lea     r14,[rsp+0x38]
        mov     DWORD PTR [rsp+0x24],0x0
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        call    L4011f0
        mov     rax,QWORD PTR [r15+0x30]
        lea     rdi,[rax+0x40]
        call    L401160
        lea     rax,[r15+0x128]
        mov     rdi,rax
        mov     QWORD PTR [rsp],rax
        call    L401090
        mov     rax,QWORD PTR [r15+0x30]
        cmp     BYTE PTR [rax+0x68],0x0
        je      L401f17
        mov     DWORD PTR [rbx],0x1
        lea     rax,[r15+0x58]
        lea     rbp,[r15+0x38]
        lea     r13,[r15+0xd8]
        lea     r12,[r15+0xf8]
        mov     rdx,rax
        mov     QWORD PTR [rsp+0x8],rax
        mov     rsi,r13
        mov     rdi,r12
        call    L401440
        call    L4011f0
        mov     esi,0x20
        mov     rdi,rbp
        call    L4011d0
        movzx   eax,BYTE PTR [r15+0x57]
        and     BYTE PTR [r15+0x38],0xf8
        mov     rsi,rbp
        lea     rdi,[rbx+0x8]
        and     eax,0x3f
        mov     QWORD PTR [rsp+0x10],rdi
        or      eax,0x40
        mov     BYTE PTR [r15+0x57],al
        call    L406b70
        test    al,al
        jne     L401f64
L401f17:
        xor     ebp,ebp
L401f19:
        mov     rdi,QWORD PTR [rsp]
        call    L4010a0
        mov     rdi,QWORD PTR [r15+0x30]
        add     rdi,0x40
        call    L401210
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        add     rsp,0x58
        mov     eax,ebp
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L401f64:
        mov     rdi,QWORD PTR [rsp+0x10]
        mov     rcx,r13
        mov     rdx,r12
        mov     rsi,rdi
        call    L401990
        mov     rcx,QWORD PTR [rsp+0x8]
        mov     rdx,rbp
        mov     rsi,r14
        mov     rdi,r12
        call    L4018f0
        mov     ebp,eax
        test    al,al
        je      L401f17
        mov     rsi,QWORD PTR [r15+0x30]
        push    r14
        lea     rax,[rbx+0x28]
        xor     r9d,r9d
        mov     rdi,rax
        mov     r8d,0x20
        mov     rcx,r13
        mov     edx,0x20
        mov     QWORD PTR [rsp+0x10],rax
        call    L406270
        mov     rsi,QWORD PTR [rsp+0x10]
        mov     edx,0x30
        mov     rdi,r13
        call    L401390
        lea     rcx,[r15+0x98]
        mov     edx,0x20
        mov     rsi,0x40b000
        mov     rdi,rcx
        mov     QWORD PTR [rsp+0x10],rcx
        call    L406bd0
        pop     rdx
        test    rax,rax
        {disp32} je      L401f17
        push    r12
        xor     r9d,r9d
        mov     r8d,0x20
        xor     edx,edx
        push    0x20
        mov     rcx,QWORD PTR [rsp+0x18]
        mov     rsi,r14
        mov     rdi,r12
        lea     r12,[rbx+0x58]
        call    L401710
        mov     QWORD PTR [rsp+0x38],0x0
        lea     rdi,[rsp+0x38]
        mov     QWORD PTR [rsp+0x40],0x0
        call    L4010e0
        mov     rax,QWORD PTR [rsp+0x40]
        xor     r9d,r9d
        mov     rcx,r13
        movabs  rdx,0x400000000000000a
        add     rdx,QWORD PTR [rsp+0x38]
        mov     r8d,0x20
        mov     rdi,r12
        and     rax,0xffffffffff000000
        bswap   rdx
        mov     QWORD PTR [rsp+0x2c],rdx
        mov     edx,0xc
        bswap   eax
        mov     DWORD PTR [rsp+0x34],eax
        push    r14
        lea     rsi,[rsp+0x34]
        call    L406270
        mov     edx,0x1c
        mov     rsi,r12
        mov     rdi,r13
        call    L401390
        mov     rax,QWORD PTR [r15]
        mov     rsi,r15
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403cc0
        mov     DWORD PTR [rbx+0x4],eax
        add     rsp,0x18
        mov     DWORD PTR [r15+0x20],0x1
        {disp32} jmp     L401f19
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_noise_handshake_consume_initiation (0x5b4 bytes)

L4020c0:
        push    r15
        lea     rax,[rsi+0x398]
        push    r14
        mov     r14,rdi
        mov     rdi,rax
        push    r13
        push    r12
        push    rbp
        mov     rbp,rsi
        push    rbx
        sub     rsp,0x148
        mov     QWORD PTR [rsp+0x30],0x0
        lea     r15,[rsp+0x30]
        lea     r12,[rsp+0x50]
        mov     QWORD PTR [rsp+0x38],0x0
        lea     rbx,[rsp+0x70]
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x60],0x0
        mov     QWORD PTR [rsp+0x68],0x0
        mov     QWORD PTR [rsp+0x70],0x0
        mov     QWORD PTR [rsp+0x78],0x0
        mov     QWORD PTR [rsp+0x80],0x0
        mov     QWORD PTR [rsp+0x88],0x0
        mov     QWORD PTR [rsp+0x90],0x0
        mov     QWORD PTR [rsp+0x98],0x0
        mov     QWORD PTR [rsp+0xa0],0x0
        mov     QWORD PTR [rsp+0xa8],0x0
        mov     QWORD PTR [rsp+0xb0],0x0
        mov     QWORD PTR [rsp+0xb8],0x0
        mov     QWORD PTR [rsp+0xc0],0x0
        mov     QWORD PTR [rsp+0xc8],0x0
        mov     QWORD PTR [rsp+0x24],0x0
        mov     DWORD PTR [rsp+0x2c],0x0
        mov     QWORD PTR [rsp],rax
        call    L401160
        cmp     BYTE PTR [rbp+0x3c0],0x0
        je      L40225c
        lea     rdx,[rbp+0x358]
        mov     rsi,rbx
        mov     rdi,r12
        call    L401440
        lea     rsi,[r14+0x8]
        mov     rcx,rbx
        mov     rdx,r12
        lea     rdi,[rsp+0xb0]
        call    L401990
        lea     rdx,[rbp+0x378]
        mov     rsi,r15
        mov     rdi,r12
        lea     rcx,[rsp+0xb0]
        call    L4018f0
        test    al,al
        je      L40225c
        push    r15
        lea     r13,[r14+0x28]
        mov     edx,0x30
        xor     r9d,r9d
        mov     r8d,0x20
        mov     rcx,rbx
        mov     rsi,r13
        lea     rdi,[rsp+0x98]
        call    L406340
        pop     rdx
        test    al,al
        {disp32} jne     L4022fa
L40225c:
        xor     r13d,r13d
        xor     ebp,ebp
L402261:
        mov     QWORD PTR [rsp+0x30],0x0
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x70],0x0
        mov     QWORD PTR [rsp+0x78],0x0
        mov     QWORD PTR [rsp+0x80],0x0
        mov     QWORD PTR [rsp+0x88],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x60],0x0
        mov     QWORD PTR [rsp+0x68],0x0
        mov     rdi,QWORD PTR [rsp]
        call    L401210
        test    r13,r13
        {disp32} je      L402667
L4022e5:
        add     rsp,0x148
        mov     rax,r13
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L4022fa:
        xor     eax,eax
        mov     ecx,0xf
        mov     edx,0x20
        mov     rsi,rbx
        lea     rdi,[rsp+0xd0]
        rep     stos QWORD PTR es:[rdi],rax
        lea     rdi,[rsp+0xd0]
        movabs  rax,0xbb67ae856b08e647
        mov     QWORD PTR [rsp+0xd0],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0xd8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0xe0],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0xe8],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x140],rax
        call    L405300
        mov     edx,0x30
        mov     rsi,r13
        lea     rdi,[rsp+0xd0]
        call    L405300
        mov     rsi,rbx
        lea     rdi,[rsp+0xd0]
        call    L4053b0
        mov     rdi,QWORD PTR [rbp+0x478]
        lea     rsi,[rsp+0x90]
        call    L403bc0
        mov     rbp,rax
        test    rax,rax
        {disp32} je      L40225c
        lea     r13,[rax+0x188]
        mov     edx,0x20
        mov     rsi,0x40b000
        mov     rdi,r13
        call    L406bd0
        test    rax,rax
        je      L402429
        push    r12
        mov     rcx,r13
        xor     r9d,r9d
        mov     r8d,0x20
        push    0x20
        xor     edx,edx
        mov     rsi,r15
        mov     rdi,r12
        lea     r13,[r14+0x58]
        call    L401710
        xor     r9d,r9d
        mov     rcx,rbx
        mov     edx,0x1c
        push    r15
        mov     r8d,0x20
        mov     rsi,r13
        lea     rdi,[rsp+0x3c]
        call    L406340
        add     rsp,0x18
        test    al,al
        jne     L402431
L402429:
        xor     r13d,r13d
        {disp32} jmp     L402261
L402431:
        xor     eax,eax
        mov     ecx,0xf
        mov     edx,0x20
        mov     rsi,rbx
        lea     rdi,[rsp+0xd0]
        rep     stos QWORD PTR es:[rdi],rax
        lea     rdi,[rsp+0xd0]
        movabs  rax,0xbb67ae856b08e647
        mov     QWORD PTR [rsp+0xd0],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0xd8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0xe0],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0xe8],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x140],rax
        call    L405300
        mov     edx,0x1c
        mov     rsi,r13
        lea     r13,[rbp+0x218]
        lea     rdi,[rsp+0xd0]
        call    L405300
        mov     rsi,rbx
        lea     rdi,[rsp+0xd0]
        call    L4053b0
        mov     rdi,r13
        call    L401160
        lea     rax,[rbp+0x208]
        mov     edx,0xc
        mov     rsi,rax
        lea     rdi,[rsp+0x24]
        mov     QWORD PTR [rsp+0x18],rax
        call    L4010f0
        mov     rcx,QWORD PTR [rbp+0x118]
        mov     edi,0x1
        mov     DWORD PTR [rsp+0x14],eax
        add     rcx,0x1312d00
        mov     QWORD PTR [rsp+0x8],rcx
        call    L401020
        mov     rcx,QWORD PTR [rsp+0x8]
        mov     rdi,r13
        cmp     rax,rcx
        setb    BYTE PTR [rsp+0x8]
        call    L401210
        mov     edx,DWORD PTR [rsp+0x14]
        test    edx,edx
        {disp32} jle     L402429
        cmp     BYTE PTR [rsp+0x8],0x0
        {disp32} jne     L402429
        mov     rdi,r13
        call    L401090
        mov     rsi,QWORD PTR [rsp+0x18]
        mov     edx,0xc
        mov     rax,QWORD PTR [rsp+0xb0]
        lea     rdi,[rsp+0x24]
        mov     QWORD PTR [rbp+0x168],rax
        mov     rax,QWORD PTR [rsp+0xb8]
        mov     QWORD PTR [rbp+0x170],rax
        mov     rax,QWORD PTR [rsp+0xc0]
        mov     QWORD PTR [rbp+0x178],rax
        mov     rax,QWORD PTR [rsp+0xc8]
        mov     QWORD PTR [rbp+0x180],rax
        call    L4010f0
        test    eax,eax
        jle     L4025c3
        mov     rax,QWORD PTR [rsp+0x24]
        mov     QWORD PTR [rbp+0x208],rax
        mov     eax,DWORD PTR [rsp+0x2c]
        mov     DWORD PTR [rbp+0x210],eax
L4025c3:
        mov     rax,QWORD PTR [rsp+0x70]
        mov     edi,0x1
        mov     QWORD PTR [rbp+0x1c8],rax
        mov     rax,QWORD PTR [rsp+0x78]
        mov     QWORD PTR [rbp+0x1d0],rax
        mov     rax,QWORD PTR [rsp+0x80]
        mov     QWORD PTR [rbp+0x1d8],rax
        mov     rax,QWORD PTR [rsp+0x88]
        mov     QWORD PTR [rbp+0x1e0],rax
        mov     rax,QWORD PTR [rsp+0x50]
        mov     QWORD PTR [rbp+0x1e8],rax
        mov     rax,QWORD PTR [rsp+0x58]
        mov     QWORD PTR [rbp+0x1f0],rax
        mov     rax,QWORD PTR [rsp+0x60]
        mov     QWORD PTR [rbp+0x1f8],rax
        mov     rax,QWORD PTR [rsp+0x68]
        mov     QWORD PTR [rbp+0x200],rax
        mov     eax,DWORD PTR [r14+0x4]
        mov     DWORD PTR [rbp+0x214],eax
        call    L401020
        cmp     QWORD PTR [rbp+0x118],rax
        jns     L40264d
        mov     QWORD PTR [rbp+0x118],rax
L40264d:
        mov     DWORD PTR [rbp+0x110],0x2
        mov     rdi,r13
        mov     r13,rbp
        call    L4010a0
        {disp32} jmp     L402261
L402667:
        mov     rdi,rbp
        call    L4011c0
        {disp32} jmp     L4022e5
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_noise_handshake_create_response (0x243 bytes)

L402680:
        push    r15
        push    r14
        push    r13
        push    r12
        push    rbp
        mov     rbp,rdi
        push    rbx
        mov     rbx,rsi
        lea     r12,[rbx+0x128]
        sub     rsp,0x50
        mov     QWORD PTR [rsp+0x10],0x0
        lea     r14,[rsp+0x10]
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        call    L4011f0
        mov     rax,QWORD PTR [rbx+0x30]
        lea     rdi,[rax+0x40]
        call    L401160
        mov     rdi,r12
        call    L401090
        cmp     DWORD PTR [rbx+0x20],0x2
        je      L402732
L4026e4:
        xor     r13d,r13d
L4026e7:
        mov     rdi,r12
        call    L4010a0
        mov     rdi,QWORD PTR [rbx+0x30]
        add     rdi,0x40
        call    L401210
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        add     rsp,0x50
        mov     eax,r13d
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L402732:
        mov     DWORD PTR [rbp+0x0],0x2
        lea     r13,[rbx+0x38]
        lea     r15,[rbp+0xc]
        mov     eax,DWORD PTR [rbx+0x124]
        mov     DWORD PTR [rbp+0x8],eax
        call    L4011f0
        mov     esi,0x20
        mov     rdi,r13
        call    L4011d0
        movzx   eax,BYTE PTR [rbx+0x57]
        and     BYTE PTR [rbx+0x38],0xf8
        mov     rsi,r13
        mov     rdi,r15
        and     eax,0x3f
        or      eax,0x40
        mov     BYTE PTR [rbx+0x57],al
        call    L406b70
        test    al,al
        {disp32} je      L4026e4
        lea     rdx,[rbx+0xd8]
        lea     rax,[rbx+0xf8]
        mov     rsi,r15
        mov     rdi,r15
        mov     rcx,rdx
        mov     QWORD PTR [rsp+0x8],rdx
        mov     rdx,rax
        mov     QWORD PTR [rsp],rax
        call    L401990
        mov     r15,QWORD PTR [rsp]
        xor     esi,esi
        lea     rcx,[rbx+0x78]
        mov     rdx,r13
        mov     rdi,r15
        call    L4018f0
        test    al,al
        {disp32} je      L4026e4
        mov     rdx,r13
        lea     rcx,[rbx+0x58]
        xor     esi,esi
        mov     rdi,r15
        mov     QWORD PTR [rsp],r15
        call    L4018f0
        mov     r13d,eax
        test    al,al
        {disp32} je      L4026e4
        mov     rdi,QWORD PTR [rsp]
        lea     r15,[rsp+0x30]
        mov     QWORD PTR [rsp+0x30],0x0
        lea     rcx,[rbx+0xb8]
        mov     QWORD PTR [rsp+0x38],0x0
        mov     r9d,0x20
        mov     rdx,r14
        mov     rsi,r15
        mov     QWORD PTR [rsp+0x40],0x0
        mov     r8d,0x20
        mov     QWORD PTR [rsp+0x48],0x0
        push    rdi
        push    0x20
        call    L401710
        mov     rdi,QWORD PTR [rsp+0x18]
        mov     edx,0x20
        mov     rsi,r15
        call    L401390
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        push    r14
        lea     r15,[rbp+0x2c]
        mov     rcx,QWORD PTR [rsp+0x20]
        xor     r9d,r9d
        mov     r8d,0x20
        xor     edx,edx
        xor     esi,esi
        mov     rdi,r15
        call    L406270
        mov     rdi,QWORD PTR [rsp+0x20]
        mov     edx,0x10
        mov     rsi,r15
        call    L401390
        mov     rax,QWORD PTR [rbx]
        mov     rsi,rbx
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403cc0
        mov     DWORD PTR [rbp+0x4],eax
        add     rsp,0x18
        mov     DWORD PTR [rbx+0x20],0x3
        {disp32} jmp     L4026e7
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// wg_noise_handshake_consume_response (0x714 bytes)

L4028d0:
        push    r15
        lea     rax,[rsi+0x398]
        push    r14
        push    r13
        push    r12
        push    rbp
        mov     rbp,rdi
        mov     rdi,rax
        push    rbx
        mov     rbx,rsi
        sub     rsp,0x190
        mov     QWORD PTR [rsp+0x10],0x0
        lea     r13,[rsp+0x38]
        lea     r12,[rsp+0x58]
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rsp+0x30],0x0
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x60],0x0
        mov     QWORD PTR [rsp+0x68],0x0
        mov     QWORD PTR [rsp+0x70],0x0
        mov     QWORD PTR [rsp+0x78],0x0
        mov     QWORD PTR [rsp+0x80],0x0
        mov     QWORD PTR [rsp+0x88],0x0
        mov     QWORD PTR [rsp+0x90],0x0
        mov     QWORD PTR [rsp+0x98],0x0
        mov     QWORD PTR [rsp+0xa0],0x0
        mov     QWORD PTR [rsp+0xa8],0x0
        mov     QWORD PTR [rsp+0xb0],0x0
        mov     QWORD PTR [rsp+0xb8],0x0
        mov     QWORD PTR [rsp+0xc0],0x0
        mov     QWORD PTR [rsp+0xc8],0x0
        mov     QWORD PTR [rsp+0xd0],0x0
        mov     QWORD PTR [rsp+0xd8],0x0
        mov     QWORD PTR [rsp+0xe0],0x0
        mov     QWORD PTR [rsp+0xe8],0x0
        mov     QWORD PTR [rsp+0xf0],0x0
        mov     QWORD PTR [rsp],rax
        call    L401160
        cmp     BYTE PTR [rbx+0x3c0],0x0
        {disp32} je      L402d1a
        mov     edx,DWORD PTR [rbp+0x8]
        lea     rcx,[rsp+0x10]
        mov     esi,0x1
        mov     rdi,QWORD PTR [rbx+0x480]
        call    L403ea0
        mov     r14,rax
        test    rax,rax
        {disp32} je      L402d1a
        lea     rax,[rax+0x128]
        mov     rdi,rax
        mov     QWORD PTR [rsp+0x8],rax
        call    L401160
        mov     rax,QWORD PTR [r14+0xd8]
        mov     r15d,DWORD PTR [r14+0x20]
        mov     QWORD PTR [rsp+0x38],rax
        mov     rax,QWORD PTR [r14+0xe0]
        mov     QWORD PTR [rsp+0x40],rax
        mov     rax,QWORD PTR [r14+0xe8]
        mov     QWORD PTR [rsp+0x48],rax
        mov     rax,QWORD PTR [r14+0xf0]
        mov     QWORD PTR [rsp+0x50],rax
        mov     rax,QWORD PTR [r14+0xf8]
        mov     QWORD PTR [rsp+0x58],rax
        mov     rax,QWORD PTR [r14+0x100]
        mov     QWORD PTR [rsp+0x60],rax
        mov     rax,QWORD PTR [r14+0x108]
        mov     QWORD PTR [rsp+0x68],rax
        mov     rax,QWORD PTR [r14+0x110]
        mov     QWORD PTR [rsp+0x70],rax
        mov     rax,QWORD PTR [r14+0x38]
        mov     QWORD PTR [rsp+0x98],rax
        mov     rax,QWORD PTR [r14+0x40]
        mov     QWORD PTR [rsp+0xa0],rax
        mov     rax,QWORD PTR [r14+0x48]
        mov     QWORD PTR [rsp+0xa8],rax
        mov     rax,QWORD PTR [r14+0x50]
        mov     QWORD PTR [rsp+0xb0],rax
        mov     rax,QWORD PTR [r14+0xb8]
        mov     QWORD PTR [rsp+0xd8],rax
        mov     rax,QWORD PTR [r14+0xc0]
        mov     QWORD PTR [rsp+0xe0],rax
        mov     rax,QWORD PTR [r14+0xc8]
        mov     QWORD PTR [rsp+0xe8],rax
        mov     rax,QWORD PTR [r14+0xd0]
        mov     QWORD PTR [rsp+0xf0],rax
        mov     rdi,QWORD PTR [rsp+0x8]
        call    L401210
        cmp     r15d,0x1
        {disp32} jne     L402d10
        lea     r8,[rsp+0x78]
        lea     rsi,[rbp+0xc]
        mov     rcx,r13
        mov     rdx,r12
        mov     rdi,r8
        call    L401990
        xor     esi,esi
        mov     rdi,r12
        lea     rcx,[rsp+0x78]
        lea     rdx,[rsp+0x98]
        call    L4018f0
        test    al,al
        {disp32} je      L402d10
        xor     esi,esi
        lea     rdx,[rbx+0x378]
        lea     rcx,[rsp+0x78]
        mov     rdi,r12
        call    L4018f0
        test    al,al
        {disp32} je      L402d10
        lea     rbx,[rsp+0xf8]
        mov     rdi,r12
        mov     QWORD PTR [rsp+0xf8],0x0
        mov     r9d,0x20
        mov     QWORD PTR [rsp+0x100],0x0
        mov     r8d,0x20
        mov     rsi,rbx
        mov     QWORD PTR [rsp+0x108],0x0
        mov     QWORD PTR [rsp+0x110],0x0
        push    r12
        push    0x20
        lea     rcx,[rsp+0xe8]
        lea     rdx,[rsp+0x28]
        call    L401710
        xor     eax,eax
        mov     ecx,0xf
        movabs  rdx,0xa54ff53a3c6ef372
        lea     r15,[rsp+0x128]
        movabs  rsi,0x9b05688c510e527f
        movabs  r10,0x5be0cd191f83d9ab
        movabs  r11,0x2000000000
        mov     rdi,r15
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,r15
        movabs  rcx,0xbb67ae856b08e647
        mov     QWORD PTR [rsp+0x130],rdx
        mov     QWORD PTR [rsp+0x138],rsi
        mov     edx,0x20
        mov     rsi,r13
        mov     QWORD PTR [rsp+0x128],rcx
        mov     QWORD PTR [rsp+0x140],r10
        mov     QWORD PTR [rsp+0x198],r11
        call    L405300
        mov     edx,0x20
        mov     rsi,rbx
        mov     rdi,r15
        call    L405300
        mov     rsi,r13
        mov     rdi,r15
        call    L4053b0
        mov     QWORD PTR [rsp+0x108],0x0
        mov     QWORD PTR [rsp+0x110],0x0
        mov     QWORD PTR [rsp+0x118],0x0
        mov     QWORD PTR [rsp+0x120],0x0
        lea     r9,[rsp+0x28]
        lea     rbx,[rbp+0x2c]
        mov     rcx,r13
        xor     edi,edi
        push    r9
        mov     r8d,0x20
        xor     r9d,r9d
        mov     edx,0x10
        mov     rsi,rbx
        call    L406340
        add     rsp,0x18
        test    al,al
        {disp32} jne     L402e53
L402d10:
        mov     rdi,QWORD PTR [rsp+0x10]
        call    L4011c0
L402d1a:
        xor     ebx,ebx
L402d1c:
        mov     QWORD PTR [rsp+0x18],0x0
        lea     rax,[rsp+0x18]
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rsp+0x30],0x0
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x40],0x0
        mov     QWORD PTR [rsp+0x48],0x0
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x60],0x0
        mov     QWORD PTR [rsp+0x68],0x0
        mov     QWORD PTR [rsp+0x70],0x0
        mov     QWORD PTR [rsp+0x98],0x0
        lea     rax,[rsp+0x98]
        mov     QWORD PTR [rsp+0xa0],0x0
        mov     QWORD PTR [rsp+0xa8],0x0
        mov     QWORD PTR [rsp+0xb0],0x0
        mov     QWORD PTR [rsp+0xb8],0x0
        lea     rax,[rsp+0xb8]
        mov     QWORD PTR [rsp+0xc0],0x0
        mov     QWORD PTR [rsp+0xc8],0x0
        mov     QWORD PTR [rsp+0xd0],0x0
        mov     QWORD PTR [rsp+0xd8],0x0
        lea     rax,[rsp+0xd8]
        mov     QWORD PTR [rsp+0xe0],0x0
        mov     QWORD PTR [rsp+0xe8],0x0
        mov     QWORD PTR [rsp+0xf0],0x0
        mov     rdi,QWORD PTR [rsp]
        call    L401210
        mov     rax,rbx
        add     rsp,0x190
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L402e53:
        xor     eax,eax
        mov     ecx,0xf
        mov     rdi,r15
        movabs  rdx,0xa54ff53a3c6ef372
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,r15
        movabs  rsi,0x9b05688c510e527f
        movabs  rcx,0xbb67ae856b08e647
        movabs  r10,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x120],rdx
        movabs  r11,0x2000000000
        mov     edx,0x20
        mov     QWORD PTR [rsp+0x128],rsi
        mov     rsi,r13
        mov     QWORD PTR [rsp+0x118],rcx
        mov     QWORD PTR [rsp+0x130],r10
        mov     QWORD PTR [rsp+0x188],r11
        call    L405300
        mov     edx,0x10
        mov     rsi,rbx
        mov     rdi,r15
        call    L405300
        mov     rsi,r13
        mov     rdi,r15
        call    L4053b0
        mov     rdi,QWORD PTR [rsp+0x8]
        call    L401090
        cmp     DWORD PTR [r14+0x20],0x1
        {disp32} jne     L402fd5
        lea     rdi,[r14+0x38]
        mov     edx,0x20
        lea     rsi,[rsp+0x98]
        call    L406bd0
        test    rax,rax
        {disp32} jne     L402fd5
        mov     rax,QWORD PTR [rsp+0x78]
        mov     rdi,QWORD PTR [rsp+0x8]
        mov     QWORD PTR [r14+0x78],rax
        mov     rax,QWORD PTR [rsp+0x80]
        mov     QWORD PTR [r14+0x80],rax
        mov     rax,QWORD PTR [rsp+0x88]
        mov     QWORD PTR [r14+0x88],rax
        mov     rax,QWORD PTR [rsp+0x90]
        mov     QWORD PTR [r14+0x90],rax
        mov     rax,QWORD PTR [rsp+0x38]
        mov     QWORD PTR [r14+0xd8],rax
        mov     rax,QWORD PTR [rsp+0x40]
        mov     QWORD PTR [r14+0xe0],rax
        mov     rax,QWORD PTR [rsp+0x48]
        mov     QWORD PTR [r14+0xe8],rax
        mov     rax,QWORD PTR [rsp+0x50]
        mov     QWORD PTR [r14+0xf0],rax
        mov     rax,QWORD PTR [rsp+0x58]
        mov     QWORD PTR [r14+0xf8],rax
        mov     rax,QWORD PTR [rsp+0x60]
        mov     QWORD PTR [r14+0x100],rax
        mov     rax,QWORD PTR [rsp+0x68]
        mov     QWORD PTR [r14+0x108],rax
        mov     rax,QWORD PTR [rsp+0x70]
        mov     QWORD PTR [r14+0x110],rax
        mov     eax,DWORD PTR [rbp+0x4]
        mov     DWORD PTR [r14+0x20],0x4
        mov     DWORD PTR [r14+0x124],eax
        call    L4010a0
        mov     rbx,QWORD PTR [rsp+0x10]
        {disp32} jmp     L402d1c
L402fd5:
        mov     rdi,QWORD PTR [rsp+0x8]
        call    L4010a0
        {disp32} jmp     L402d10
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_noise_handshake_begin_session (0x233 bytes)

L402ff0:
        push    r15
        push    r14
        push    r13
        lea     r13,[rdi+0x128]
        push    r12
        mov     r12,rsi
        push    rbp
        push    rbx
        mov     rbx,rdi
        mov     rdi,r13
        call    L401090
        mov     eax,DWORD PTR [rbx+0x20]
        sub     eax,0x3
        cmp     eax,0x1
        jbe     L403031
L40301a:
        xor     ebx,ebx
L40301c:
        mov     rdi,r13
        call    L4010a0
        mov     eax,ebx
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L403031:
        mov     rdi,QWORD PTR [rip+0x6198]  // 4091d0 <kmalloc_caches+0x58>
        mov     edx,0x4c0
        mov     esi,0xdc0
        mov     r14,QWORD PTR [rbx]
        call    L401190
        mov     rbp,rax
        test    rax,rax
        je      L40301a
        mov     DWORD PTR [rax+0x90],0x0
        mov     eax,0x1
        lock    xadd QWORD PTR [rip+0x7fb6],rax  // 40b020 <keypair_counter>
        add     rax,0x1
        cmp     DWORD PTR [rbx+0x20],0x4
        mov     DWORD PTR [rbp+0x18],0x2
        mov     edi,0x1
        mov     QWORD PTR [rbp+0x4b8],rax
        mov     eax,DWORD PTR [rbx+0x124]
        mov     QWORD PTR [rbp+0x0],r14
        mov     DWORD PTR [rbp+0x4a0],0x1
        mov     DWORD PTR [rbp+0x498],eax
        sete    BYTE PTR [rbp+0x49c]
        {disp32} je      L4031c4
        call    L401020
        xor     edx,edx
        lea     rsi,[rbp+0x20]
        lea     rdi,[rbp+0x58]
        mov     r14,rax
        lea     rax,[rbx+0xf8]
        xor     r9d,r9d
        xor     ecx,ecx
        push    rax
        mov     r8d,0x20
        push    0x0
        call    L401710
        mov     QWORD PTR [rbp+0x40],r14
        mov     QWORD PTR [rbp+0x78],r14
        mov     BYTE PTR [rbp+0x48],0x1
        mov     BYTE PTR [rbp+0x80],0x1
        pop     rax
        pop     rdx
L4030ed:
        mov     rdi,rbx
        call    L401230
        add     DWORD PTR gs:[rip+0x6070],0x200  // 409170 <__preempt_count>
        movzx   eax,BYTE PTR [rbx-0x6c]
        test    al,al
        {disp32} jne     L403214
        lea     r14,[r12+0x18]
        mov     rdi,r14
        call    L4011b0
        cmp     BYTE PTR [rbp+0x49c],0x0
        mov     r15,QWORD PTR [r12+0x8]
        mov     rdi,QWORD PTR [r12+0x10]
        mov     rax,QWORD PTR [r12]
        je      L40319d
        test    rdi,rdi
        {disp32} je      L40320a
        mov     QWORD PTR [r12+0x10],0x0
        mov     QWORD PTR [r12+0x8],rdi
        mov     esi,0x1
        mov     rdi,rax
        call    L401ba0
L403154:
        mov     esi,0x1
        mov     rdi,r15
        call    L401ba0
        mov     QWORD PTR [r12],rbp
L403165:
        mov     rdi,r14
        call    L401070
        mov     rax,QWORD PTR [rbx]
        mov     rsi,rbx
        mov     rdx,rbp
        mov     rax,QWORD PTR [rax]
        mov     rdi,QWORD PTR [rax+0x480]
        call    L403dd0
        mov     ebx,eax
L403187:
        mov     esi,0x200
        lea     rdi,[rip+0x0]  // 403193 <wg_noise_handshake_begin_session+0x1a3>
        call    L401100
        {disp32} jmp     L40301c
L40319d:
        mov     QWORD PTR [r12+0x10],rbp
        mov     esi,0x1
        call    L401ba0
        mov     esi,0x1
        mov     rdi,r15
        mov     QWORD PTR [r12+0x8],0x0
        call    L401ba0
        jmp     L403165
L4031c4:
        call    L401020
        lea     rsi,[rbp+0x58]
        xor     ecx,ecx
        lea     rdi,[rbp+0x20]
        mov     r14,rax
        lea     rax,[rbx+0xf8]
        xor     r9d,r9d
        xor     edx,edx
        push    rax
        mov     r8d,0x20
        push    0x0
        call    L401710
        mov     QWORD PTR [rbp+0x78],r14
        mov     QWORD PTR [rbp+0x40],r14
        mov     BYTE PTR [rbp+0x80],0x1
        mov     BYTE PTR [rbp+0x48],0x1
        pop     rcx
        pop     rsi
        {disp32} jmp     L4030ed
L40320a:
        mov     QWORD PTR [r12+0x8],rax
        {disp32} jmp     L403154
L403214:
        mov     rdi,rbp
        xor     ebx,ebx
        call    L4010d0
        {disp32} jmp     L403187
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// precompute_key (0x9c bytes)

L403230:
        push    r12
        xor     eax,eax
        mov     ecx,0xf
        mov     r12,rsi
        push    rbp
        mov     rbp,rdi
        mov     rsi,rdx
        mov     edx,0x8
        push    rbx
        sub     rsp,0x78
        mov     rbx,rsp
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,rbx
        movabs  rax,0xbb67ae856b08e647
        mov     QWORD PTR [rsp],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x10],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x18],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x70],rax
        call    L405300
        mov     rsi,r12
        mov     rdi,rbx
        mov     edx,0x20
        call    L405300
        mov     rsi,rbp
        mov     rdi,rbx
        call    L4053b0
        add     rsp,0x78
        pop     rbx
        pop     rbp
        pop     r12
        ret
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// make_cookie (0x1c3 bytes)

L4032d0:
        push    r15
        xor     eax,eax
        mov     ecx,0xf
        movabs  r15,0x1bf08eb000
        push    r14
        push    r13
        mov     r13,rdi
        push    r12
        push    rbp
        mov     rbp,rsi
        push    rbx
        mov     rbx,rdx
        lea     r14,[rbx+0x68]
        sub     rsp,0x78
        add     r15,QWORD PTR [rdx+0x60]
        mov     r12,rsp
        mov     rdi,r12
        rep     stos QWORD PTR es:[rdi],rax
        mov     edi,0x1
        call    L401020
        cmp     r15,rax
        {disp32} jle     L40341b
L40331c:
        mov     rdi,r14
        call    L401160
        movabs  rax,0xbb67ae856b08c677
        mov     QWORD PTR [rsp],rax
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x10],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x18],rax
        mov     rax,QWORD PTR [rbx]
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x30],rax
        mov     rax,QWORD PTR [rbx+0x8]
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rsp+0x38],rax
        mov     rax,QWORD PTR [rbx+0x10]
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0x40],rax
        mov     rax,QWORD PTR [rbx+0x18]
        mov     QWORD PTR [rsp+0x58],0x0
        mov     QWORD PTR [rsp+0x48],rax
        movabs  rax,0x1000000040
        mov     QWORD PTR [rsp+0x70],rax
        movzx   eax,WORD PTR [rbp+0xb4]
        mov     QWORD PTR [rsp+0x60],0x0
        mov     QWORD PTR [rsp+0x68],0x0
        cmp     ax,0x8
        je      L40344b
        cmp     ax,0xdd86
        {disp32} je      L40346f
L4033de:
        movzx   esi,WORD PTR [rbp+0xb6]
        mov     edx,0x2
        add     rsi,QWORD PTR [rbp+0xc8]
        mov     rdi,r12
        call    L405300
        mov     rsi,r13
        mov     rdi,r12
        call    L4053b0
        mov     rdi,r14
        call    L401210
        add     rsp,0x78
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L40341b:
        mov     rdi,r14
        call    L401090
        mov     edi,0x1
        call    L401020
        mov     rdi,rbx
        mov     esi,0x20
        mov     QWORD PTR [rbx+0x60],rax
        call    L4011d0
        mov     rdi,r14
        call    L4010a0
        {disp32} jmp     L40331c
L40344b:
        movzx   esi,WORD PTR [rbp+0xb8]
        mov     edx,0x4
        mov     rdi,r12
        add     rsi,QWORD PTR [rbp+0xc8]
        add     rsi,0xc
        call    L405300
        {disp32} jmp     L4033de
L40346f:
        movzx   esi,WORD PTR [rbp+0xb8]
        mov     edx,0x10
        mov     rdi,r12
        add     rsi,QWORD PTR [rbp+0xc8]
        add     rsi,0x8
        call    L405300
        {disp32} jmp     L4033de
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// blake2s.constprop.0 (0xd7 bytes)

L4034a0:
        push    r13
        xor     eax,eax
        mov     r13,rcx
        mov     ecx,0xf
        push    r12
        mov     r12,rsi
        push    rbp
        mov     rbp,rdi
        push    rbx
        sub     rsp,0x78
        mov     rbx,rsp
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     eax,r8d
        mov     DWORD PTR [rsp+0x74],0x10
        mov     QWORD PTR [rsp+0x1c],0x5be0cd19
        shl     eax,0x8
        xor     eax,0x6b08e677
        mov     DWORD PTR [rsp],eax
        movabs  rax,0x3c6ef372bb67ae85
        mov     QWORD PTR [rsp+0x4],rax
        movabs  rax,0x510e527fa54ff53a
        mov     QWORD PTR [rsp+0xc],rax
        movabs  rax,0x1f83d9ab9b05688c
        mov     QWORD PTR [rsp+0x14],rax
        mov     eax,r8d
        mov     rcx,QWORD PTR [rdx+rax*1-0x8]
        mov     QWORD PTR [rsp+rax*1+0x28],rcx
        lea     ecx,[r8-0x1]
        xor     eax,eax
        and     ecx,0xfffffff8
L403525:
        mov     esi,eax
        add     eax,0x8
        mov     rdi,QWORD PTR [rdx+rsi*1]
        mov     QWORD PTR [rsp+rsi*1+0x30],rdi
        cmp     eax,ecx
        jb      L403525
        mov     edx,0x40
        lea     rdi,[rbx+r8*1+0x30]
        xor     esi,esi
        sub     rdx,r8
        call    L401140
        mov     rdx,r13
        mov     rsi,r12
        mov     rdi,rbx
        mov     DWORD PTR [rsp+0x70],0x40
        call    L405300
        mov     rsi,rbp
        mov     rdi,rbx
        call    L4053b0
        add     rsp,0x78
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        ret
        // nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// wg_cookie_checker_init (0x44 bytes)

L403580:
        push    rbp
        mov     rdx,0x40b028
        mov     rbp,rsi
        mov     rsi,0x407011
        push    rbx
        mov     rbx,rdi
        lea     rdi,[rdi+0x68]
        call    L401010
        mov     edi,0x1
        call    L401020
        mov     rdi,rbx
        mov     esi,0x20
        mov     QWORD PTR [rbx+0x60],rax
        call    L4011d0
        mov     QWORD PTR [rbx+0x90],rbp
        pop     rbx
        pop     rbp
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_cookie_checker_precompute_device_keys (0x8c bytes)

L4035d0:
        push    rbx
        mov     rsi,QWORD PTR [rdi+0x90]
        mov     rbx,rdi
        cmp     BYTE PTR [rsi+0x3c0],0x0
        je      L40361a
        add     rsi,0x358
        lea     rdi,[rdi+0x20]
        mov     rdx,0x4070c8
        call    L403230
        mov     rax,QWORD PTR [rbx+0x90]
        lea     rdi,[rbx+0x40]
        mov     rdx,0x4070d0
        pop     rbx
        lea     rsi,[rax+0x358]
        {disp32} jmp     L403230
L40361a:
        mov     QWORD PTR [rdi+0x20],0x0
        mov     QWORD PTR [rdi+0x28],0x0
        mov     QWORD PTR [rdi+0x30],0x0
        mov     QWORD PTR [rdi+0x38],0x0
        mov     QWORD PTR [rdi+0x40],0x0
        mov     QWORD PTR [rdi+0x48],0x0
        mov     QWORD PTR [rdi+0x50],0x0
        mov     QWORD PTR [rdi+0x58],0x0
        pop     rbx
        ret
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// wg_cookie_checker_precompute_peer_keys (0x3a bytes)

L403660:
        push    rbp
        lea     rbp,[rdi+0x148]
        mov     rdx,0x4070c8
        push    rbx
        mov     rsi,rbp
        mov     rbx,rdi
        lea     rdi,[rdi+0x2d2]
        call    L403230
        lea     rdi,[rbx+0x2f2]
        mov     rsi,rbp
        pop     rbx
        mov     rdx,0x4070d0
        pop     rbp
        {disp32} jmp     L403230
        // nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x0f,0x1f,0x44,0x00,0x00

// wg_cookie_init (0x48 bytes)

L4036a0:
        mov     rdx,rdi
        mov     QWORD PTR [rdi],0x0
        lea     rdi,[rdi+0x8]
        xor     eax,eax
        mov     QWORD PTR [rdi+0x88],0x0
        mov     rcx,rdx
        and     rdi,0xfffffffffffffff8
        mov     rsi,0x407027
        sub     rcx,rdi
        add     ecx,0x98
        shr     ecx,0x3
        rep     stos QWORD PTR es:[rdi],rax
        lea     rdi,[rdx+0x70]
        mov     rdx,0x40b028
        {disp32} jmp     L401010
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// wg_cookie_validate_packet (0xfa bytes)

L4036f0:
        push    r13
        mov     r8d,0x20
        push    r12
        mov     r12d,edx
        lea     rdx,[rdi+0x40]
        push    rbp
        mov     rbp,rdi
        push    rbx
        mov     rbx,rsi
        sub     rsp,0x20
        mov     ecx,DWORD PTR [rbx+0x70]
        mov     rsi,QWORD PTR [rsi+0xd0]
        mov     rdi,rsp
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x8],0x0
        sub     rcx,0x20
        mov     QWORD PTR [rsp+0x10],0x0
        lea     r13,[rsi+rcx*1]
        mov     QWORD PTR [rsp+0x18],0x0
        call    L4034a0
        mov     edx,0x10
        mov     rsi,r13
        mov     rdi,rsp
        call    L406bd0
        mov     rdx,rax
        xor     eax,eax
        test    rdx,rdx
        jne     L40376e
        test    r12b,r12b
        jne     L403779
L403769:
        mov     eax,0x1
L40376e:
        add     rsp,0x20
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        ret
L403779:
        mov     rdx,rbp
        mov     rsi,rbx
        lea     rdi,[rsp+0x10]
        call    L4032d0
        mov     ecx,DWORD PTR [rbx+0x70]
        mov     rsi,QWORD PTR [rbx+0xd0]
        mov     r8d,0x10
        lea     rdx,[rsp+0x10]
        mov     rdi,rsp
        sub     rcx,0x10
        call    L4034a0
        lea     rsi,[r13+0x10]
        mov     edx,0x10
        mov     rdi,rsp
        call    L406bd0
        test    rax,rax
        jne     L403769
        mov     rax,QWORD PTR [rbp+0x90]
        mov     rdi,rbx
        mov     rax,QWORD PTR [rax]
        mov     rsi,QWORD PTR [rax+0x108]
        call    L401030
        add     rsp,0x20
        movzx   eax,al
        pop     rbx
        add     eax,0x2
        pop     rbp
        pop     r12
        pop     r13
        ret
        // nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x0f,0x1f,0x44,0x00,0x00

// wg_cookie_add_mac_to_packet (0xdc bytes)

L4037f0:
        push    r15
        lea     r15,[rsi-0x20]
        push    r14
        mov     r14,rsi
        push    r13
        lea     r13,[rdx+0x318]
        push    r12
        mov     r12,rdi
        push    rbp
        lea     rbp,[rdi+r15*1]
        mov     rdi,r13
        push    rbx
        mov     rbx,rdx
        call    L401090
        mov     rcx,r15
        mov     rsi,r12
        mov     rdi,rbp
        lea     rdx,[rbx+0x2f2]
        mov     r8d,0x20
        call    L4034a0
        mov     rax,QWORD PTR [rbp+0x0]
        mov     rdi,r13
        mov     QWORD PTR [rbx+0x2c2],rax
        mov     rax,QWORD PTR [rbp+0x8]
        mov     BYTE PTR [rbx+0x2c1],0x1
        mov     QWORD PTR [rbx+0x2ca],rax
        call    L4010a0
        mov     rdi,r13
        call    L401160
        cmp     BYTE PTR [rbx+0x2b0],0x0
        je      L40388b
        movabs  r15,0x1ac688be00
        mov     edi,0x1
        add     r15,QWORD PTR [rbx+0x2a8]
        call    L401020
        cmp     r15,rax
        jg      L4038ad
L40388b:
        mov     QWORD PTR [rbp+0x10],0x0
        mov     QWORD PTR [rbp+0x18],0x0
L40389b:
        pop     rbx
        mov     rdi,r13
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        {disp32} jmp     L401210
L4038ad:
        lea     rcx,[r14-0x10]
        lea     rdx,[rbx+0x2b1]
        mov     r8d,0x10
        mov     rsi,r12
        lea     rdi,[rbp+0x10]
        call    L4034a0
        jmp     L40389b
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// wg_cookie_message_create (0x93 bytes)

L4038d0:
        push    r14
        push    r13
        lea     r13,[rdi+0x8]
        push    r12
        mov     r12,rsi
        push    rbp
        mov     rbp,rcx
        push    rbx
        mov     rbx,rdi
        sub     rsp,0x10
        mov     rcx,QWORD PTR [rsi+0xd0]
        mov     eax,DWORD PTR [rsi+0x70]
        mov     DWORD PTR [rdi+0x4],edx
        mov     DWORD PTR [rdi],0x3
        lea     r14,[rcx+rax*1-0x20]
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x8],0x0
        call    L4011f0
        mov     rdi,r13
        mov     esi,0x18
        call    L4011d0
        mov     rdx,rbp
        mov     rsi,r12
        add     rbp,0x20
        mov     rdi,rsp
        call    L4032d0
        lea     rdi,[rbx+0x20]
        mov     r9,r13
        mov     rcx,r14
        push    rbp
        mov     r8d,0x10
        mov     edx,0x10
        lea     rsi,[rsp+0x8]
        call    L406550
        add     rsp,0x18
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// wg_cookie_message_consume (0x11e bytes)

L403970:
        push    rbp
        mov     rbp,rsp
        push    r10
        push    rbx
        mov     rbx,rdi
        lea     rcx,[rbp-0x28]
        sub     rsp,0x18
        mov     edx,DWORD PTR [rdi+0x4]
        mov     rdi,QWORD PTR [rsi+0x480]
        mov     esi,0x3
        mov     QWORD PTR [rbp-0x28],0x0
        mov     QWORD PTR [rbp-0x20],0x0
        mov     QWORD PTR [rbp-0x18],0x0
        call    L403ea0
        test    rax,rax
        je      L403a1f
        mov     rax,QWORD PTR [rbp-0x28]
        lea     rdi,[rax+0x318]
        call    L401160
        mov     rdi,QWORD PTR [rbp-0x28]
        cmp     BYTE PTR [rdi+0x2c1],0x0
        {disp32} je      L403a80
        lea     rcx,[rdi+0x2c2]
        lea     rsi,[rbx+0x20]
        add     rdi,0x2d2
        mov     r8d,0x10
        push    rdi
        lea     r9,[rbx+0x8]
        mov     edx,0x20
        lea     rdi,[rbp-0x20]
        call    L4065c0
        mov     ebx,eax
        mov     rax,QWORD PTR [rbp-0x28]
        lea     rdi,[rax+0x318]
        call    L401210
        pop     rax
        test    bl,bl
        jne     L403a28
L403a16:
        mov     rdi,QWORD PTR [rbp-0x28]
        call    L4011c0
L403a1f:
        lea     rsp,[rbp-0x10]
        pop     rbx
        pop     r10
        pop     rbp
        ret
L403a28:
        mov     rax,QWORD PTR [rbp-0x28]
        lea     rdi,[rax+0x318]
        call    L401090
        mov     rbx,QWORD PTR [rbp-0x28]
        mov     rax,QWORD PTR [rbp-0x20]
        mov     edi,0x1
        mov     rdx,QWORD PTR [rbp-0x18]
        mov     QWORD PTR [rbx+0x2b1],rax
        mov     QWORD PTR [rbx+0x2b9],rdx
        call    L401020
        mov     rdi,QWORD PTR [rbp-0x28]
        mov     QWORD PTR [rbx+0x2a8],rax
        mov     BYTE PTR [rdi+0x2b0],0x1
        add     rdi,0x318
        mov     BYTE PTR [rdi-0x57],0x0
        call    L4010a0
        jmp     L403a16
L403a80:
        add     rdi,0x318
        call    L401210
        jmp     L403a16
        xchg    ax,ax

// wg_pubkey_hashtable_alloc (0x61 bytes)

L403a90:
        push    rbx
        mov     ecx,0xffffffff
        mov     edx,0xcc0
        mov     esi,0x1
        mov     edi,0x4030
        call    L401200
        mov     rbx,rax
        test    rax,rax
        je      L403aec
        lea     rdi,[rax+0x4000]
        mov     esi,0x10
        call    L4011d0
        mov     edx,0x4000
        xor     esi,esi
        mov     rdi,rbx
        call    L401140
        lea     rdi,[rbx+0x4010]
        mov     rdx,0x40b028
        mov     rsi,0x407035
        call    L401110
L403aec:
        mov     rax,rbx
        pop     rbx
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// wg_pubkey_hashtable_add (0x6d bytes)

L403b00:
        push    r12
        lea     r12,[rdi+0x4010]
        push    rbp
        mov     rbp,rdi
        mov     rdi,r12
        push    rbx
        mov     rbx,rsi
        call    L4010b0
        lea     rdx,[rbp+0x4000]
        mov     esi,0x20
        lea     rdi,[rbx+0x148]
        call    L401150
        lea     rcx,[rbx+0x340]
        and     eax,0x7ff
        lea     rdx,[rbp+rax*8+0x0]
        mov     rax,QWORD PTR [rbp+rax*8+0x0]
        mov     QWORD PTR [rbx+0x348],rdx
        mov     QWORD PTR [rbx+0x340],rax
        mov     QWORD PTR [rdx],rcx
        test    rax,rax
        je      L403b61
        mov     QWORD PTR [rax+0x8],rcx
L403b61:
        pop     rbx
        mov     rdi,r12
        pop     rbp
        pop     r12
        {disp32} jmp     L401180
        nop     DWORD PTR [rax]

// wg_pubkey_hashtable_remove (0x48 bytes)

L403b70:
        push    rbp
        lea     rbp,[rdi+0x4010]
        push    rbx
        mov     rdi,rbp
        mov     rbx,rsi
        call    L4010b0
        mov     rax,QWORD PTR [rbx+0x348]
        test    rax,rax
        je      L403bae
        mov     rdx,QWORD PTR [rbx+0x340]
        mov     QWORD PTR [rax],rdx
        test    rdx,rdx
        je      L403ba3
        mov     QWORD PTR [rdx+0x8],rax
L403ba3:
        mov     QWORD PTR [rbx+0x348],0x0
L403bae:
        mov     rdi,rbp
        pop     rbx
        pop     rbp
        {disp32} jmp     L401180
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// wg_pubkey_hashtable_lookup (0xa2 bytes)

L403bc0:
        push    rbp
        mov     rbp,rdi
        push    rbx
        mov     rbx,rsi
        add     DWORD PTR gs:[rip+0x559d],0x200  // 409170 <__preempt_count>
        mov     esi,0x20
        lea     rdx,[rdi+0x4000]
        mov     rdi,rbx
        call    L401150
        and     eax,0x7ff
        mov     rdi,QWORD PTR [rbp+rax*8+0x0]
        test    rdi,rdi
        jne     L403c04
        jmp     L403c43
L403bf8:
        mov     rdi,QWORD PTR [rdi+0x340]
        test    rdi,rdi
        je      L403c43
L403c04:
        sub     rdi,0x340
        test    rdi,rdi
        je      L403c43
        mov     rcx,QWORD PTR [rdi+0x148]
        cmp     QWORD PTR [rbx],rcx
        jne     L403bf8
        mov     rdx,QWORD PTR [rdi+0x150]
        cmp     QWORD PTR [rbx+0x8],rdx
        jne     L403bf8
        mov     rsi,QWORD PTR [rdi+0x158]
        cmp     QWORD PTR [rbx+0x10],rsi
        jne     L403bf8
        mov     rax,QWORD PTR [rdi+0x160]
        cmp     QWORD PTR [rbx+0x18],rax
        jne     L403bf8
L403c43:
        call    L401050
        mov     esi,0x200
        mov     rbx,rax
        lea     rdi,[rip+0x0]  // 403c57 <wg_pubkey_hashtable_lookup+0x97>
        call    L401100
        mov     rax,rbx
        pop     rbx
        pop     rbp
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// wg_index_hashtable_alloc (0x41 bytes)

L403c70:
        mov     ecx,0xffffffff
        mov     edx,0xcc0
        mov     esi,0x1
        mov     edi,0x10008
        call    L401200
        mov     rcx,rax
        test    rax,rax
        je      L403cad
        mov     edx,0x10000
        xor     esi,esi
        mov     rdi,rax
        call    L401140
        mov     DWORD PTR [rax+0x10000],0x0
        mov     rcx,rax
L403cad:
        mov     rax,rcx
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// wg_index_hashtable_insert (0x102 bytes)

L403cc0:
        push    r12
        lea     r12,[rdi+0x10000]
        push    rbp
        mov     rbp,rdi
        mov     rdi,r12
        push    rbx
        mov     rbx,rsi
        call    L4011b0
        mov     rax,QWORD PTR [rbx+0x10]
        test    rax,rax
        je      L403cfa
        mov     rdx,QWORD PTR [rbx+0x8]
        mov     QWORD PTR [rax],rdx
        test    rdx,rdx
        je      L403cf2
        mov     QWORD PTR [rdx+0x8],rax
L403cf2:
        mov     QWORD PTR [rbx+0x10],0x0
L403cfa:
        mov     rdi,r12
        call    L401070
        add     DWORD PTR gs:[rip+0x5463],0x200  // 409170 <__preempt_count>
L403d0d:
        call    L4011a0
        mov     edx,eax
        mov     DWORD PTR [rbx+0x1c],eax
        and     edx,0x1fff
        mov     rdx,QWORD PTR [rbp+rdx*8+0x0]
        test    rdx,rdx
        je      L403d3e
L403d27:
        sub     rdx,0x8
        test    rdx,rdx
        je      L403d3e
        cmp     eax,DWORD PTR [rdx+0x1c]
        je      L403d0d
        mov     rdx,QWORD PTR [rdx+0x8]
        test    rdx,rdx
        jne     L403d27
L403d3e:
        mov     rdi,r12
        call    L4011b0
        mov     edx,DWORD PTR [rbx+0x1c]
        mov     ecx,edx
        and     ecx,0x1fff
        mov     rax,QWORD PTR [rbp+rcx*8+0x0]
        test    rax,rax
        je      L403d72
L403d5b:
        sub     rax,0x8
        test    rax,rax
        je      L403d72
        cmp     edx,DWORD PTR [rax+0x1c]
        je      L403db5
        mov     rax,QWORD PTR [rax+0x8]
        test    rax,rax
        jne     L403d5b
L403d72:
        mov     rax,QWORD PTR [rbp+rcx*8+0x0]
        lea     rdx,[rbp+rcx*8+0x0]
        lea     rsi,[rbx+0x8]
        mov     QWORD PTR [rbx+0x10],rdx
        mov     QWORD PTR [rbx+0x8],rax
        mov     QWORD PTR [rdx],rsi
        test    rax,rax
        je      L403d94
        mov     QWORD PTR [rax+0x8],rsi
L403d94:
        mov     rdi,r12
        call    L401070
        mov     esi,0x200
        lea     rdi,[rip+0x0]  // 403da8 <wg_index_hashtable_insert+0xe8>
        call    L401100
        mov     eax,DWORD PTR [rbx+0x1c]
        pop     rbx
        pop     rbp
        pop     r12
        ret
L403db5:
        mov     rdi,r12
        call    L401070
        {disp32} jmp     L403d0d
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// wg_index_hashtable_replace (0x84 bytes)

L403dd0:
        push    r13
        push    r12
        lea     r12,[rdi+0x10000]
        push    rbp
        mov     rdi,r12
        mov     rbp,rdx
        push    rbx
        mov     rbx,rsi
        call    L4011b0
        cmp     QWORD PTR [rbx+0x10],0x0
        setne   r13b
        je      L403e42
        mov     eax,DWORD PTR [rbx+0x1c]
        lea     rdx,[rbp+0x8]
        mov     DWORD PTR [rbp+0x1c],eax
        mov     rax,QWORD PTR [rbx+0x8]
        mov     QWORD PTR [rbp+0x8],rax
        mov     rcx,QWORD PTR [rbx+0x10]
        mov     QWORD PTR [rbp+0x10],rcx
        mov     rcx,QWORD PTR [rbp+0x10]
        mov     QWORD PTR [rcx],rdx
        test    rax,rax
        je      L403e24
        mov     rax,QWORD PTR [rbp+0x8]
        mov     QWORD PTR [rax+0x8],rdx
L403e24:
        movabs  rax,0xdead000000000122
        mov     QWORD PTR [rbx+0x8],0x0
        mov     QWORD PTR [rbx+0x10],rax
        mov     QWORD PTR [rbx+0x10],0x0
L403e42:
        mov     rdi,r12
        call    L401070
        mov     eax,r13d
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// wg_index_hashtable_remove (0x3f bytes)

L403e60:
        push    rbp
        lea     rbp,[rdi+0x10000]
        push    rbx
        mov     rdi,rbp
        mov     rbx,rsi
        call    L4011b0
        mov     rax,QWORD PTR [rbx+0x10]
        test    rax,rax
        je      L403e95
        mov     rdx,QWORD PTR [rbx+0x8]
        mov     QWORD PTR [rax],rdx
        test    rdx,rdx
        je      L403e8d
        mov     QWORD PTR [rdx+0x8],rax
L403e8d:
        mov     QWORD PTR [rbx+0x10],0x0
L403e95:
        mov     rdi,rbp
        pop     rbx
        pop     rbp
        {disp32} jmp     L401070
        nop

// wg_index_hashtable_lookup (0x71 bytes)

L403ea0:
        push    rbp
        push    rbx
        add     DWORD PTR gs:[rip+0x52c3],0x200  // 409170 <__preempt_count>
        mov     eax,edx
        and     eax,0x1fff
        mov     rbx,QWORD PTR [rdi+rax*8]
        test    rbx,rbx
        je      L403edd
        mov     rbp,rcx
        sub     rbx,0x8
        jmp     L403eca
L403ec6:
        sub     rbx,0x8
L403eca:
        test    rbx,rbx
        je      L403edd
        cmp     DWORD PTR [rbx+0x1c],edx
        je      L403ef6
        mov     rbx,QWORD PTR [rbx+0x8]
        test    rbx,rbx
        jne     L403ec6
L403edd:
        xor     ebx,ebx
L403edf:
        mov     esi,0x200
        lea     rdi,[rip+0x0]  // 403eeb <wg_index_hashtable_lookup+0x4b>
        call    L401100
        mov     rax,rbx
        pop     rbx
        pop     rbp
        ret
L403ef6:
        and     esi,DWORD PTR [rbx+0x18]
        je      L403edd
        mov     rdi,QWORD PTR [rbx]
        call    L401050
        mov     QWORD PTR [rbx],rax
        test    rax,rax
        je      L403edd
        mov     QWORD PTR [rbp+0x0],rax
        jmp     L403edf
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// blake2s_compress_generic (0x13dd bytes)

L403f20:
        push    r15
        push    r14
        push    r13
        push    r12
        push    rbp
        push    rbx
        sub     rsp,0xf8
        mov     eax,DWORD PTR [rdi+0x20]
        mov     QWORD PTR [rsp+0x40],rdi
        mov     DWORD PTR [rsp+0x4c],eax
        mov     eax,DWORD PTR [rdi+0x24]
        mov     QWORD PTR [rsp+0x68],rdx
        mov     DWORD PTR [rsp+0x74],ecx
        mov     DWORD PTR [rsp+0x48],eax
        mov     QWORD PTR [rsp+0x50],rsi
L403f52:
        mov     eax,DWORD PTR [rsp+0x4c]
        mov     ebx,DWORD PTR [rsp+0x74]
        mov     rcx,QWORD PTR [rsp+0x40]
        mov     rdx,QWORD PTR [rsp+0x50]
        add     eax,ebx
        adc     DWORD PTR [rsp+0x48],0x0
        mov     DWORD PTR [rcx+0x20],eax
        mov     ebp,eax
        mov     DWORD PTR [rsp+0x4c],eax
        mov     eax,DWORD PTR [rsp+0x48]
        mov     DWORD PTR [rcx+0x24],eax
        mov     rax,QWORD PTR [rdx]
        mov     ebx,eax
        mov     QWORD PTR [rsp+0x78],rax
        mov     rsi,rax
        mov     rax,QWORD PTR [rdx+0x8]
        shr     rsi,0x20
        mov     edi,esi
        mov     r15d,eax
        mov     QWORD PTR [rsp+0x80],rax
        mov     rsi,rax
        mov     rax,QWORD PTR [rdx+0x10]
        shr     rsi,0x20
        mov     r12d,esi
        mov     r13d,eax
        mov     QWORD PTR [rsp+0x88],rax
        mov     rsi,rax
        mov     rax,QWORD PTR [rdx+0x18]
        shr     rsi,0x20
        mov     DWORD PTR [rsp+0x4],eax
        mov     r11,rax
        mov     QWORD PTR [rsp+0x90],rax
        mov     rax,QWORD PTR [rdx+0x20]
        shr     r11,0x20
        mov     DWORD PTR [rsp+0x8],r11d
        mov     DWORD PTR [rsp+0xc],eax
        mov     r11,rax
        mov     QWORD PTR [rsp+0x98],rax
        mov     rax,QWORD PTR [rdx+0x28]
        shr     r11,0x20
        mov     DWORD PTR [rsp+0x10],r11d
        mov     DWORD PTR [rsp+0x14],eax
        mov     r11,rax
        mov     QWORD PTR [rsp+0xa0],rax
        mov     rax,QWORD PTR [rdx+0x30]
        shr     r11,0x20
        mov     DWORD PTR [rsp+0x18],r11d
        mov     r11,rax
        mov     DWORD PTR [rsp],esi
        shr     r11,0x20
        mov     DWORD PTR [rsp+0x1c],eax
        mov     DWORD PTR [rsp+0x20],r11d
        mov     QWORD PTR [rsp+0xa8],rax
        mov     rax,QWORD PTR [rdx+0x38]
        mov     r10,QWORD PTR [rcx]
        mov     r9,QWORD PTR [rcx+0x8]
        mov     DWORD PTR [rsp+0x30],edi
        mov     rdx,rax
        mov     DWORD PTR [rsp+0x24],eax
        shr     rdx,0x20
        mov     QWORD PTR [rsp+0xb0],rax
        mov     rax,QWORD PTR [rcx+0x18]
        mov     DWORD PTR [rsp+0x28],edx
        mov     rdx,r10
        shr     rdx,0x20
        mov     DWORD PTR [rsp+0x2c],ebx
        mov     r14d,edx
        mov     rdx,r9
        mov     DWORD PTR [rsp+0x3c],r13d
        shr     rdx,0x20
        mov     DWORD PTR [rsp+0x34],r15d
        mov     r11d,edx
        mov     rdx,QWORD PTR [rcx+0x10]
        mov     ecx,eax
        shr     rax,0x20
        mov     DWORD PTR [rsp+0x38],r12d
        mov     esi,edx
        shr     rdx,0x20
        add     r10d,esi
        add     r14d,edx
        add     r10d,ebx
        add     r14d,r15d
        mov     r15d,DWORD PTR [rsp]
        xor     ebp,r10d
        add     r10d,edi
        mov     edi,DWORD PTR [rsp+0x48]
        mov     r8d,ebp
        xor     r8d,0x510e527f
        xor     edi,r14d
        rol     r8d,0x10
        xor     edi,0x9b05688c
        lea     ebp,[r8+0x6a09e667]
        rol     edi,0x10
        xor     esi,ebp
        lea     ebx,[rdi-0x4498517b]
        ror     esi,0xc
        add     r10d,esi
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        mov     DWORD PTR [rsp+0x58],r8d
        mov     r8,QWORD PTR [rsp+0x40]
        xor     esi,ebp
        ror     esi,0x7
        xor     edx,ebx
        add     r9d,ecx
        add     r14d,r12d
        add     r9d,r13d
        mov     r13d,DWORD PTR [r8+0x28]
        mov     DWORD PTR [rsp+0x5c],esi
        add     r11d,eax
        mov     r12d,DWORD PTR [rsp+0x4]
        ror     edx,0xc
        xor     r13d,r9d
        add     r9d,r15d
        mov     r15d,DWORD PTR [r8+0x2c]
        add     r14d,edx
        mov     esi,r13d
        add     r11d,r12d
        mov     r8d,DWORD PTR [rsp+0x8]
        xor     edi,r14d
        xor     esi,0x1f83d9ab
        xor     r15d,r11d
        ror     edi,0x8
        rol     esi,0x10
        xor     r15d,0x5be0cd19
        add     ebx,edi
        add     r11d,r8d
        lea     r13d,[rsi+0x3c6ef372]
        rol     r15d,0x10
        mov     r8d,DWORD PTR [rsp+0xc]
        xor     edx,ebx
        xor     ecx,r13d
        lea     r12d,[r15-0x5ab00ac6]
        ror     edx,0x7
        ror     ecx,0xc
        xor     eax,r12d
        add     r9d,ecx
        ror     eax,0xc
        xor     esi,r9d
        add     r11d,eax
        ror     esi,0x8
        add     r13d,esi
        xor     ecx,r13d
        ror     ecx,0x7
        xor     r15d,r11d
        add     r10d,r8d
        mov     r8d,DWORD PTR [rsp+0x10]
        add     r10d,edx
        ror     r15d,0x8
        add     r12d,r15d
        xor     r15d,r10d
        add     r10d,r8d
        mov     r8d,DWORD PTR [rsp+0x14]
        rol     r15d,0x10
        xor     eax,r12d
        add     r13d,r15d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r15d,r10d
        ror     r15d,0x8
        add     r13d,r15d
        mov     DWORD PTR [rsp+0x64],r15d
        lea     r15d,[r8+rcx*1]
        mov     r8d,DWORD PTR [rsp+0x58]
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x18]
        xor     edx,r13d
        xor     r8d,r15d
        ror     edx,0x7
        rol     r8d,0x10
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x1c]
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0x7
        add     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x20]
        add     r9d,eax
        xor     edi,r9d
        add     r9d,r14d
        rol     edi,0x10
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0xc
        add     r9d,eax
        xor     edi,r9d
        mov     DWORD PTR [rsp+0x58],r9d
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x60],eax
        mov     r9d,DWORD PTR [rsp+0x24]
        mov     eax,DWORD PTR [rsp+0x5c]
        add     r11d,r9d
        add     r10d,r9d
        mov     r9d,DWORD PTR [rsp+0x14]
        add     r11d,eax
        xor     esi,r11d
        rol     esi,0x10
        add     ebx,esi
        xor     eax,ebx
        mov     r14d,eax
        mov     eax,DWORD PTR [rsp+0x28]
        ror     r14d,0xc
        add     r11d,eax
        add     r11d,r14d
        xor     esi,r11d
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        rol     r8d,0x10
        add     ebp,r8d
        add     r10d,r9d
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x3c]
        ror     r9d,0x7
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0xc]
        mov     DWORD PTR [rsp+0x5c],r9d
        add     r15d,edx
        mov     r9d,DWORD PTR [rsp+0x58]
        xor     edi,r15d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x10]
        rol     edi,0x10
        add     ebx,edi
        add     r9d,r14d
        xor     edx,ebx
        add     r9d,ecx
        ror     edx,0xc
        xor     esi,r9d
        add     r9d,eax
        mov     eax,DWORD PTR [rsp+0x64]
        add     r15d,edx
        rol     esi,0x10
        xor     edi,r15d
        add     r13d,esi
        ror     edi,0x8
        xor     ecx,r13d
        add     ebx,edi
        ror     ecx,0xc
        xor     edx,ebx
        ror     edx,0x7
        add     r9d,ecx
        xor     esi,r9d
        ror     esi,0x8
        mov     DWORD PTR [rsp+0x58],esi
        add     r13d,esi
        mov     esi,DWORD PTR [rsp+0x20]
        xor     ecx,r13d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x60]
        ror     ecx,0x7
        add     r11d,esi
        xor     eax,r11d
        mov     r14d,eax
        mov     eax,esi
        mov     esi,DWORD PTR [rsp+0x4]
        rol     r14d,0x10
        add     r12d,r14d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x30]
        xor     eax,r12d
        ror     eax,0xc
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x1c]
        add     r11d,eax
        add     r10d,edx
        xor     r14d,r11d
        ror     r14d,0x8
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x34]
        rol     r14d,0x10
        xor     eax,r12d
        add     r13d,r14d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        ror     r14d,0x8
        add     r13d,r14d
        mov     DWORD PTR [rsp+0x64],r14d
        mov     r14d,DWORD PTR [rsp+0x2c]
        xor     edx,r13d
        add     r15d,r14d
        ror     edx,0x7
        add     r15d,ecx
        xor     r8d,r15d
        add     r15d,esi
        mov     esi,DWORD PTR [rsp+0x18]
        rol     r8d,0x10
        add     r9d,esi
        mov     esi,DWORD PTR [rsp+0x8]
        add     r12d,r8d
        add     r9d,eax
        xor     ecx,r12d
        xor     edi,r9d
        add     r9d,esi
        ror     ecx,0xc
        mov     esi,DWORD PTR [rsp+0x58]
        rol     edi,0x10
        add     r15d,ecx
        add     ebp,edi
        xor     r8d,r15d
        xor     eax,ebp
        ror     r8d,0x8
        ror     eax,0xc
        add     r12d,r8d
        add     r9d,eax
        xor     ecx,r12d
        xor     edi,r9d
        ror     ecx,0x7
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x60],eax
        mov     eax,DWORD PTR [rsp]
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x5c]
        add     r11d,eax
        xor     esi,r11d
        rol     esi,0x10
        add     ebx,esi
        xor     eax,ebx
        mov     r14d,eax
        mov     eax,DWORD PTR [rsp+0x38]
        ror     r14d,0xc
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x18]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,eax
        mov     eax,DWORD PTR [rsp+0xc]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        add     r10d,eax
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     DWORD PTR [rsp+0x58],ebp
        mov     ebp,r14d
        mov     r14d,DWORD PTR [rsp+0x2c]
        ror     ebp,0x7
        mov     DWORD PTR [rsp+0x5c],ebp
        mov     ebp,DWORD PTR [rsp+0x1c]
        mov     eax,DWORD PTR [rsp]
        add     r15d,ebp
        mov     ebp,DWORD PTR [rsp+0x28]
        add     r15d,edx
        xor     edi,r15d
        rol     edi,0x10
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0xc
        add     r9d,eax
        mov     eax,DWORD PTR [rsp+0x60]
        add     r11d,ebp
        add     r9d,ecx
        mov     ebp,DWORD PTR [rsp+0x64]
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x34]
        xor     esi,r9d
        add     r11d,eax
        add     r15d,edx
        rol     esi,0x10
        xor     ebp,r11d
        add     r9d,r14d
        xor     edi,r15d
        add     r13d,esi
        mov     r14d,ebp
        mov     ebp,DWORD PTR [rsp+0x20]
        ror     edi,0x8
        xor     ecx,r13d
        rol     r14d,0x10
        add     ebx,edi
        ror     ecx,0xc
        add     r12d,r14d
        add     r11d,ebp
        mov     ebp,DWORD PTR [rsp+0x14]
        add     r9d,ecx
        xor     eax,r12d
        xor     edx,ebx
        ror     eax,0xc
        xor     esi,r9d
        ror     edx,0x7
        ror     esi,0x8
        add     r11d,eax
        add     r13d,esi
        xor     r14d,r11d
        xor     ecx,r13d
        ror     ecx,0x7
        ror     r14d,0x8
        add     r10d,ebp
        mov     ebp,DWORD PTR [rsp+0x24]
        add     r10d,edx
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,ebp
        xor     eax,r12d
        mov     ebp,DWORD PTR [rsp+0x58]
        rol     r14d,0x10
        ror     eax,0x7
        add     r13d,r14d
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        ror     r14d,0x8
        add     r13d,r14d
        mov     DWORD PTR [rsp+0x64],r14d
        mov     r14d,DWORD PTR [rsp+0x38]
        xor     edx,r13d
        add     r15d,r14d
        ror     edx,0x7
        mov     r14d,DWORD PTR [rsp+0x30]
        add     r15d,ecx
        mov     DWORD PTR [rsp+0x60],edx
        mov     edx,DWORD PTR [rsp+0x4]
        xor     r8d,r15d
        rol     r8d,0x10
        add     r15d,edx
        mov     edx,DWORD PTR [rsp+0x8]
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0x7
        add     r9d,edx
        mov     edx,DWORD PTR [rsp+0x10]
        add     r9d,eax
        add     r11d,edx
        mov     edx,DWORD PTR [rsp+0x5c]
        xor     edi,r9d
        add     r9d,r14d
        rol     edi,0x10
        add     r11d,edx
        add     ebp,edi
        xor     esi,r11d
        xor     eax,ebp
        rol     esi,0x10
        ror     eax,0xc
        add     ebx,esi
        add     r9d,eax
        xor     edx,ebx
        xor     edi,r9d
        mov     r14d,edx
        mov     edx,DWORD PTR [rsp+0x3c]
        ror     edi,0x8
        ror     r14d,0xc
        add     ebp,edi
        add     r11d,edx
        mov     edx,DWORD PTR [rsp+0x8]
        xor     eax,ebp
        add     r11d,r14d
        ror     eax,0x7
        xor     esi,r11d
        add     r10d,edx
        mov     edx,DWORD PTR [rsp+0x10]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        rol     r8d,0x10
        add     ebp,r8d
        add     r10d,edx
        mov     edx,DWORD PTR [rsp+0x60]
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        mov     DWORD PTR [rsp+0x58],r8d
        xor     r14d,ebp
        mov     r8d,r14d
        mov     r14d,DWORD PTR [rsp+0x30]
        ror     r8d,0x7
        mov     DWORD PTR [rsp+0x5c],r8d
        mov     r8d,DWORD PTR [rsp+0x38]
        add     r15d,r8d
        mov     r8d,DWORD PTR [rsp+0x20]
        add     r15d,edx
        xor     edi,r15d
        add     r9d,r8d
        add     r15d,r14d
        mov     r8d,DWORD PTR [rsp+0x1c]
        rol     edi,0x10
        add     r9d,ecx
        mov     r14d,DWORD PTR [rsp+0x64]
        add     ebx,edi
        xor     esi,r9d
        add     r9d,r8d
        mov     r8d,DWORD PTR [rsp+0x18]
        xor     edx,ebx
        rol     esi,0x10
        ror     edx,0xc
        add     r13d,esi
        add     r15d,edx
        xor     ecx,r13d
        xor     edi,r15d
        ror     ecx,0xc
        ror     edi,0x8
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0x7
        add     r9d,ecx
        add     r11d,r8d
        mov     r8d,DWORD PTR [rsp+0x24]
        add     r11d,eax
        xor     esi,r9d
        xor     r14d,r11d
        add     r11d,r8d
        mov     r8d,DWORD PTR [rsp+0x34]
        ror     esi,0x8
        rol     r14d,0x10
        add     r13d,esi
        add     r12d,r14d
        add     r10d,r8d
        xor     ecx,r13d
        mov     r8d,DWORD PTR [rsp+0x4]
        xor     eax,r12d
        add     r10d,edx
        ror     ecx,0x7
        ror     eax,0xc
        add     r11d,eax
        xor     r14d,r11d
        ror     r14d,0x8
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,r8d
        rol     r14d,0x10
        xor     eax,r12d
        add     r13d,r14d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        ror     r14d,0x8
        mov     DWORD PTR [rsp+0x64],r14d
        mov     r8d,DWORD PTR [rsp]
        add     r13d,r14d
        xor     edx,r13d
        mov     r14d,DWORD PTR [rsp+0x14]
        add     r15d,r8d
        mov     r8d,DWORD PTR [rsp+0x58]
        ror     edx,0x7
        add     r15d,ecx
        xor     r8d,r15d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x3c]
        rol     r8d,0x10
        add     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x2c]
        add     r12d,r8d
        add     r9d,eax
        xor     ecx,r12d
        xor     edi,r9d
        add     r9d,r14d
        ror     ecx,0xc
        rol     edi,0x10
        add     r15d,ecx
        add     ebp,edi
        xor     r8d,r15d
        xor     eax,ebp
        ror     r8d,0x8
        ror     eax,0xc
        add     r12d,r8d
        add     r9d,eax
        xor     ecx,r12d
        xor     edi,r9d
        ror     ecx,0x7
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x58],eax
        mov     eax,DWORD PTR [rsp+0x28]
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x5c]
        add     r11d,eax
        xor     esi,r11d
        rol     esi,0x10
        add     ebx,esi
        xor     eax,ebx
        mov     r14d,eax
        mov     eax,DWORD PTR [rsp+0xc]
        ror     r14d,0xc
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x10]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,eax
        mov     eax,DWORD PTR [rsp+0x2c]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        add     r10d,eax
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     eax,r14d
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x60],eax
        mov     eax,DWORD PTR [rsp]
        add     r15d,eax
        mov     eax,DWORD PTR [rsp+0x8]
        add     r15d,edx
        xor     edi,r15d
        rol     edi,0x10
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0xc
        add     r15d,eax
        mov     eax,DWORD PTR [rsp+0x3c]
        add     r15d,edx
        xor     edi,r15d
        ror     edi,0x8
        add     ebx,edi
        mov     DWORD PTR [rsp+0x5c],edi
        mov     edi,DWORD PTR [rsp+0x34]
        xor     edx,ebx
        add     r9d,edi
        mov     edi,DWORD PTR [rsp+0x14]
        ror     edx,0x7
        add     r9d,ecx
        xor     esi,r9d
        add     r9d,eax
        mov     eax,DWORD PTR [rsp+0x58]
        add     r11d,edi
        mov     edi,DWORD PTR [rsp+0x64]
        rol     esi,0x10
        add     r11d,eax
        add     r13d,esi
        xor     edi,r11d
        xor     ecx,r13d
        mov     r14d,edi
        ror     ecx,0xc
        mov     edi,DWORD PTR [rsp+0x28]
        rol     r14d,0x10
        add     r9d,ecx
        add     r12d,r14d
        xor     esi,r9d
        add     r11d,edi
        mov     edi,DWORD PTR [rsp+0x24]
        xor     eax,r12d
        ror     esi,0x8
        ror     eax,0xc
        add     r13d,esi
        add     r11d,eax
        xor     ecx,r13d
        xor     r14d,r11d
        ror     ecx,0x7
        ror     r14d,0x8
        add     r10d,edi
        mov     edi,DWORD PTR [rsp+0x30]
        add     r10d,edx
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,edi
        xor     eax,r12d
        rol     r14d,0x10
        ror     eax,0x7
        add     r13d,r14d
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        mov     edi,r14d
        mov     r14d,DWORD PTR [rsp+0x60]
        ror     edi,0x8
        add     r13d,edi
        mov     DWORD PTR [rsp+0x64],edi
        mov     edi,DWORD PTR [rsp+0x18]
        xor     edx,r13d
        add     r15d,edi
        ror     edx,0x7
        mov     edi,DWORD PTR [rsp+0x5c]
        add     r15d,ecx
        mov     DWORD PTR [rsp+0x58],edx
        mov     edx,DWORD PTR [rsp+0x1c]
        xor     r8d,r15d
        rol     r8d,0x10
        add     r15d,edx
        mov     edx,DWORD PTR [rsp+0x4]
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0x7
        add     r9d,edx
        mov     edx,DWORD PTR [rsp+0xc]
        add     r9d,eax
        xor     edi,r9d
        add     r9d,edx
        mov     edx,DWORD PTR [rsp+0x38]
        rol     edi,0x10
        add     r11d,edx
        mov     edx,DWORD PTR [rsp+0x20]
        add     ebp,edi
        add     r11d,r14d
        xor     eax,ebp
        xor     esi,r11d
        add     r11d,edx
        ror     eax,0xc
        mov     edx,DWORD PTR [rsp+0x34]
        rol     esi,0x10
        add     r9d,eax
        add     ebx,esi
        xor     edi,r9d
        add     r10d,edx
        mov     edx,DWORD PTR [rsp+0x1c]
        xor     r14d,ebx
        ror     edi,0x8
        ror     r14d,0xc
        add     ebp,edi
        add     r11d,r14d
        xor     eax,ebp
        xor     esi,r11d
        ror     eax,0x7
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        rol     r8d,0x10
        add     ebp,r8d
        add     r10d,edx
        mov     edx,DWORD PTR [rsp+0x4]
        xor     r14d,ebp
        ror     r14d,0xc
        add     r15d,edx
        mov     edx,DWORD PTR [rsp+0x58]
        add     r10d,r14d
        xor     r8d,r10d
        add     r15d,edx
        ror     r8d,0x8
        xor     edi,r15d
        add     ebp,r8d
        rol     edi,0x10
        xor     r14d,ebp
        add     ebx,edi
        ror     r14d,0x7
        xor     edx,ebx
        mov     DWORD PTR [rsp+0x5c],r14d
        mov     r14d,DWORD PTR [rsp+0x14]
        ror     edx,0xc
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x2c]
        add     r15d,edx
        add     r9d,r14d
        xor     edi,r15d
        mov     r14d,DWORD PTR [rsp+0x18]
        add     r9d,ecx
        ror     edi,0x8
        xor     esi,r9d
        add     ebx,edi
        add     r9d,r14d
        rol     esi,0x10
        xor     edx,ebx
        add     r13d,esi
        ror     edx,0x7
        xor     ecx,r13d
        ror     ecx,0xc
        add     r9d,ecx
        xor     esi,r9d
        ror     esi,0x8
        add     r13d,esi
        mov     DWORD PTR [rsp+0x60],esi
        mov     esi,DWORD PTR [rsp+0xc]
        xor     ecx,r13d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x64]
        ror     ecx,0x7
        add     r11d,eax
        xor     esi,r11d
        mov     r14d,esi
        mov     esi,DWORD PTR [rsp+0x38]
        rol     r14d,0x10
        add     r12d,r14d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x3c]
        xor     eax,r12d
        ror     eax,0xc
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x20]
        add     r11d,eax
        add     r10d,edx
        xor     r14d,r11d
        ror     r14d,0x8
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,esi
        rol     r14d,0x10
        xor     eax,r12d
        add     r13d,r14d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        mov     esi,r14d
        mov     r14d,DWORD PTR [rsp+0x28]
        ror     esi,0x8
        add     r13d,esi
        mov     DWORD PTR [rsp+0x64],esi
        mov     esi,DWORD PTR [rsp+0x8]
        xor     edx,r13d
        add     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x24]
        add     r9d,eax
        add     r15d,esi
        mov     esi,DWORD PTR [rsp]
        ror     edx,0x7
        add     r15d,ecx
        xor     edi,r9d
        add     r9d,r14d
        xor     r8d,r15d
        rol     edi,0x10
        add     r15d,esi
        mov     esi,DWORD PTR [rsp+0x60]
        add     ebp,edi
        rol     r8d,0x10
        add     r12d,r8d
        xor     eax,ebp
        xor     ecx,r12d
        ror     eax,0xc
        lea     r14d,[r9+rax*1]
        ror     ecx,0xc
        mov     r9d,DWORD PTR [rsp+0x5c]
        add     r15d,ecx
        mov     DWORD PTR [rsp+0x58],r14d
        xor     edi,r14d
        mov     r14d,DWORD PTR [rsp+0x30]
        xor     r8d,r15d
        ror     edi,0x8
        ror     r8d,0x8
        add     r11d,r14d
        add     ebp,edi
        add     r12d,r8d
        add     r11d,r9d
        xor     eax,ebp
        xor     ecx,r12d
        xor     esi,r11d
        ror     eax,0x7
        ror     ecx,0x7
        rol     esi,0x10
        add     ebx,esi
        xor     r9d,ebx
        mov     r14d,r9d
        mov     r9d,DWORD PTR [rsp+0x10]
        ror     r14d,0xc
        add     r11d,r9d
        mov     r9d,DWORD PTR [rsp+0x1c]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,r9d
        mov     r9d,DWORD PTR [rsp]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        add     r10d,r9d
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x30]
        ror     r9d,0x7
        add     r15d,r14d
        mov     DWORD PTR [rsp+0x5c],r9d
        mov     r9d,DWORD PTR [rsp+0x28]
        add     r15d,edx
        mov     r14d,DWORD PTR [rsp+0x58]
        xor     edi,r15d
        rol     edi,0x10
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0xc
        add     r15d,r9d
        mov     r9d,DWORD PTR [rsp+0x24]
        add     r15d,edx
        add     r14d,r9d
        xor     edi,r15d
        mov     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x20]
        ror     edi,0x8
        add     r9d,ecx
        add     ebx,edi
        xor     esi,r9d
        add     r9d,r14d
        xor     edx,ebx
        rol     esi,0x10
        ror     edx,0x7
        add     r13d,esi
        xor     ecx,r13d
        ror     ecx,0xc
        add     r9d,ecx
        xor     esi,r9d
        ror     esi,0x8
        add     r13d,esi
        mov     DWORD PTR [rsp+0x58],esi
        mov     esi,DWORD PTR [rsp+0x3c]
        xor     ecx,r13d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x64]
        ror     ecx,0x7
        add     r11d,eax
        xor     esi,r11d
        mov     r14d,esi
        mov     esi,DWORD PTR [rsp+0x14]
        rol     r14d,0x10
        add     r12d,r14d
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x2c]
        xor     eax,r12d
        ror     eax,0xc
        add     r11d,eax
        xor     r14d,r11d
        ror     r14d,0x8
        add     r12d,r14d
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x8]
        add     r10d,edx
        xor     eax,r12d
        xor     r14d,r10d
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x38]
        ror     eax,0x7
        rol     r14d,0x10
        add     r13d,r14d
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        ror     r14d,0x8
        mov     DWORD PTR [rsp+0x60],r14d
        add     r13d,r14d
        mov     r14d,DWORD PTR [rsp+0x4]
        xor     edx,r13d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x10]
        ror     edx,0x7
        add     r15d,ecx
        xor     r8d,r15d
        add     r15d,esi
        add     r9d,r14d
        mov     esi,DWORD PTR [rsp+0x34]
        rol     r8d,0x10
        mov     r14d,DWORD PTR [rsp+0xc]
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0x7
        add     r9d,eax
        add     r11d,r14d
        xor     edi,r9d
        add     r9d,esi
        mov     esi,DWORD PTR [rsp+0x58]
        rol     edi,0x10
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0xc
        add     r9d,eax
        xor     edi,r9d
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x64],eax
        mov     eax,DWORD PTR [rsp+0x5c]
        add     r11d,eax
        xor     esi,r11d
        rol     esi,0x10
        add     ebx,esi
        xor     eax,ebx
        mov     r14d,eax
        mov     eax,DWORD PTR [rsp+0x18]
        ror     r14d,0xc
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x20]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,eax
        mov     eax,DWORD PTR [rsp+0x18]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        add     r10d,eax
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     eax,r14d
        mov     r14d,DWORD PTR [rsp+0x8]
        ror     eax,0x7
        add     r15d,r14d
        mov     DWORD PTR [rsp+0x5c],eax
        mov     eax,DWORD PTR [rsp+0x24]
        add     r15d,edx
        xor     edi,r15d
        add     r15d,eax
        mov     eax,DWORD PTR [rsp+0x64]
        rol     edi,0x10
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0xc
        add     r15d,edx
        xor     edi,r15d
        ror     edi,0x8
        add     ebx,edi
        mov     DWORD PTR [rsp+0x70],edi
        mov     edi,DWORD PTR [rsp+0x1c]
        xor     edx,ebx
        add     r9d,edi
        mov     edi,DWORD PTR [rsp+0x30]
        ror     edx,0x7
        add     r9d,ecx
        xor     esi,r9d
        add     r9d,edi
        mov     edi,DWORD PTR [rsp+0x38]
        rol     esi,0x10
        add     r13d,esi
        xor     ecx,r13d
        ror     ecx,0xc
        add     r9d,ecx
        xor     esi,r9d
        add     r11d,edi
        mov     edi,DWORD PTR [rsp+0x60]
        add     r11d,eax
        ror     esi,0x8
        xor     edi,r11d
        add     r13d,esi
        mov     r14d,edi
        mov     edi,DWORD PTR [rsp+0x10]
        xor     ecx,r13d
        rol     r14d,0x10
        ror     ecx,0x7
        add     r12d,r14d
        add     r11d,edi
        mov     edi,DWORD PTR [rsp]
        xor     eax,r12d
        ror     eax,0xc
        add     r10d,edi
        mov     edi,DWORD PTR [rsp+0x2c]
        add     r11d,eax
        add     r10d,edx
        xor     r14d,r11d
        ror     r14d,0x8
        add     r12d,r14d
        xor     r14d,r10d
        add     r10d,edi
        rol     r14d,0x10
        xor     eax,r12d
        add     r13d,r14d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        mov     edi,r14d
        ror     edi,0x8
        add     r13d,edi
        mov     DWORD PTR [rsp+0x60],edi
        mov     edi,DWORD PTR [rsp+0x28]
        xor     edx,r13d
        mov     r14d,DWORD PTR [rsp+0x3c]
        ror     edx,0x7
        add     r15d,edi
        mov     edi,DWORD PTR [rsp+0x70]
        add     r15d,ecx
        xor     r8d,r15d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x4]
        rol     r8d,0x10
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        mov     DWORD PTR [rsp+0x58],r12d
        xor     ecx,r12d
        mov     r12d,DWORD PTR [rsp+0xc]
        ror     ecx,0x7
        add     r9d,r12d
        mov     r12d,DWORD PTR [rsp+0x5c]
        add     r9d,eax
        xor     edi,r9d
        add     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x34]
        rol     edi,0x10
        add     ebp,edi
        add     r11d,r14d
        xor     eax,ebp
        add     r11d,r12d
        ror     eax,0xc
        xor     esi,r11d
        add     r9d,eax
        xor     edi,r9d
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        rol     esi,0x10
        add     ebx,esi
        xor     r12d,ebx
        mov     r14d,r12d
        mov     r12d,DWORD PTR [rsp+0x14]
        ror     r14d,0xc
        add     r11d,r12d
        mov     r12d,DWORD PTR [rsp+0x4]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,r12d
        mov     r12d,DWORD PTR [rsp+0x28]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        add     r10d,r12d
        mov     r12d,DWORD PTR [rsp+0x60]
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        mov     DWORD PTR [rsp+0x5c],r8d
        xor     r14d,ebp
        mov     r8d,r14d
        mov     r14d,DWORD PTR [rsp+0x2c]
        ror     r8d,0x7
        mov     DWORD PTR [rsp+0x64],r8d
        mov     r8d,DWORD PTR [rsp+0x24]
        add     r15d,r8d
        mov     r8d,DWORD PTR [rsp+0x10]
        add     r15d,edx
        xor     edi,r15d
        rol     edi,0x10
        add     ebx,edi
        xor     edx,ebx
        ror     edx,0xc
        add     r15d,r8d
        mov     r8d,DWORD PTR [rsp+0x18]
        add     r11d,r14d
        add     r11d,eax
        add     r15d,edx
        add     r9d,r8d
        xor     r12d,r11d
        mov     r8d,DWORD PTR [rsp+0x38]
        xor     edi,r15d
        add     r9d,ecx
        mov     r14d,r12d
        mov     r12d,DWORD PTR [rsp+0x58]
        ror     edi,0x8
        xor     esi,r9d
        rol     r14d,0x10
        add     r9d,r8d
        mov     r8d,DWORD PTR [rsp+0xc]
        rol     esi,0x10
        add     r12d,r14d
        add     ebx,edi
        add     r13d,esi
        xor     eax,r12d
        add     r11d,r8d
        mov     r8d,DWORD PTR [rsp+0x1c]
        xor     ecx,r13d
        ror     eax,0xc
        xor     edx,ebx
        ror     ecx,0xc
        add     r11d,eax
        ror     edx,0x7
        add     r9d,ecx
        xor     r14d,r11d
        xor     esi,r9d
        ror     r14d,0x8
        ror     esi,0x8
        add     r13d,esi
        xor     ecx,r13d
        ror     ecx,0x7
        add     r12d,r14d
        add     r10d,r8d
        mov     r8d,DWORD PTR [rsp+0x34]
        add     r10d,edx
        xor     eax,r12d
        xor     r14d,r10d
        add     r10d,r8d
        mov     r8d,DWORD PTR [rsp+0x5c]
        ror     eax,0x7
        rol     r14d,0x10
        add     r13d,r14d
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        xor     r14d,r10d
        ror     r14d,0x8
        add     r13d,r14d
        mov     DWORD PTR [rsp+0x58],r14d
        mov     r14d,DWORD PTR [rsp+0x20]
        xor     edx,r13d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x8]
        ror     edx,0x7
        add     r15d,ecx
        xor     r8d,r15d
        add     r15d,r14d
        mov     r14d,DWORD PTR [rsp+0x30]
        rol     r8d,0x10
        add     r12d,r8d
        add     r9d,r14d
        mov     r14d,DWORD PTR [rsp+0x3c]
        xor     ecx,r12d
        ror     ecx,0xc
        add     r15d,ecx
        xor     r8d,r15d
        ror     r8d,0x8
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0x7
        add     r9d,eax
        xor     edi,r9d
        add     r9d,r14d
        rol     edi,0x10
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0xc
        add     r9d,eax
        xor     edi,r9d
        ror     edi,0x8
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x5c],eax
        mov     eax,DWORD PTR [rsp+0x14]
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x64]
        add     r11d,eax
        xor     esi,r11d
        rol     esi,0x10
        add     ebx,esi
        xor     eax,ebx
        mov     r14d,eax
        mov     eax,DWORD PTR [rsp]
        ror     r14d,0xc
        add     r11d,eax
        mov     eax,DWORD PTR [rsp+0x14]
        add     r11d,r14d
        xor     esi,r11d
        add     r10d,eax
        mov     eax,DWORD PTR [rsp+0x34]
        ror     esi,0x8
        add     ebx,esi
        xor     r14d,ebx
        ror     r14d,0x7
        add     r10d,r14d
        xor     r8d,r10d
        rol     r8d,0x10
        add     ebp,r8d
        xor     r14d,ebp
        add     r10d,eax
        ror     r14d,0xc
        add     r10d,r14d
        xor     r8d,r10d
        ror     r8d,0x8
        add     ebp,r8d
        xor     r14d,ebp
        mov     eax,r14d
        ror     eax,0x7
        mov     DWORD PTR [rsp+0x14],eax
        mov     eax,DWORD PTR [rsp+0xc]
        lea     r14d,[rax+r15*1]
        mov     r15d,DWORD PTR [rsp+0x8]
        mov     eax,DWORD PTR [rsp+0x3c]
        add     r14d,edx
        xor     edi,r14d
        add     r9d,r15d
        add     r14d,eax
        mov     eax,DWORD PTR [rsp+0x4]
        rol     edi,0x10
        add     r9d,ecx
        mov     r15d,DWORD PTR [rsp+0x30]
        add     ebx,edi
        xor     esi,r9d
        add     r9d,eax
        mov     eax,DWORD PTR [rsp+0x5c]
        xor     edx,ebx
        rol     esi,0x10
        ror     edx,0xc
        add     r13d,esi
        add     r14d,edx
        xor     ecx,r13d
        xor     edi,r14d
        ror     ecx,0xc
        ror     edi,0x8
        add     r9d,ecx
        add     ebx,edi
        xor     esi,r9d
        xor     edx,ebx
        ror     edx,0x7
        ror     esi,0x8
        add     r11d,r15d
        mov     r15d,DWORD PTR [rsp+0x58]
        add     r11d,eax
        add     r13d,esi
        mov     DWORD PTR [rsp+0x4],esi
        mov     esi,DWORD PTR [rsp]
        xor     r15d,r11d
        xor     ecx,r13d
        rol     r15d,0x10
        add     r11d,esi
        mov     esi,DWORD PTR [rsp+0x28]
        ror     ecx,0x7
        add     r12d,r15d
        xor     eax,r12d
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x18]
        ror     eax,0xc
        add     r10d,edx
        add     r11d,eax
        xor     r15d,r11d
        ror     r15d,0x8
        add     r12d,r15d
        xor     r15d,r10d
        add     r10d,esi
        mov     esi,DWORD PTR [rsp+0x10]
        rol     r15d,0x10
        xor     eax,r12d
        add     r13d,r15d
        ror     eax,0x7
        xor     edx,r13d
        ror     edx,0xc
        add     r10d,edx
        mov     DWORD PTR [rsp+0xb8],r10d
        xor     r10d,r15d
        ror     r10d,0x8
        add     r13d,r10d
        mov     DWORD PTR [rsp+0xf4],r10d
        mov     DWORD PTR [rsp+0xe0],r13d
        xor     r13d,edx
        lea     edx,[rsi+r14*1]
        mov     esi,DWORD PTR [rsp+0x24]
        ror     r13d,0x7
        add     edx,ecx
        xor     r8d,edx
        add     edx,esi
        mov     DWORD PTR [rsp+0xcc],r13d
        rol     r8d,0x10
        add     r12d,r8d
        xor     ecx,r12d
        ror     ecx,0xc
        add     edx,ecx
        mov     DWORD PTR [rsp+0xbc],edx
        xor     edx,r8d
        mov     r8d,DWORD PTR [rsp+0x38]
        ror     edx,0x8
        add     r12d,edx
        mov     DWORD PTR [rsp+0xe8],edx
        lea     edx,[r8+r9*1]
        mov     r8d,DWORD PTR [rsp+0x1c]
        add     edx,eax
        mov     DWORD PTR [rsp+0xe4],r12d
        xor     r12d,ecx
        xor     edi,edx
        add     edx,r8d
        ror     r12d,0x7
        rol     edi,0x10
        mov     DWORD PTR [rsp+0xd0],r12d
        add     ebp,edi
        xor     eax,ebp
        ror     eax,0xc
        add     edx,eax
        mov     DWORD PTR [rsp+0xc0],edx
        xor     edx,edi
        ror     edx,0x8
        add     ebp,edx
        mov     DWORD PTR [rsp+0xec],edx
        mov     DWORD PTR [rsp+0xd8],ebp
        xor     ebp,eax
        mov     eax,DWORD PTR [rsp+0x20]
        ror     ebp,0x7
        mov     DWORD PTR [rsp+0xd4],ebp
        mov     edx,DWORD PTR [rsp+0x14]
        add     eax,r11d
        mov     esi,DWORD PTR [rsp+0x4]
        mov     r14d,DWORD PTR [rsp+0x2c]
        add     eax,edx
        mov     rcx,QWORD PTR [rsp+0x40]
        xor     esi,eax
        rol     esi,0x10
        add     ebx,esi
        xor     edx,ebx
        ror     edx,0xc
        add     eax,r14d
        add     eax,edx
        xor     esi,eax
        mov     DWORD PTR [rsp+0xc4],eax
        ror     esi,0x8
        add     ebx,esi
        mov     DWORD PTR [rsp+0xf0],esi
        mov     DWORD PTR [rsp+0xdc],ebx
        xor     ebx,edx
        lea     rdx,[rsp+0xd8]
        ror     ebx,0x7
        mov     DWORD PTR [rsp+0xc8],ebx
L4052b9:
        mov     eax,DWORD PTR [rcx]
        xor     eax,DWORD PTR [rdx-0x20]
        add     rdx,0x4
        add     rcx,0x4
        xor     eax,DWORD PTR [rdx-0x4]
        mov     DWORD PTR [rcx-0x4],eax
        lea     rax,[rsp+0xf8]
        cmp     rax,rdx
        jne     L4052b9
        add     QWORD PTR [rsp+0x50],0x40
        sub     QWORD PTR [rsp+0x68],0x1
        {disp32} jne     L403f52
        add     rsp,0xf8
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
        nop     DWORD PTR [rax]

// blake2s_update (0xad bytes)

L405300:
        push    r14
        push    r13
        mov     r13d,0x40
        push    r12
        push    rbp
        mov     rbp,rdi
        push    rbx
        mov     edi,DWORD PTR [rdi+0x70]
        sub     r13d,edi
        test    rdx,rdx
        je      L405346
        mov     r12,rsi
        mov     rbx,rdx
        lea     r14,[rbp+0x30]
        cmp     r13,rdx
        jb      L40534f
        cmp     rbx,0x40
        ja      L405382
L405331:
        mov     eax,DWORD PTR [rbp+0x70]
        mov     rdx,rbx
        mov     rsi,r12
        lea     rdi,[r14+rax*1]
        call    L401040
        add     DWORD PTR [rbp+0x70],ebx
L405346:
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        ret
L40534f:
        add     rdi,r14
        mov     rdx,r13
        sub     rbx,r13
        add     r12,r13
        call    L401040
        mov     ecx,0x40
        mov     rsi,r14
        mov     rdi,rbp
        mov     edx,0x1
        call    L403f20
        mov     DWORD PTR [rbp+0x70],0x0
        cmp     rbx,0x40
        jbe     L405331
L405382:
        lea     r13,[rbx+0x3f]
        mov     rsi,r12
        mov     ecx,0x40
        mov     rdi,rbp
        shr     r13,0x6
        sub     r13,0x1
        mov     rdx,r13
        shl     r13,0x6
        call    L403f20
        add     r12,r13
        sub     rbx,r13
        jmp     L405331
        nop     DWORD PTR [rax]

// blake2s_final (0x77 bytes)

L4053b0:
        push    r12
        mov     edx,0x40
        push    rbp
        mov     rbp,rsi
        xor     esi,esi
        push    rbx
        mov     rbx,rdi
        mov     DWORD PTR [rdi+0x28],0xffffffff
        mov     edi,DWORD PTR [rdi+0x70]
        lea     r12,[rbx+0x30]
        sub     edx,edi
        add     rdi,r12
        call    L401140
        mov     ecx,DWORD PTR [rbx+0x70]
        mov     rsi,r12
        mov     rdi,rbx
        mov     edx,0x1
        call    L403f20
        mov     edx,DWORD PTR [rbx+0x74]
        mov     rdi,rbp
        mov     rsi,rbx
        call    L401040
        lea     rdi,[rbx+0x8]
        mov     rcx,rbx
        xor     eax,eax
        and     rdi,0xfffffffffffffff8
        mov     QWORD PTR [rbx],0x0
        sub     rcx,rdi
        mov     QWORD PTR [rbx+0x70],0x0
        add     ecx,0x78
        shr     ecx,0x3
        rep     stos QWORD PTR es:[rdi],rax
        pop     rbx
        pop     rbp
        pop     r12
        ret
        // nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// hchacha_block (0x5 bytes)

L405430:
        {disp32} jmp     L405880
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// chacha_crypt (0xe9 bytes)

L405440:
        push    r15
        xor     eax,eax
        push    r14
        mov     r14,rdx
        mov     edx,ecx
        push    r13
        push    r12
        push    rbp
        mov     ebp,r8d
        push    rbx
        mov     rbx,rdi
        sub     rsp,0x58
        lea     r15,[rsp+0x18]
        mov     DWORD PTR [rsp+0x4],ecx
        mov     ecx,0x8
        mov     rdi,r15
        mov     QWORD PTR [rsp+0x8],rsi
        rep     stos QWORD PTR es:[rdi],rax
        cmp     edx,0x3f
        {disp32} jbe     L405524
        lea     r12d,[rdx-0x40]
        shr     r12d,0x6
        add     r12d,0x1
        mov     rax,r12
        mov     r12,rsi
        shl     rax,0x6
        mov     QWORD PTR [rsp+0x10],rax
        lea     r13,[r14+rax*1]
L40549c:
        mov     edx,ebp
        mov     rsi,r15
        mov     rdi,rbx
        call    L4057e0
        xor     eax,eax
L4054ab:
        mov     rdx,QWORD PTR [r14+rax*1]
        xor     rdx,QWORD PTR [r15+rax*1]
        mov     QWORD PTR [r12+rax*1],rdx
        add     rax,0x8
        cmp     rax,0x40
        jne     L4054ab
        add     r14,0x40
        add     r12,0x40
        cmp     r14,r13
        jne     L40549c
        mov     rcx,QWORD PTR [rsp+0x10]
        and     DWORD PTR [rsp+0x4],0x3f
        add     QWORD PTR [rsp+0x8],rcx
L4054dd:
        mov     eax,DWORD PTR [rsp+0x4]
        test    eax,eax
        jne     L4054f4
        add     rsp,0x58
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L4054f4:
        mov     edx,ebp
        mov     rsi,r15
        mov     rdi,rbx
        call    L4057e0
        mov     ecx,DWORD PTR [rsp+0x4]
        mov     rdx,r15
        mov     rsi,r13
        mov     rdi,QWORD PTR [rsp+0x8]
        call    L406c50
        add     rsp,0x58
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L405524:
        mov     r13,r14
        jmp     L4054dd
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00

// chacha_permute (0x2a5 bytes)

L405530:
        push    r15
        mov     eax,esi
        push    r14
        sub     eax,0xc
        push    r13
        push    r12
        mov     r12,rdi
        push    rbp
        push    rbx
        sub     rsp,0x20
        and     eax,0xfffffff7
        mov     DWORD PTR [rsp+0x10],esi
        {disp32} jne     L4057c7
L405553:
        mov     edx,DWORD PTR [r12+0x34]
        mov     r8d,DWORD PTR [r12+0x2c]
        mov     QWORD PTR [rsp+0x18],r12
        mov     esi,DWORD PTR [r12+0x14]
        mov     ebp,DWORD PTR [r12+0x18]
        mov     DWORD PTR [rsp+0x4],0x0
        mov     edi,DWORD PTR [r12+0x1c]
        mov     r9d,DWORD PTR [r12+0x28]
        mov     DWORD PTR [rsp+0xc],r8d
        mov     r13d,DWORD PTR [r12+0x3c]
        mov     r15d,DWORD PTR [r12]
        mov     DWORD PTR [rsp],edx
        mov     eax,DWORD PTR [r12+0x10]
        mov     ecx,DWORD PTR [r12+0x30]
        mov     DWORD PTR [rsp+0x14],esi
        mov     ebx,DWORD PTR [r12+0x4]
        mov     r11d,DWORD PTR [r12+0x8]
        mov     DWORD PTR [rsp+0x8],edi
        mov     r14d,DWORD PTR [r12+0x38]
        mov     r10d,DWORD PTR [r12+0xc]
        mov     edi,DWORD PTR [r12+0x20]
        mov     esi,DWORD PTR [r12+0x24]
        mov     r12d,r13d
        mov     r13d,r9d
        mov     r9d,ebp
        mov     ebp,DWORD PTR [rsp+0x14]
L4055cc:
        mov     edx,DWORD PTR [rsp]
        add     ebx,ebp
        add     r15d,eax
        add     r11d,r9d
        xor     ecx,r15d
        xor     r14d,r11d
        rol     ecx,0x10
        xor     edx,ebx
        rol     r14d,0x10
        rol     edx,0x10
        add     edi,ecx
        add     r13d,r14d
        mov     DWORD PTR [rsp],edx
        mov     edx,DWORD PTR [rsp+0x8]
        xor     eax,edi
        xor     r9d,r13d
        mov     r8d,DWORD PTR [rsp]
        rol     eax,0xc
        rol     r9d,0xc
        add     r10d,edx
        add     r15d,eax
        add     r11d,r9d
        add     esi,r8d
        xor     r12d,r10d
        mov     r8d,DWORD PTR [rsp+0xc]
        xor     ecx,r15d
        rol     r12d,0x10
        xor     ebp,esi
        rol     ecx,0x8
        xor     r14d,r11d
        add     r8d,r12d
        rol     ebp,0xc
        xor     edx,r8d
        mov     DWORD PTR [rsp+0x8],r8d
        add     ebx,ebp
        mov     r8d,edx
        mov     edx,DWORD PTR [rsp]
        rol     r8d,0xc
        xor     edx,ebx
        rol     edx,0x8
        rol     r14d,0x8
        add     edi,ecx
        add     r10d,r8d
        xor     eax,edi
        xor     r12d,r10d
        add     esi,edx
        add     r13d,r14d
        rol     eax,0x7
        rol     r12d,0x8
        xor     ebp,esi
        xor     r9d,r13d
        mov     DWORD PTR [rsp+0xc],eax
        mov     eax,DWORD PTR [rsp+0x8]
        rol     ebp,0x7
        rol     r9d,0x7
        add     r15d,ebp
        add     ebx,r9d
        add     eax,r12d
        xor     r12d,r15d
        xor     ecx,ebx
        rol     r12d,0x10
        xor     r8d,eax
        rol     ecx,0x10
        rol     r8d,0x7
        add     r13d,r12d
        add     eax,ecx
        add     r11d,r8d
        xor     ebp,r13d
        mov     DWORD PTR [rsp+0x8],eax
        xor     edx,r11d
        rol     ebp,0xc
        rol     edx,0x10
        mov     DWORD PTR [rsp],edx
        mov     edx,DWORD PTR [rsp+0xc]
        add     r10d,edx
        xor     r14d,r10d
        rol     r14d,0x10
        xor     r9d,eax
        mov     eax,DWORD PTR [rsp]
        add     r15d,ebp
        rol     r9d,0xc
        add     esi,r14d
        xor     r12d,r15d
        add     edi,eax
        mov     eax,edx
        mov     edx,DWORD PTR [rsp]
        add     ebx,r9d
        xor     r8d,edi
        xor     ecx,ebx
        xor     eax,esi
        rol     r12d,0x8
        rol     r8d,0xc
        rol     ecx,0x8
        add     r13d,r12d
        add     r11d,r8d
        rol     eax,0xc
        xor     ebp,r13d
        xor     edx,r11d
        add     r10d,eax
        rol     ebp,0x7
        rol     edx,0x8
        xor     r14d,r10d
        mov     DWORD PTR [rsp],edx
        mov     edx,DWORD PTR [rsp+0x8]
        rol     r14d,0x8
        add     esi,r14d
        add     edx,ecx
        xor     eax,esi
        xor     r9d,edx
        mov     DWORD PTR [rsp+0xc],edx
        mov     edx,DWORD PTR [rsp]
        rol     eax,0x7
        rol     r9d,0x7
        add     edi,edx
        xor     r8d,edi
        rol     r8d,0x7
        add     DWORD PTR [rsp+0x4],0x2
        mov     DWORD PTR [rsp+0x8],r8d
        mov     r8d,DWORD PTR [rsp+0x4]
        cmp     DWORD PTR [rsp+0x10],r8d
        {disp32} jg      L4055cc
        mov     DWORD PTR [rsp+0x14],ebp
        mov     ebp,r9d
        mov     r9d,r13d
        mov     r13d,r12d
        mov     r12,QWORD PTR [rsp+0x18]
        mov     r8d,DWORD PTR [rsp+0xc]
        mov     DWORD PTR [r12+0x4],ebx
        mov     ebx,DWORD PTR [rsp+0x14]
        mov     DWORD PTR [r12],r15d
        mov     DWORD PTR [r12+0x14],ebx
        mov     ebx,DWORD PTR [rsp+0x8]
        mov     DWORD PTR [r12+0x3c],r13d
        mov     DWORD PTR [r12+0x30],ecx
        mov     DWORD PTR [r12+0x8],r11d
        mov     DWORD PTR [r12+0x34],edx
        mov     DWORD PTR [r12+0xc],r10d
        mov     DWORD PTR [r12+0x38],r14d
        mov     DWORD PTR [r12+0x28],r9d
        mov     DWORD PTR [r12+0x2c],r8d
        mov     DWORD PTR [r12+0x18],ebp
        mov     DWORD PTR [r12+0x20],edi
        mov     DWORD PTR [r12+0x1c],ebx
        mov     DWORD PTR [r12+0x24],esi
        mov     DWORD PTR [r12+0x10],eax
L4057b8:
        add     rsp,0x20
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
L4057c7:
        nop
        ud2
        nop
        test    esi,esi
        {disp32} jg      L405553
        jmp     L4057b8
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// chacha_block_generic (0x92 bytes)

L4057e0:
        push    r12
        mov     r12,rsi
        mov     esi,edx
        push    rbp
        push    rbx
        mov     rbx,rdi
        sub     rsp,0x40
        mov     rax,QWORD PTR [rdi]
        mov     rbp,rsp
        mov     QWORD PTR [rsp],rax
        mov     rax,QWORD PTR [rdi+0x8]
        mov     QWORD PTR [rsp+0x8],rax
        mov     rax,QWORD PTR [rdi+0x10]
        mov     QWORD PTR [rsp+0x10],rax
        mov     rax,QWORD PTR [rdi+0x18]
        mov     QWORD PTR [rsp+0x18],rax
        mov     rax,QWORD PTR [rdi+0x20]
        mov     QWORD PTR [rsp+0x20],rax
        mov     rax,QWORD PTR [rdi+0x28]
        mov     QWORD PTR [rsp+0x28],rax
        mov     rax,QWORD PTR [rdi+0x30]
        mov     QWORD PTR [rsp+0x30],rax
        mov     rax,QWORD PTR [rdi+0x38]
        mov     rdi,rbp
        mov     QWORD PTR [rsp+0x38],rax
        call    L405530
        xor     eax,eax
L405843:
        mov     edx,DWORD PTR [rbx+rax*1]
        add     edx,DWORD PTR [rbp+rax*1+0x0]
        mov     DWORD PTR [r12+rax*1],edx
        add     rax,0x4
        cmp     rax,0x40
        jne     L405843
        xor     eax,eax
        mov     rdi,rbp
        mov     ecx,0x8
        add     DWORD PTR [rbx+0x30],0x1
        rep     stos QWORD PTR es:[rdi],rax
        add     rsp,0x40
        pop     rbx
        pop     rbp
        pop     r12
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// hchacha_block_generic (0x92 bytes)

L405880:
        push    rbp
        push    rbx
        mov     rbx,rsi
        mov     esi,edx
        sub     rsp,0x40
        mov     rax,QWORD PTR [rdi]
        mov     rbp,rsp
        mov     QWORD PTR [rsp],rax
        mov     rax,QWORD PTR [rdi+0x8]
        mov     QWORD PTR [rsp+0x8],rax
        mov     rax,QWORD PTR [rdi+0x10]
        mov     QWORD PTR [rsp+0x10],rax
        mov     rax,QWORD PTR [rdi+0x18]
        mov     QWORD PTR [rsp+0x18],rax
        mov     rax,QWORD PTR [rdi+0x20]
        mov     QWORD PTR [rsp+0x20],rax
        mov     rax,QWORD PTR [rdi+0x28]
        mov     QWORD PTR [rsp+0x28],rax
        mov     rax,QWORD PTR [rdi+0x30]
        mov     QWORD PTR [rsp+0x30],rax
        mov     rax,QWORD PTR [rdi+0x38]
        mov     rdi,rbp
        mov     QWORD PTR [rsp+0x38],rax
        call    L405530
        mov     rax,QWORD PTR [rsp]
        mov     rdi,rbp
        mov     ecx,0x8
        mov     QWORD PTR [rbx],rax
        mov     rax,QWORD PTR [rsp+0x8]
        mov     QWORD PTR [rbx+0x8],rax
        mov     rax,QWORD PTR [rsp+0x30]
        mov     QWORD PTR [rbx+0x10],rax
        mov     rax,QWORD PTR [rsp+0x38]
        mov     QWORD PTR [rbx+0x18],rax
        xor     eax,eax
        rep     stos QWORD PTR es:[rdi],rax
        add     rsp,0x40
        pop     rbx
        pop     rbp
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// __chacha20poly1305_encrypt (0x1d8 bytes)

L405920:
        push    rbp
        mov     eax,0x80000000
        mov     rbp,rsp
        push    r15
        push    r14
        mov     r14,r8
        mov     r8d,0x14
        push    r13
        mov     r13,rdx
        mov     rdx,0xffffffff80000000
        push    r12
        push    rbx
        mov     rbx,r9
        and     rsp,0xfffffffffffffff0
        sub     rsp,0x190
        mov     QWORD PTR [rsp+0x10],rsi
        xor     esi,esi
        add     rax,0x40c000
        lea     r12,[rsp+0x40]
        mov     QWORD PTR [rsp+0x8],rcx
        mov     rcx,QWORD PTR [rip+0x37f7]  // 409168 <page_offset_base>
        setb    sil
        lea     r15,[rsp+0x20]
        mov     QWORD PTR [rsp+0x18],rdi
        mov     rdi,r12
        mov     QWORD PTR [rsp+0x20],0x0
        sub     rdx,rcx
        test    rsi,rsi
        cmovne  rdx,QWORD PTR [rip+0x37c7]  // 409160 <phys_base>
        mov     QWORD PTR [rsp+0x28],0x0
        mov     rsi,r15
        mov     QWORD PTR [rsp+0x30],0x0
        add     rax,rdx
        mov     QWORD PTR [rsp+0x38],0x0
        and     rax,0xfffffffffffff000
        lea     rdx,[rax+rcx*1]
        xor     eax,eax
        mov     ecx,0x29
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,r9
        mov     ecx,0x20
        mov     QWORD PTR [rsp],rdx
        call    L405440
        mov     rsi,r15
        mov     rdi,r12
        call    L406630
        mov     rsi,QWORD PTR [rsp+0x8]
        mov     edx,r14d
        mov     rdi,r12
        call    L406670
        mov     rax,r14
        and     eax,0xf
        {disp32} jne     L405ac8
L405a06:
        mov     rdx,QWORD PTR [rsp+0x10]
        mov     rsi,QWORD PTR [rsp+0x18]
        mov     ecx,r13d
        mov     rdi,rbx
        mov     r8d,0x14
        mov     DWORD PTR [rsp+0x8],r13d
        call    L405440
        mov     edx,DWORD PTR [rsp+0x8]
        mov     rsi,QWORD PTR [rsp+0x18]
        mov     rdi,r12
        call    L406670
        mov     rax,r13
        and     eax,0xf
        {disp32} jne     L405ae0
L405a43:
        mov     edx,0x10
        mov     rsi,r15
        mov     rdi,r12
        mov     QWORD PTR [rsp+0x20],r14
        mov     QWORD PTR [rsp+0x28],r13
        call    L406670
        mov     rsi,QWORD PTR [rsp+0x18]
        mov     rdi,r12
        add     rsi,r13
        call    L406740
        lea     rdi,[rbx+0x8]
        mov     rcx,rbx
        xor     eax,eax
        and     rdi,0xfffffffffffffff8
        mov     QWORD PTR [rbx],0x0
        sub     rcx,rdi
        mov     QWORD PTR [rbx+0x38],0x0
        add     ecx,0x40
        shr     ecx,0x3
        rep     stos QWORD PTR es:[rdi],rax
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rsp+0x30],0x0
        mov     QWORD PTR [rsp+0x38],0x0
        lea     rsp,[rbp-0x28]
        pop     rbx
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        pop     rbp
        ret
L405ac8:
        mov     rsi,QWORD PTR [rsp]
        mov     edx,0x10
        mov     rdi,r12
        sub     edx,eax
        call    L406670
        {disp32} jmp     L405a06
L405ae0:
        mov     rsi,QWORD PTR [rsp]
        mov     edx,0x10
        mov     rdi,r12
        sub     edx,eax
        call    L406670
        {disp32} jmp     L405a43
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// __chacha20poly1305_decrypt (0x1d4 bytes)

L405b00:
        push    rbp
        mov     eax,0x80000000
        mov     rbp,rsp
        push    r15
        mov     r15,rsi
        xor     esi,esi
        push    r14
        push    r13
        push    r12
        push    rbx
        mov     rbx,rdx
        mov     rdx,0xffffffff80000000
        and     rsp,0xfffffffffffffff0
        sub     rsp,0x190
        add     rax,0x40c000
        mov     QWORD PTR [rsp+0x18],rcx
        mov     rcx,QWORD PTR [rip+0x362a]  // 409168 <page_offset_base>
        setb    sil
        lea     r12,[rsp+0x40]
        mov     QWORD PTR [rsp+0x10],rdi
        mov     rdi,r12
        sub     rdx,rcx
        test    rsi,rsi
        cmovne  rdx,QWORD PTR [rip+0x3603]  // 409160 <phys_base>
        mov     QWORD PTR [rsp+0x8],r9
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        add     rax,rdx
        mov     QWORD PTR [rsp+0x30],0x0
        and     rax,0xfffffffffffff000
        mov     QWORD PTR [rsp+0x38],0x0
        lea     rdx,[rax+rcx*1]
        xor     eax,eax
        mov     ecx,0x29
        rep     stos QWORD PTR es:[rdi],rax
        mov     QWORD PTR [rsp],rdx
        cmp     rbx,0xf
        {disp32} jbe     L405cd0
        lea     r14,[rsp+0x20]
        mov     rdi,r9
        mov     r13,r8
        mov     ecx,0x20
        mov     r8d,0x14
        mov     rsi,r14
        call    L405440
        mov     rsi,r14
        mov     rdi,r12
        call    L406630
        mov     rsi,QWORD PTR [rsp+0x18]
        mov     edx,r13d
        mov     rdi,r12
        call    L406670
        mov     rax,r13
        and     eax,0xf
        {disp32} jne     L405ca0
L405bf0:
        sub     rbx,0x10
        mov     rsi,r15
        mov     rdi,r12
        mov     edx,ebx
        mov     DWORD PTR [rsp+0x18],ebx
        call    L406670
        mov     rax,rbx
        and     eax,0xf
        {disp32} jne     L405cb8
L405c11:
        mov     edx,0x10
        mov     rsi,r14
        mov     rdi,r12
        mov     QWORD PTR [rsp+0x28],rbx
        mov     QWORD PTR [rsp+0x20],r13
        call    L406670
        mov     rsi,r14
        mov     rdi,r12
        call    L406740
        lea     rsi,[r15+rbx*1]
        mov     edx,0x10
        mov     rdi,r14
        call    L406bd0
        test    rax,rax
        sete    bl
        jne     L405c6b
        mov     ecx,DWORD PTR [rsp+0x18]
        mov     rsi,QWORD PTR [rsp+0x10]
        mov     r8d,0x14
        mov     rdx,r15
        mov     rdi,QWORD PTR [rsp+0x8]
        call    L405440
L405c6b:
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rsp+0x30],0x0
        mov     QWORD PTR [rsp+0x38],0x0
L405c8f:
        lea     rsp,[rbp-0x28]
        mov     eax,ebx
        pop     rbx
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        pop     rbp
        ret
L405ca0:
        mov     rsi,QWORD PTR [rsp]
        mov     edx,0x10
        mov     rdi,r12
        sub     edx,eax
        call    L406670
        {disp32} jmp     L405bf0
L405cb8:
        mov     rsi,QWORD PTR [rsp]
        mov     edx,0x10
        mov     rdi,r12
        sub     edx,eax
        call    L406670
        {disp32} jmp     L405c11
L405cd0:
        xor     ebx,ebx
        jmp     L405c8f
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// chacha20poly1305_crypt_sg_inplace (0x553 bytes)

L405ce0:
        push    rbp
        mov     rbp,rsp
        push    r15
        push    r14
        push    r13
        push    r12
        mov     r12,rsi
        push    rbx
        mov     rbx,rdx
        mov     edx,0x80000000
        mov     rax,rdx
        and     rsp,0xfffffffffffffff0
        sub     rsp,0x250
        mov     rsi,QWORD PTR [rip+0x345b]  // 409168 <page_offset_base>
        mov     QWORD PTR [rsp+0x10],rdi
        xor     edi,edi
        add     rax,0x40c000
        setb    dil
        mov     QWORD PTR [rsp+0x18],rcx
        mov     rcx,0xffffffff80000000
        sub     rcx,rsi
        test    rdi,rdi
        cmovne  rcx,QWORD PTR [rip+0x3428]  // 409160 <phys_base>
        lea     rdi,[rsp+0x100]
        add     rax,rcx
        mov     ecx,0x29
        and     rax,0xfffffffffffff000
        add     rax,rsi
        mov     QWORD PTR [rsp+0x20],rax
        xor     eax,eax
        rep     stos QWORD PTR es:[rdi],rax
        mov     ecx,0x9
        lea     rdi,[rsp+0xb8]
        rep     stos QWORD PTR es:[rdi],rax
        mov     ecx,0x8
        lea     rdi,[rsp+0x30]
        rep     stos QWORD PTR es:[rdi],rax
        cmp     r12,rdx
        {disp32} jae     L406137
        mov     rdx,QWORD PTR [r9+0x10]
        mov     rsi,QWORD PTR [r9]
        movabs  rdi,0x3320646e61707865
        mov     QWORD PTR [rsp+0x58],r8
        mov     rcx,QWORD PTR [r9+0x8]
        mov     rax,QWORD PTR [r9+0x18]
        mov     QWORD PTR [rsp+0x78],rdi
        movabs  rdi,0x6b20657479622d32
        mov     QWORD PTR [rsp+0x40],rdx
        mov     QWORD PTR [rsp+0x98],rdx
        mov     rdx,QWORD PTR [rsp+0x20]
        mov     QWORD PTR [rsp+0x30],rsi
        mov     QWORD PTR [rsp+0x38],rcx
        mov     QWORD PTR [rsp+0x80],rdi
        lea     rdi,[rsp+0x78]
        mov     QWORD PTR [rsp+0x88],rsi
        lea     rsi,[rsp+0x30]
        mov     QWORD PTR [rsp+0x90],rcx
        mov     ecx,0x20
        mov     QWORD PTR [rsp+0xb0],r8
        mov     r8d,0x14
        mov     QWORD PTR [rsp+0x48],rax
        mov     QWORD PTR [rsp+0xa0],rax
        mov     QWORD PTR [rsp+0x50],0x0
        mov     QWORD PTR [rsp+0xa8],0x0
        call    L405440
        lea     rsi,[rsp+0x30]
        lea     rdi,[rsp+0x100]
        call    L406630
        cmp     QWORD PTR [rsp+0x18],0x0
        {disp32} jne     L406142
L405e44:
        mov     rbx,QWORD PTR [rsp+0x10]
        mov     rdi,rbx
        call    L4011e0
        mov     rsi,rbx
        mov     ecx,0x3
        mov     ebx,r12d
        mov     edx,eax
        lea     rdi,[rsp+0xb8]
        call    L401120
        xor     esi,esi
        test    r12d,r12d
        {disp32} je      L406184
        mov     QWORD PTR [rsp+0x28],rsi
        mov     QWORD PTR [rsp+0x8],r12
        jmp     L405ee3
L405e82:
        cmp     QWORD PTR [rsp+0x28],0x0
        {disp32} jne     L405f3e
L405e8e:
        xor     r13d,r13d
        cmp     r15,0x3f
        {disp32} jbe     L405f8c
L405e9b:
        cmp     r15,r12
        {disp32} jb      L4060f0
L405ea4:
        mov     rdx,r14
        mov     rsi,r14
        mov     r8d,0x14
        mov     ecx,r15d
        lea     rdi,[rsp+0x78]
        add     r14,r15
        call    L405440
L405ec0:
        test    r13,r13
        {disp32} jne     L4060b4
L405ec9:
        mov     ecx,DWORD PTR [rbp+0x10]
        test    ecx,ecx
        {disp32} jne     L405f9d
        sub     ebx,DWORD PTR [rsp+0xc8]
        test    ebx,ebx
        {disp32} jle     L405fd3
L405ee3:
        lea     rdi,[rsp+0xb8]
        call    L401080
        test    al,al
        {disp32} je      L405fd3
        mov     rax,QWORD PTR [rsp+0xc8]
        movsxd  r12,ebx
        mov     esi,DWORD PTR [rbp+0x10]
        mov     r14,QWORD PTR [rsp+0xc0]
        cmp     r12,rax
        cmovbe  rax,r12
        mov     r15,rax
        test    esi,esi
        {disp32} jne     L405e82
        mov     edx,eax
        mov     rsi,r14
        lea     rdi,[rsp+0x100]
        call    L406670
        cmp     QWORD PTR [rsp+0x28],0x0
        {disp32} je      L405e8e
L405f3e:
        mov     rax,QWORD PTR [rsp+0x28]
        mov     r13d,0x40
        mov     rsi,r14
        mov     rdi,r14
        sub     r13,rax
        cmp     r13,r15
        cmova   r13,r15
        add     rax,0x30
        lea     rdx,[rsp+rax*1]
        mov     ecx,r13d
        sub     r15,r13
        add     r14,r13
        call    L406c50
        mov     rax,QWORD PTR [rsp+0x28]
        add     rax,r13
        xor     r13d,r13d
        and     eax,0x3f
        mov     QWORD PTR [rsp+0x28],rax
        cmp     r15,0x3f
        {disp32} ja      L405e9b
L405f8c:
        cmp     r15,r12
        {disp32} je      L405ea4
        mov     r13,r15
        {disp32} jmp     L405ec0
L405f9d:
        mov     rax,QWORD PTR [rsp+0xc8]
        mov     rsi,QWORD PTR [rsp+0xc0]
        lea     rdi,[rsp+0x100]
        cmp     r12,rax
        cmovbe  rax,r12
        mov     rdx,rax
        call    L406670
        sub     ebx,DWORD PTR [rsp+0xc8]
        test    ebx,ebx
        {disp32} jg      L405ee3
L405fd3:
        mov     r12,QWORD PTR [rsp+0x8]
        mov     rax,r12
        and     eax,0xf
        je      L405ff9
        mov     edx,0x10
        mov     rsi,QWORD PTR [rsp+0x20]
        lea     rdi,[rsp+0x100]
        sub     edx,eax
        call    L406670
L405ff9:
        mov     rax,QWORD PTR [rsp+0x18]
        mov     edx,0x10
        lea     rsi,[rsp+0x30]
        lea     rdi,[rsp+0x100]
        mov     QWORD PTR [rsp+0x38],r12
        mov     QWORD PTR [rsp+0x30],rax
        call    L406670
        cmp     ebx,0xfffffff1
        {disp32} jge     L4061ae
        mov     eax,DWORD PTR [rbp+0x10]
        movsxd  rbx,ebx
        test    eax,eax
        {disp32} jne     L406100
        lea     rsi,[rsp+0x30]
        lea     rdi,[rsp+0x100]
        call    L406740
        mov     rsi,QWORD PTR [rsp+0xc0]
        mov     edx,0x10
        add     rbx,QWORD PTR [rsp+0xc8]
        lea     rdi,[rsp+0x30]
        add     rsi,rbx
        call    L406bd0
        test    rax,rax
        lea     rdi,[rsp+0xb8]
        sete    bl
        call    L4010c0
L40607d:
        xor     eax,eax
        lea     rdi,[rsp+0x78]
        mov     ecx,0x8
        rep     stos QWORD PTR es:[rdi],rax
        lea     rsi,[rsp+0x78]
        mov     ecx,0x8
        lea     rdi,[rsp+0x30]
        rep     stos QWORD PTR es:[rdi],rax
        lea     rax,[rsp+0x30]
L4060a3:
        lea     rsp,[rbp-0x28]
        mov     eax,ebx
        pop     rbx
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        pop     rbp
        ret
L4060b4:
        mov     rdx,QWORD PTR [rsp+0x20]
        mov     r8d,0x14
        mov     ecx,0x40
        lea     rsi,[rsp+0x30]
        lea     rdi,[rsp+0x78]
        call    L405440
        mov     ecx,r13d
        mov     rsi,r14
        mov     rdi,r14
        lea     rdx,[rsp+0x30]
        call    L406c50
        mov     QWORD PTR [rsp+0x28],r13
        {disp32} jmp     L405ec9
L4060f0:
        mov     r13,r15
        and     r15,0xffffffffffffffc0
        and     r13d,0x3f
        {disp32} jmp     L405ea4
L406100:
        mov     rsi,QWORD PTR [rsp+0xc0]
        add     rbx,QWORD PTR [rsp+0xc8]
        lea     rdi,[rsp+0x100]
        add     rsi,rbx
        mov     ebx,0x1
        call    L406740
        lea     rdi,[rsp+0xb8]
        call    L4010c0
        {disp32} jmp     L40607d
L406137:
        nop
        ud2
        nop
        xor     ebx,ebx
        {disp32} jmp     L4060a3
L406142:
        mov     r14,QWORD PTR [rsp+0x18]
        mov     rsi,rbx
        lea     rdi,[rsp+0x100]
        mov     edx,r14d
        call    L406670
        mov     rax,r14
        and     eax,0xf
        {disp32} je      L405e44
        mov     rsi,QWORD PTR [rsp+0x20]
        mov     edx,0x10
        lea     rdi,[rsp+0x100]
        sub     edx,eax
        call    L406670
        {disp32} jmp     L405e44
L406184:
        mov     rax,QWORD PTR [rsp+0x18]
        mov     edx,0x10
        lea     rsi,[rsp+0x30]
        lea     rdi,[rsp+0x100]
        mov     QWORD PTR [rsp+0x38],0x0
        mov     QWORD PTR [rsp+0x30],rax
        call    L406670
L4061ae:
        lea     rdi,[rsp+0xb8]
        call    L4010c0
        lea     rsi,[rsp+0x40]
        lea     rdi,[rsp+0x100]
        call    L406740
        mov     rbx,QWORD PTR [rsp+0x10]
        mov     rdi,rbx
        call    L4011e0
        movsxd  rdx,DWORD PTR [rbp+0x10]
        mov     r9d,DWORD PTR [rbp+0x10]
        mov     rdi,rbx
        mov     esi,eax
        lea     rax,[rsp+0x30]
        mov     r8,r12
        mov     ecx,0x10
        shl     rdx,0x4
        xor     r9d,0x1
        mov     ebx,0x1
        add     rdx,rax
        call    L401130
        mov     edx,DWORD PTR [rbp+0x10]
        test    edx,edx
        {disp32} jne     L40607d
        mov     edx,0x10
        lea     rsi,[rsp+0x40]
        lea     rdi,[rsp+0x30]
        call    L406bd0
        test    rax,rax
        sete    bl
        {disp32} jmp     L40607d
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// chacha20poly1305_encrypt_sg_inplace (0x9 bytes)

L406240:
        push    0x1
        call    L405ce0
        pop     rdx
        ret
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00

// chacha20poly1305_decrypt_sg_inplace (0x16 bytes)

L406250:
        cmp     rsi,0xf
        jbe     L406263
        push    0x0
        sub     rsi,0x10
        call    L405ce0
        pop     rdx
        ret
L406263:
        xor     eax,eax
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// chacha20poly1305_encrypt (0xce bytes)

L406270:
        push    r14
        movabs  r14,0x3320646e61707865
        push    rbx
        sub     rsp,0x70
        mov     rax,QWORD PTR [rsp+0x88]
        mov     QWORD PTR [rsp+0x8],r9
        mov     QWORD PTR [rsp+0x30],r14
        movabs  r14,0x6b20657479622d32
        mov     rbx,QWORD PTR [rax]
        mov     r11,QWORD PTR [rax+0x8]
        mov     QWORD PTR [rsp+0x68],r9
        lea     r9,[rsp+0x30]
        mov     r10,QWORD PTR [rax+0x10]
        mov     rax,QWORD PTR [rax+0x18]
        mov     QWORD PTR [rsp+0x38],r14
        mov     QWORD PTR [rsp+0x10],rbx
        mov     QWORD PTR [rsp+0x18],r11
        mov     QWORD PTR [rsp+0x20],r10
        mov     QWORD PTR [rsp+0x28],rax
        mov     QWORD PTR [rsp+0x40],rbx
        mov     QWORD PTR [rsp+0x48],r11
        mov     QWORD PTR [rsp+0x50],r10
        mov     QWORD PTR [rsp+0x58],rax
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x60],0x0
        call    L405920
        mov     QWORD PTR [rsp],0x0
        mov     rax,rsp
        mov     QWORD PTR [rsp+0x8],0x0
        mov     QWORD PTR [rsp+0x10],0x0
        lea     rax,[rsp+0x10]
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        add     rsp,0x70
        pop     rbx
        pop     r14
        ret
        xchg    ax,ax

// chacha20poly1305_decrypt (0xe2 bytes)

L406340:
        push    r14
        movabs  r14,0x3320646e61707865
        push    rbx
        sub     rsp,0x70
        mov     rax,QWORD PTR [rsp+0x88]
        mov     QWORD PTR [rsp+0x8],r9
        mov     QWORD PTR [rsp+0x30],r14
        movabs  r14,0x6b20657479622d32
        mov     rbx,QWORD PTR [rax]
        mov     r11,QWORD PTR [rax+0x8]
        mov     QWORD PTR [rsp+0x68],r9
        mov     r10,QWORD PTR [rax+0x10]
        mov     rax,QWORD PTR [rax+0x18]
        mov     QWORD PTR [rsp+0x38],r14
        mov     QWORD PTR [rsp+0x10],rbx
        mov     QWORD PTR [rsp+0x40],rbx
        lea     rbx,[rsp+0x30]
        mov     r9,rbx
        mov     QWORD PTR [rsp+0x18],r11
        mov     QWORD PTR [rsp+0x20],r10
        mov     QWORD PTR [rsp+0x48],r11
        mov     QWORD PTR [rsp+0x50],r10
        mov     QWORD PTR [rsp+0x28],rax
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x58],rax
        mov     QWORD PTR [rsp+0x60],0x0
        call    L405b00
        mov     rdi,rbx
        mov     ecx,0x8
        mov     edx,eax
        xor     eax,eax
        rep     stos QWORD PTR es:[rdi],rax
        mov     QWORD PTR [rsp],0x0
        mov     rax,rsp
        mov     QWORD PTR [rsp+0x8],0x0
        mov     QWORD PTR [rsp+0x10],0x0
        lea     rax,[rsp+0x10]
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        add     rsp,0x70
        mov     eax,edx
        pop     rbx
        pop     r14
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// xchacha_init (0x11b bytes)

L406430:
        push    r14
        push    r13
        movabs  r13,0x3320646e61707865
        push    r12
        movabs  r12,0x6b20657479622d32
        push    rbp
        push    rbx
        mov     rbx,rdi
        sub     rsp,0x30
        mov     rax,QWORD PTR [rdx+0x10]
        mov     rcx,QWORD PTR [rsi+0x10]
        mov     rdi,QWORD PTR [rsi+0x8]
        mov     QWORD PTR [rsp],0x0
        lea     rbp,[rsp+0x10]
        mov     r14,rsp
        mov     QWORD PTR [rsp+0x8],rax
        mov     rax,QWORD PTR [rsi+0x18]
        mov     rsi,QWORD PTR [rsi]
        mov     QWORD PTR [rbx+0x18],rdi
        mov     QWORD PTR [rbx+0x20],rcx
        mov     QWORD PTR [rbx+0x10],rsi
        mov     QWORD PTR [rbx],r13
        mov     QWORD PTR [rbx+0x8],r12
        mov     QWORD PTR [rbx+0x28],rax
        mov     QWORD PTR [rsp+0x28],rax
        mov     eax,DWORD PTR [rdx]
        mov     QWORD PTR [rsp+0x10],rsi
        mov     rsi,rbp
        mov     DWORD PTR [rbx+0x30],eax
        mov     eax,DWORD PTR [rdx+0x4]
        mov     QWORD PTR [rsp+0x18],rdi
        mov     rdi,rbx
        mov     QWORD PTR [rsp+0x20],rcx
        mov     DWORD PTR [rbx+0x34],eax
        mov     eax,DWORD PTR [rdx+0x8]
        mov     DWORD PTR [rbx+0x38],eax
        mov     eax,DWORD PTR [rdx+0xc]
        mov     edx,0x14
        mov     DWORD PTR [rbx+0x3c],eax
        call    L405430
        mov     rax,QWORD PTR [rsp+0x10]
        mov     QWORD PTR [rbx],r13
        mov     QWORD PTR [rbx+0x8],r12
        mov     QWORD PTR [rbx+0x10],rax
        mov     rax,QWORD PTR [rsp+0x18]
        mov     QWORD PTR [rsp+0x10],0x0
        mov     QWORD PTR [rbx+0x18],rax
        mov     rax,QWORD PTR [rsp+0x20]
        mov     QWORD PTR [rsp+0x18],0x0
        mov     QWORD PTR [rbx+0x20],rax
        mov     rax,QWORD PTR [rsp+0x28]
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rbx+0x28],rax
        mov     rax,QWORD PTR [rsp]
        mov     QWORD PTR [rsp+0x28],0x0
        mov     QWORD PTR [rbx+0x30],rax
        mov     rax,QWORD PTR [rsp+0x8]
        mov     QWORD PTR [rbx+0x38],rax
        mov     QWORD PTR [rsp],0x0
        mov     QWORD PTR [rsp+0x8],0x0
        add     rsp,0x30
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        ret
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// xchacha20poly1305_encrypt (0x63 bytes)

L406550:
        push    r15
        xor     eax,eax
        mov     r15,r8
        push    r14
        mov     r14,rcx
        mov     ecx,0x8
        push    r13
        mov     r13,rdx
        mov     rdx,r9
        push    r12
        mov     r12,rsi
        push    rbp
        mov     rbp,rdi
        push    rbx
        sub     rsp,0x40
        mov     rbx,rsp
        mov     rsi,QWORD PTR [rsp+0x78]
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,rbx
        call    L406430
        mov     r9,rbx
        mov     r8,r15
        mov     rcx,r14
        mov     rdx,r13
        mov     rsi,r12
        mov     rdi,rbp
        call    L405920
        add     rsp,0x40
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        xchg    ax,ax

// xchacha20poly1305_decrypt (0x63 bytes)

L4065c0:
        push    r15
        xor     eax,eax
        mov     r15,r8
        push    r14
        mov     r14,rcx
        mov     ecx,0x8
        push    r13
        mov     r13,rdx
        mov     rdx,r9
        push    r12
        mov     r12,rsi
        push    rbp
        mov     rbp,rdi
        push    rbx
        sub     rsp,0x40
        mov     rbx,rsp
        mov     rsi,QWORD PTR [rsp+0x78]
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        mov     rdi,rbx
        call    L406430
        mov     r9,rbx
        mov     r8,r15
        mov     rcx,r14
        mov     rdx,r13
        mov     rsi,r12
        mov     rdi,rbp
        call    L405b00
        add     rsp,0x40
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// poly1305_init (0x40 bytes)

L406630:
        mov     eax,DWORD PTR [rsi+0x10]
        add     rdi,0x40
        mov     DWORD PTR [rdi-0x2c],eax
        mov     eax,DWORD PTR [rsi+0x14]
        mov     DWORD PTR [rdi-0x28],eax
        mov     eax,DWORD PTR [rsi+0x18]
        mov     DWORD PTR [rdi-0x24],eax
        mov     eax,DWORD PTR [rsi+0x1c]
        mov     DWORD PTR [rdi-0x30],0x0
        mov     DWORD PTR [rdi-0x20],eax
        mov     QWORD PTR [rdi-0x18],0x0
        mov     QWORD PTR [rdi-0x10],0x0
        mov     QWORD PTR [rdi-0x8],0x0
        {disp32} jmp     L4067d0

// poly1305_update (0xd0 bytes)

L406670:
        push    r14
        push    r13
        mov     r13,rsi
        push    r12
        mov     r12,rdi
        push    rbp
        push    rbx
        mov     ebp,DWORD PTR [rdi+0x10]
        mov     ebx,edx
        lea     eax,[rbp+rdx*1+0x0]
        cmp     eax,0xf
        jbe     L40669c
        test    ebp,ebp
        jne     L4066eb
        mov     ebp,ebx
        and     ebx,0xf
        and     ebp,0xfffffff0
        test    ebp,ebp
        jne     L4066c9
L40669c:
        test    ebx,ebx
        jne     L4066a9
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        ret
L4066a9:
        mov     edi,DWORD PTR [r12+0x10]
        mov     edx,ebx
        mov     rsi,r13
        add     rdi,r12
        call    L401040
        add     DWORD PTR [r12+0x10],ebx
        pop     rbx
        pop     rbp
        pop     r12
        pop     r13
        pop     r14
        ret
L4066c9:
        mov     ecx,ebp
        mov     rdx,r13
        lea     rdi,[r12+0x28]
        mov     r8d,0x1
        shr     ecx,0x4
        lea     rsi,[r12+0x40]
        add     r13,rbp
        call    L406980
        jmp     L40669c
L4066eb:
        mov     r14d,0x10
        mov     edi,ebp
        lea     ebx,[rbp+rbx*1-0x10]
        sub     r14d,ebp
        add     rdi,r12
        mov     ebp,ebx
        and     ebx,0xf
        mov     rdx,r14
        and     ebp,0xfffffff0
        add     r13,r14
        call    L401040
        lea     rdi,[r12+0x28]
        lea     rsi,[r12+0x40]
        mov     rdx,r12
        mov     r8d,0x1
        mov     ecx,0x1
        call    L406980
        mov     DWORD PTR [r12+0x10],0x0
        test    ebp,ebp
        {disp32} je      L40669c
        jmp     L4066c9

// poly1305_final (0x8b bytes)

L406740:
        push    r12
        lea     r12,[rdi+0x28]
        push    rbp
        mov     rbp,rsi
        push    rbx
        mov     eax,DWORD PTR [rdi+0x10]
        mov     rbx,rdi
        test    eax,eax
        jne     L406797
L406755:
        mov     rdi,r12
        lea     rsi,[rbx+0x14]
        mov     rdx,rbp
        call    L406840
        lea     rdi,[rbx+0x8]
        mov     rcx,rbx
        xor     eax,eax
        and     rdi,0xfffffffffffffff8
        mov     QWORD PTR [rbx],0x0
        mov     QWORD PTR [rbx+0x140],0x0
        sub     rcx,rdi
        add     ecx,0x148
        shr     ecx,0x3
        rep     stos QWORD PTR es:[rdi],rax
        pop     rbx
        pop     rbp
        pop     r12
        ret
L406797:
        lea     edi,[rax+0x1]
        mov     edx,0x10
        xor     esi,esi
        mov     DWORD PTR [rbx+0x10],edi
        sub     edx,edi
        add     rdi,rbx
        mov     BYTE PTR [rbx+rax*1],0x1
        call    L401140
        lea     rsi,[rbx+0x40]
        xor     r8d,r8d
        mov     rdx,rbx
        mov     ecx,0x1
        mov     rdi,r12
        call    L406980
        jmp     L406755
        // nop DWORD PTR [rax+rax*1+0x0]
        .byte   0x0f,0x1f,0x44,0x00,0x00

// poly1305_core_setkey (0x61 bytes)

L4067d0:
        mov     rcx,rdi
        mov     rdi,QWORD PTR [rsi]
        mov     rdx,QWORD PTR [rsi+0x8]
        movabs  rax,0xffc0fffffff
        movabs  rsi,0xfffffc0ffff
        and     rax,rdi
        mov     QWORD PTR [rcx],rax
        mov     rax,rdx
        shr     rdx,0x18
        shld    rax,rdi,0x14
        and     rax,rsi
        movabs  rsi,0xffffffc0f
        mov     QWORD PTR [rcx+0x8],rax
        lea     rax,[rax+rax*4]
        and     rdx,rsi
        shl     rax,0x2
        mov     QWORD PTR [rcx+0x10],rdx
        mov     QWORD PTR [rcx+0x18],rax
        lea     rax,[rdx+rdx*4]
        shl     rax,0x2
        mov     QWORD PTR [rcx+0x20],rax
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        // nop DWORD PTR [rax+0x0]
        .byte   0x0f,0x1f,0x40,0x00

// poly1305_core_emit (0x140 bytes)

L406840:
        push    r12
        mov     r9,rdi
        mov     rcx,rdx
        mov     r8,rsi
        movabs  rsi,0x3ffffffffff
        push    rbp
        push    rbx
        mov     rax,QWORD PTR [rdi+0x8]
        movabs  rdi,0xfffffffffff
        movabs  rbx,0xfffffc0000000000
        mov     r11,rax
        shr     rax,0x2c
        add     rax,QWORD PTR [r9+0x10]
        mov     rdx,rax
        shr     rax,0x2a
        and     r11,rdi
        lea     rax,[rax+rax*4]
        add     rax,QWORD PTR [r9]
        and     rdx,rsi
        mov     r10,rax
        shr     rax,0x2c
        add     rax,r11
        and     r10,rdi
        mov     r9,rax
        shr     rax,0x2c
        add     rax,rdx
        and     r9,rdi
        mov     r11,rax
        shr     rax,0x2a
        lea     rdx,[rax+rax*4]
        and     r11,rsi
        add     rdx,r10
        add     rbx,r11
        mov     r12,rdx
        shr     rdx,0x2c
        and     r12,rdi
        add     rdx,r9
        lea     r9,[r12+0x5]
        mov     rax,r9
        shr     rax,0x2c
        add     rax,rdx
        mov     r10,rax
        shr     r10,0x2c
        add     r10,rbx
        mov     rbx,r10
        mov     rbp,r10
        shr     rbx,0x3f
        sar     rbp,0x3f
        sub     rbx,0x1
        and     r12,rbp
        and     rdx,rbp
        and     r9,rbx
        and     rax,rbx
        and     r9,rdi
        or      r9,r12
        and     rax,rdi
        and     r11,rbp
        and     r10,rbx
        or      rax,rdx
        or      r10,r11
        test    r8,r8
        je      L40695f
        mov     rbx,QWORD PTR [r8]
        mov     r11,QWORD PTR [r8+0x8]
        mov     rdx,rbx
        mov     r8,r11
        shr     r11,0x18
        and     rdx,rdi
        shld    r8,rbx,0x14
        add     r11,r10
        add     rdx,r9
        and     r8,rdi
        mov     r9,rdx
        add     r8,rax
        shr     rdx,0x2c
        mov     rax,rdi
        add     rdx,r8
        and     r9,rdi
        and     rax,rdx
        shr     rdx,0x2c
        add     rdx,r11
        and     rdx,rsi
        mov     r10,rdx
L40695f:
        mov     rdx,rax
        shl     r10,0x18
        pop     rbx
        pop     rbp
        shr     rdx,0x14
        shl     rax,0x2c
        pop     r12
        or      rax,r9
        or      r10,rdx
        mov     QWORD PTR [rcx],rax
        mov     QWORD PTR [rcx+0x8],r10
        ret

// poly1305_core_blocks (0x1b3 bytes)

L406980:
        mov     r9d,ecx
        test    r9d,r9d
        {disp32} je      L406b32
        push    rbp
        mov     rax,rsi
        shl     r9,0x4
        mov     rbp,rsp
        push    r15
        movabs  r15,0xfffffffffff
        push    r14
        mov     r14,rdx
        push    r13
        push    r12
        push    rbx
        mov     rbx,r8
        shl     rbx,0x28
        and     rsp,0xfffffffffffffff0
        sub     rsp,0x40
        mov     r11,QWORD PTR [rax+0x18]
        mov     rcx,QWORD PTR [rdi]
        mov     QWORD PTR [rsp+0x38],rbx
        mov     rbx,QWORD PTR [rsi]
        mov     rsi,QWORD PTR [rsi+0x8]
        mov     rdx,QWORD PTR [rdi+0x10]
        mov     QWORD PTR [rsp+0x20],r11
        mov     QWORD PTR [rsp+0x8],rdi
        mov     QWORD PTR [rsp+0x30],rsi
        mov     rsi,QWORD PTR [rax+0x10]
        mov     rax,QWORD PTR [rax+0x20]
        mov     QWORD PTR [rsp+0x28],rsi
        mov     rsi,QWORD PTR [rdi+0x8]
        mov     rdi,rbx
        mov     QWORD PTR [rsp+0x18],rax
        lea     rax,[r14+r9*1]
        mov     QWORD PTR [rsp+0x10],rax
L406a04:
        mov     rax,QWORD PTR [r14]
        mov     r8,QWORD PTR [r14+0x8]
        mov     r11,QWORD PTR [rsp+0x18]
        mov     rbx,QWORD PTR [rsp+0x30]
        mov     r10,rax
        and     r10,r15
        add     r10,rcx
        mov     rcx,r8
        shr     r8,0x18
        shld    rcx,rax,0x14
        mov     rax,QWORD PTR [rsp+0x38]
        and     rcx,r15
        or      r8,rax
        mov     rax,r10
        add     rcx,rsi
        lea     rsi,[r8+rdx*1]
        mul     rdi
        mov     r8,rax
        mov     rax,r11
        mov     r9,rdx
        mul     rcx
        add     r8,rax
        mov     rax,QWORD PTR [rsp+0x20]
        adc     r9,rdx
        mul     rsi
        add     r8,rax
        mov     rax,rbx
        adc     r9,rdx
        mul     r10
        mov     r12,rax
        mov     rax,rcx
        mov     r13,rdx
        mul     rdi
        add     r12,rax
        mov     rax,r11
        adc     r13,rdx
        mul     rsi
        add     r12,rax
        mov     rax,r10
        adc     r13,rdx
        mul     QWORD PTR [rsp+0x28]
        mov     r10,rax
        mov     rax,rcx
        mov     r11,rdx
        mul     rbx
        mov     rcx,rax
        mov     rbx,rdx
        mov     rax,rsi
        add     rcx,r10
        mov     r10,r8
        adc     rbx,r11
        mul     rdi
        add     rax,rcx
        mov     rcx,r8
        adc     rdx,rbx
        shrd    rcx,r9,0x2c
        and     r10,r15
        xor     ebx,ebx
        add     rcx,r12
        adc     rbx,r13
        mov     r8,rcx
        shrd    rcx,rbx,0x2c
        and     r8,r15
        xor     ebx,ebx
        add     rcx,rax
        mov     rax,QWORD PTR [rsp+0x10]
        adc     rbx,rdx
        add     r14,0x10
        movabs  rdx,0x3ffffffffff
        and     rdx,rcx
        shrd    rcx,rbx,0x2a
        lea     rsi,[rcx+rcx*4]
        add     rsi,r10
        mov     rcx,rsi
        shr     rsi,0x2c
        and     rcx,r15
        add     rsi,r8
        cmp     r14,rax
        {disp32} jne     L406a04
        mov     rdi,QWORD PTR [rsp+0x8]
        mov     QWORD PTR [rdi],rcx
        mov     QWORD PTR [rdi+0x8],rsi
        mov     QWORD PTR [rdi+0x10],rdx
        lea     rsp,[rbp-0x28]
        pop     rbx
        pop     r12
        pop     r13
        pop     r14
        pop     r15
        pop     rbp
        ret
L406b32:
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// curve25519 (0x25 bytes)

L406b40:
        push    rbx
        mov     rbx,rdi
        call    L401220
        mov     rdi,rbx
        mov     edx,0x20
        mov     rsi,0x407120
        call    L406bd0
        pop     rbx
        test    rax,rax
        setne   al
        ret
        // data16 cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00

// curve25519_generate_public (0x55 bytes)

L406b70:
        push    rbp
        mov     edx,0x20
        mov     rbp,rdi
        push    rbx
        mov     rbx,rsi
        mov     rsi,0x407120
        mov     rdi,rbx
        call    L406bd0
        test    rax,rax
        je      L406bc0
        mov     rsi,rbx
        mov     rdi,rbp
        mov     rdx,0x407100
        call    L401220
        mov     rdi,rbp
        mov     edx,0x20
        mov     rsi,0x407120
        call    L406bd0
        pop     rbx
        pop     rbp
        test    rax,rax
        setne   al
        ret
L406bc0:
        xor     eax,eax
        pop     rbx
        pop     rbp
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop

// __crypto_memneq (0x73 bytes)

L406bd0:
        mov     r8,rdx
        cmp     rdx,0x10
        je      L406c31
        xor     eax,eax
        cmp     rdx,0x7
        jbe     L406c13
        lea     rax,[rdx-0x8]
        xor     edx,edx
        shr     rax,0x3
        lea     r9,[rax*8+0x8]
        xor     eax,eax
L406bf5:
        mov     rcx,QWORD PTR [rdi+rdx*1]
        xor     rcx,QWORD PTR [rsi+rdx*1]
        add     rdx,0x8
        or      rax,rcx
        cmp     rdx,r9
        jne     L406bf5
        add     rdi,rdx
        add     rsi,rdx
        and     r8d,0x7
L406c13:
        test    r8,r8
        je      L406c30
        xor     ecx,ecx
L406c1a:
        movzx   edx,BYTE PTR [rdi+rcx*1]
        xor     dl,BYTE PTR [rsi+rcx*1]
        add     rcx,0x1
        movzx   edx,dl
        or      rax,rdx
        cmp     rcx,r8
        jne     L406c1a
L406c30:
        ret
L406c31:
        mov     rax,QWORD PTR [rdi+0x8]
        xor     rax,QWORD PTR [rsi+0x8]
        mov     rdx,QWORD PTR [rsi]
        xor     rdx,QWORD PTR [rdi]
        or      rax,rdx
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// __crypto_xor (0x8c bytes)

L406c50:
        mov     r8,rsi
        mov     r9d,ecx
        mov     rsi,rdx
        cmp     ecx,0x7
        jbe     L406c8f
        lea     ecx,[rcx-0x8]
        xor     eax,eax
        shr     ecx,0x3
        add     ecx,0x1
        shl     rcx,0x3
L406c6d:
        mov     rdx,QWORD PTR [r8+rax*1]
        xor     rdx,QWORD PTR [rsi+rax*1]
        mov     QWORD PTR [rdi+rax*1],rdx
        add     rax,0x8
        cmp     rcx,rax
        jne     L406c6d
        add     rdi,rcx
        add     r8,rcx
        add     rsi,rcx
        and     r9d,0x7
L406c8f:
        cmp     r9d,0x3
        jbe     L406cad
        mov     eax,DWORD PTR [r8]
        xor     eax,DWORD PTR [rsi]
        add     rdi,0x4
        add     r8,0x4
        mov     DWORD PTR [rdi-0x4],eax
        add     rsi,0x4
        sub     r9d,0x4
L406cad:
        cmp     r9d,0x1
        jbe     L406cce
        movzx   eax,WORD PTR [r8]
        xor     ax,WORD PTR [rsi]
        add     rdi,0x2
        add     r8,0x2
        mov     WORD PTR [rdi-0x2],ax
        add     rsi,0x2
        sub     r9d,0x2
L406cce:
        test    r9d,r9d
        je      L406cdb
        movzx   eax,BYTE PTR [r8]
        xor     al,BYTE PTR [rsi]
        mov     BYTE PTR [rdi],al
L406cdb:
        ret

// Padding (0x406cdc to 0x406ce0)

        .byte   0x00,0x00,0x00,0x00


// wg_noise_init (0xb3 bytes)

L406ce0:
        push    rbx
        xor     eax,eax
        mov     ecx,0xf
        sub     rsp,0x78
        mov     rbx,rsp
        mov     rdi,rbx
        rep     stos QWORD PTR es:[rdi],rax
        call    L401300
        mov     rdi,rbx
        movabs  rax,0xbb67ae856b08e647
        mov     edx,0x20
        mov     QWORD PTR [rsp],rax
        mov     rsi,0x409120
        movabs  rax,0xa54ff53a3c6ef372
        mov     QWORD PTR [rsp+0x8],rax
        movabs  rax,0x9b05688c510e527f
        mov     QWORD PTR [rsp+0x10],rax
        movabs  rax,0x5be0cd191f83d9ab
        mov     QWORD PTR [rsp+0x18],rax
        movabs  rax,0x2000000000
        mov     QWORD PTR [rsp+0x70],rax
        mov     QWORD PTR [rsp+0x20],0x0
        mov     QWORD PTR [rsp+0x28],0x0
        call    L405300
        mov     rdi,rbx
        mov     edx,0x22
        mov     rsi,0x407060
        call    L405300
        mov     rdi,rbx
        mov     rsi,0x409140
        call    L4053b0
        add     rsp,0x78
        pop     rbx
        ret
        // cs nop WORD PTR [rax+rax*1+0x0]
        .byte   0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00
        nop     DWORD PTR [rax]

// chacha20poly1305_init (0x3 bytes)

L406da0:
        xor     eax,eax
        ret

// Padding (0x406da3 to 0x406db0)

        .byte   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00


// chacha20poly1305_exit (0x1 bytes)

L406db0:
        ret

// Padding (0x406db1 to 0x407000)

        .byte   0x00
        .byte   0x00
        .byte   0x00
        .byte   0x00
        .byte   0x00
        .byte   0x00
        .byte   0x00
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000

// The read-only data (0x407000 to 0x407140)

        .quad   0x616873646e616826
        .quad   0x6b636f6c3e2d656b
        .quad   0x656b636568632600
        .quad   0x65726365733e2d72
        .quad   0x26006b636f6c5f74
        .quad   0x3e2d65696b6f6f63
        .quad   0x617426006b636f6c
        .quad   0x636f6c3e2d656c62
        .quad   0x72632f62696c006b
        .quad   0x6168632f6f747079
        .quad   0x6c6f703032616863
        .quad   0x00632e3530333179
// identifier_name (0x22 bytes)
        .quad   0x7261754765726957
        .quad   0x32787a2031762064
        .quad   0x6e6f73614a203463
        .quad   0x632e346332787a40
        .quad   0x0000000000006d6f
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
// handshake_name (0x25 bytes)
        .quad   0x4b495f6573696f4e
        .quad   0x3535325f326b7370
        .quad   0x68436168435f3931
        .quad   0x4c425f796c6f5061
        .quad   0x0000007332454b41
// cookie_key_label (0x8 bytes)
        .quad   0x2d2d65696b6f6f63
// mac1_key_label (0x8 bytes)
        .quad   0x2d2d2d2d3163616d
        .quad   0x707972632f62696c
        .quad   0x68636168632f6f74
        .quad   0x2d6b636f6c622d61
        .quad   0x2e636972656e6567
        .quad   0x0000000000000063
// curve25519_base_point (0x20 bytes)
        .quad   0x0000000000000009
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
// curve25519_null_point (0x20 bytes)
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
