# Findings from the x86-64 machine-code proofs of the WireGuard handshake

Status: logged only, as for AArch64 (arm/proofs/wireguard/FINDINGS.md).
Which of these, if any, to report or fix is to be decided at the end of the
project.

Target: Linux 6.18.64 LTS, the same files as for AArch64, compiled by gcc 13
-O2 for x86-64 without the stack protector (see x86/wireguard/README.md),
the image wireguard.elf with SHA-256
06903e50a71dfffcad1dcaecb8bc23f7e5be5bb6609db7e66769d159ea014323. Each
finding names the spec file (in gcc13_O2/) whose theorem shows it.

## The findings for AArch64, on x86-64

The C code is the same, so the findings about it (F1 to F7 for AArch64) hold
for x86-64 too, and the x86-64 theorems show the same behaviour:

- F1: xchacha20poly1305_decrypt does not wipe its ChaCha20 state, with the
  HChaCha20 subkey (xchacha20poly1305_decrypt_spec.ml).
- F2: chacha_crypt leaves the last keystream block in its 64-byte stack
  buffer, which is zeroed only at entry (with REP STOSQ on x86-64)
  (chacha_crypt_spec.ml).
- F3: cookie.c does not wipe its stack copies of the cookie
  (cookie_message_create_spec.ml, cookie_message_consume_spec.ml, and
  cookie_validate_packet_spec.ml for the MACs).
- F4: make_cookie tests whether the secret has expired before taking its
  lock, and replaces it under the lock without testing again
  (make_cookie_spec.ml).
- F5: in wg_noise_handshake_consume_initiation the flood check is an
  unsigned comparison despite the (s64) casts (SETB in the x86-64 code)
  (noise_handshake_consume_initiation_spec.ml).
- F6: wg_noise_handshake_consume_response zeroes its stack copy of the
  static private key but never uses it
  (noise_handshake_consume_response_spec.ml).
- F7: wg_noise_handshake_init is correct only for the peer's own handshake
  (noise_handshake_init_spec.ml has that as a precondition).

## Compiler behaviour that matters for per-function proofs (not bugs)

F8 for AArch64 (a caller relying on a static callee preserving a register
that the procedure call standard lets it change) does not arise on
x86-64: the theorems for all the functions have the frame of the ABI.

X1. Interprocedural value-range propagation, as F9 for AArch64: in the copy
of blake2s() that gcc specializes for cookie.c (blake2s.constprop.0), the
copy of the key into the block buffer is inlined as a move of its last 8
bytes and a loop of 8-byte moves from the start, which is correct only for
key lengths of at least 8. Both callers pass 16 or 32, so the theorem has
that as a precondition. (blake2s_constprop_0_2_spec.ml)

X2. The x86-64 kernel keeps the stack pointer aligned to 8 bytes only
(-mpreferred-stack-boundary=3). The functions with stack variables aligned
to 16 bytes (__chacha20poly1305_encrypt and __chacha20poly1305_decrypt for
the poly1305_desc_ctx, poly1305_core_blocks for its 128-bit values, and
chacha20poly1305_crypt_sg_inplace, which is not used by the handshake)
round the stack pointer down to a multiple of 16 after saving registers, so
where their frame is depends on the alignment at entry. The theorems hold
for every stack pointer, the stack region allowing for the largest
adjustment. (chacha20poly1305_encrypt_inner_spec.ml,
chacha20poly1305_decrypt_inner_spec.ml, poly1305_core_blocks_spec.ml)

X3. A bool result is set with SETcc in the low byte of a register whose
other bytes hold something else, which the ABI allows (the caller may only
use the low byte): __chacha20poly1305_decrypt, for instance, returns
src_len - 16 with its low byte replaced by the result, and its caller
passes that on. The theorems state only the low byte of such results
(word_zx(C_RETURN s):byte). (chacha20poly1305_decrypt_inner_spec.ml and the
other functions that return bool)

X4. In the kernel's code model (-mcmodel=kernel) the code gives some
addresses of its data as immediate operands (24 instructions of the image),
so the image works only at the address that it is linked for, 0x400000
(the predicate wireguard_linked in gcc13_O2/wireguard.ml); the kernel itself
has the same code with the addresses for wherever it is loaded. The
AArch64 image works anywhere. (x86/wireguard/README.md)

## Functions not proved

X5. wg_index_hashtable_insert, wg_index_hashtable_lookup and
wg_pubkey_hashtable_lookup raise the preempt count of the CPU (for
rcu_read_lock_bh) with an ADD to a per-CPU variable addressed through the
GS segment, which the model does not have (on AArch64 they read SP_EL0 for
the same purpose). Their behaviour is assumed, as for AArch64: insert as an
assumed contract (index_hashtable_insert_spec.ml), the lookups as
hypotheses of the theorems of their callers (cookie_message_consume_spec.ml
and the consume functions of noise.c).
