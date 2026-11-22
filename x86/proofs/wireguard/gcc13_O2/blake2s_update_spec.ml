(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* blake2s_update(state, in, inlen) of the kernel's lib/crypto/blake2s.c in  *)
(* the image: the state after the bytes d becomes the state after d followed *)
(* by the inlen bytes at in. It copies bytes to the buffer of the state with *)
(* memcpy, called through the PLT, and compresses blocks with                *)
(* blake2s_compress_generic.                                                 *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/blake2s_compress_generic_spec.ml";;

(* The code, as for AArch64: after saving five registers (40 bytes), nothing *)
(* for an empty input; otherwise, if the input does not fill the buffer, a   *)
(* copy of it to the buffer after the bytes there; if it does, a copy of the *)
(* bytes that fill it, a compression of the buffer, a compression of all the *)
(* complete blocks of the rest but the last, if any, directly from the       *)
(* input, and a copy of the remaining 1 to 64 bytes to the buffer.           *)

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contract for memcpy at the address  *)
(* mcpy in the GOT entry, with its code and data in the region (ea,el). The  *)
(* code and blake2s_compress_generic use 344 bytes of stack.                 *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st inp inlen h0 d m outlen mcpy ea el ev pc stackpointer returnaddress.
     memcpy_contract mcpy ea el ev /\
     LENGTH m = val(inlen:int64) /\ LENGTH d + val inlen < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 344),352))
         [(word pc,wireguard_size); (st,120); (inp,val inlen); (ea,el);
          (word(pc + got_memcpy),8)] /\
     ALL (nonoverlapping (st,120))
         [(word pc,wireguard_size); (inp,val inlen); (ea,el);
          (word(pc + got_memcpy),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + blake2s_update) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; inp; inlen] s /\ (read DF s <=> F) /\
               blake2s_state_at st h0 d outlen s /\
               read (memory :> bytes(inp,val inlen)) s = num_of_bytelist m /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               blake2s_state_at st h0 (APPEND d m) outlen s)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(st,120);
                      memory :> bytes(word_sub stackpointer (word 344),344)])`;;

let WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
