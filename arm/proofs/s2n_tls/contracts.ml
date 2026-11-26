(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contracts for the functions outside the image that s2n-tls calls through  *)
(* its PLT and GOT (see s2n_tls/README.md): functions of the C library and   *)
(* __tls_get_addr of the dynamic linker. Their code is not part of the       *)
(* image, so their behaviour is assumed, as on the wireguard branch: a       *)
(* contract states the behaviour of the function at an address f (which a   *)
(* caller reads from the GOT) in any state where some region (ea,el) of      *)
(* memory, containing its code and any data it uses, has fixed contents ev;  *)
(* the callers require that region not to overlap anything they write. The  *)
(* functions may change the registers that the ABI allows them to, as well  *)
(* as X18 and X30, but no memory except their outputs.                       *)
(*                                                                           *)
(* s2n-tls's thread-local variables (s2n_errno, the debug information about *)
(* the last error and the stack trace) are in the module's block of         *)
(* thread-local storage for the current thread. The code finds a variable   *)
(* by calling __tls_get_addr with the address of the variable's tls_index    *)
(* pair in the GOT, which returns the address of the variable. The contract  *)
(* is given the list of the pairs (address of the tls_index pair, address of *)
(* the variable); it assumes that the block has been allocated, as it is for *)
(* a library loaded with the program (whose thread-local storage is then     *)
(* static), so that __tls_get_addr changes no memory.                        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

let tls_get_addr_contract = new_definition
 `tls_get_addr_contract (f:int64) (ea:int64) (el:num) (ev:num)
                        (vars:(int64#int64)list) <=>
    !idx var returnaddress.
        MEM (idx,var) vars
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  read X0 s = idx /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  read X0 s = var)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30])`;;

(* memset(dst, c, len): each of the len bytes at dst becomes the low byte of *)
(* c, and the result is dst.                                                 *)

let memset_contract = new_definition
 `memset_contract (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !dst c len returnaddress.
        nonoverlapping (dst,val len) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [dst; c; len] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  read X0 s = dst /\
                  !i. i < val len
                      ==> read (memory :> bytes8(word_add dst (word i))) s =
                          word_zx c)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

(* memmove(dst, src, len): the len bytes at dst become the len bytes that    *)
(* were at src (the regions may overlap), and the result is dst.             *)

let memmove_contract = new_definition
 `memmove_contract (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !dst src len x returnaddress.
        nonoverlapping (dst,val len) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x)
             (\s. read PC s = returnaddress /\
                  read X0 s = dst /\
                  read (memory :> bytes(dst,val len)) s = x)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

(* memcpy(dst, src, len): as memmove, for regions that do not overlap.       *)

let memcpy_contract = new_definition
 `memcpy_contract (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !dst src len x returnaddress.
        nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x)
             (\s. read PC s = returnaddress /\
                  read X0 s = dst /\
                  read (memory :> bytes(dst,val len)) s = x)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;
