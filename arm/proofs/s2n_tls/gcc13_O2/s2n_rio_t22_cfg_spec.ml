(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PREMISE OF THE PIECE T22 OF s2n_handshake_read_io (assumed).          *)
(*                                                                           *)
(* The failed outcome of s2n_handshake_message_process and of the read keeps *)
(* the configuration (s2n_drv_mp_post and s2n_drv_rd_post, D1b-xii:          *)
(* s2n_cfg_ok and the block of the configuration live). After the call of   *)
(* mp the function only writes registers (the epilogue: it sets the result  *)
(* and restores the saved registers), so the memory at its end is the memory *)
(* at the return of mp; the block of the configuration and the facts of the  *)
(* heap and of the callbacks' region follow from that (s2n_rio_t22_lib.ml),  *)
(* and s2n_cfg_ok too: it reads the memory only. The agreement of s2n_cfg_ok *)
(* with the states that have the same memory is a lemma about the nested     *)
(* definitions of s2n_cfg_ok (s2n_map_only, the predicates of the policy,    *)
(* the default certificates), the lemma that S2N_RT_CFGOK_KEEP of            *)
(* s2n_rio_rt_lib.ml needs for the frames of the error reports: a registers' *)
(* frame is the case with no region. It is assumed here until that lemma is  *)
(* proved.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;

let S2N_RIO_T22_CFG_REGS_STMT =
 `!pc conn (s:armstate) s'.
     s2n_cfg_ok pc conn s /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP]) s s'
     ==> s2n_cfg_ok pc conn s'`;;

let S2N_RIO_T22_CFG_REGS = assume_spec S2N_RIO_T22_CFG_REGS_STMT;;
