(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CARVING AND THE HEAP of the lift of the handler of the ClientHello    *)
(* (s2n_establish_session, message type 1), package D2: the connection and   *)
(* the configuration are live blocks of the model of the allocator in the    *)
(* contract of the handler, and the statements of the chain (the three       *)
(* functions of s2n_establish_session_gen_spec.ml and the files it needs)    *)
(* take them apart from the regions of the allocator: the lift instantiates  *)
(* them with the model in which the two blocks are carved out                *)
(* (s2n_hsee_carve.ml: s2n_hsee_carves, _repr and _live for the list         *)
(* [conn,s2n_connection_size; config,s2n_config_size]).                      *)
(*                                                                           *)
(* The lemmas, in the order of the lift:                                     *)
(*                                                                           *)
(*  S2N_HCH_CARVE (entry): the carved model of the environment (the model    *)
(*    axioms, the contracts of malloc and free in the new and the old form,  *)
(*    the bounds of the regions, the apartness of the carved regions from    *)
(*    address 0, (ea,el) and the two blocks), the state of the entry as a    *)
(*    represented state of the carved model, and the facts about the two     *)
(*    blocks (they are apart, do not wrap around, and are different).        *)
(*                                                                           *)
(*  S2N_HCH_BLOCKS: the list `blocks` of the live blocks that the chain      *)
(*    keeps (the live blocks of the carved model but the stored hello) is    *)
(*    S2N_HCH_BLOCKS_OF below; its members are the live blocks of the        *)
(*    original model apart from the connection, the configuration and the    *)
(*    stored hello.                                                          *)
(*                                                                           *)
(*  S2N_HCH_EXIT (exit): the state at the return of the chain is a           *)
(*    represented state of the model with the block of the new message       *)
(*    carved out too (regions2 of the statement of the chain): in the        *)
(*    original model the heap h1 of the post is represented, the connection, *)
(*    the configuration and the block of the message are live in it, every   *)
(*    live block of the entry but the stored hello (cdata) is still live,    *)
(*    and the live blocks of h1 are disjoint and have distinct pointers.     *)
(*                                                                           *)
(*  S2N_HCH_REGIONS_EX, S2N_HCH_FRAME_REGS: the frame of the contract from   *)
(*    that of the statement of s2n_establish_session: every carved region    *)
(*    is inside a region of the original model, and the callee-saved         *)
(*    registers and the stack pointer, which the statement lists among the   *)
(*    registers that may change, keep their values.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_config_size"];;

(* ------------------------------------------------------------------------- *)
(* The entry: the model with the connection and the configuration carved     *)
(* out.                                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_CARVE_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (f:int64) (g:int64) (ea:int64) (el:num) (ev:num) (sk:num)
   (conn:int64) (config:int64) (h:H) (s:armstate).
    allocator_model regions align heap_repr live alloc free /\
    malloc_contract_ib f ea el ev sk regions heap_repr live alloc /\
    free_contract_ib g ea el ev sk regions heap_repr live free /\
    ALL (nonoverlapping (word 0,1)) regions /\
    ALL (nonoverlapping (ea,el)) regions /\
    ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions /\
    heap_repr h s /\
    MEM (conn,s2n_connection_size) (live h) /\
    MEM (config,s2n_config_size) (live h)
    ==> allocator_model
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)
          align
          (s2n_hsee_carves_repr heap_repr live
            [conn,s2n_connection_size; config,s2n_config_size])
          (s2n_hsee_carves_live live
            [conn,s2n_connection_size; config,s2n_config_size])
          alloc free /\
        malloc_contract_ib f ea el ev sk
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)
          (s2n_hsee_carves_repr heap_repr live
            [conn,s2n_connection_size; config,s2n_config_size])
          (s2n_hsee_carves_live live
            [conn,s2n_connection_size; config,s2n_config_size])
          alloc /\
        free_contract_ib g ea el ev sk
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)
          (s2n_hsee_carves_repr heap_repr live
            [conn,s2n_connection_size; config,s2n_config_size])
          (s2n_hsee_carves_live live
            [conn,s2n_connection_size; config,s2n_config_size])
          free /\
        malloc_contract f ea el ev sk
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)
          (s2n_hsee_carves_repr heap_repr live
            [conn,s2n_connection_size; config,s2n_config_size])
          (s2n_hsee_carves_live live
            [conn,s2n_connection_size; config,s2n_config_size])
          alloc /\
        free_contract g ea el ev sk
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)
          (s2n_hsee_carves_repr heap_repr live
            [conn,s2n_connection_size; config,s2n_config_size])
          (s2n_hsee_carves_live live
            [conn,s2n_connection_size; config,s2n_config_size])
          free /\
        s2n_hsee_carves_repr heap_repr live
          [conn,s2n_connection_size; config,s2n_config_size] h s /\
        ALL (\(a:int64,n:num). val a + n < 2 EXP 64)
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions) /\
        ALL (nonoverlapping (word 0,1))
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions) /\
        ALL (nonoverlapping (ea,el))
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions) /\
        ALL (nonoverlapping (conn,s2n_connection_size))
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions) /\
        ALL (nonoverlapping (config,s2n_config_size))
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions) /\
        ~(conn = config) /\
        nonoverlapping (conn,s2n_connection_size) (config,s2n_config_size) /\
        val conn + s2n_connection_size <= 2 EXP 64 /\
        val config + s2n_config_size <= 2 EXP 64`;;

(* ------------------------------------------------------------------------- *)
(* The live blocks that the chain keeps: the blocks of the carved model at   *)
(* the entry but the stored hello.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_BLOCKS_OF = new_definition
 `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) (conn:int64) (config:int64)
                    (cdata:int64) (h:H) : (int64#num)list =
    FILTER (\b. ~(FST b = cdata))
           (s2n_hsee_carves_live live
              [conn,s2n_connection_size; config,s2n_config_size] h)`;;

let S2N_HCH_BLOCKS_STMT =
 `!(live:H->(int64#num)list) (conn:int64) (config:int64) (cdata:int64) (h:H)
   (b:int64#num).
    MEM b (S2N_HCH_BLOCKS_OF live conn config cdata h) <=>
    MEM b (live h) /\ ~(FST b = conn) /\ ~(FST b = config) /\
    ~(FST b = cdata)`;;

(* ------------------------------------------------------------------------- *)
(* The exit: from the heap h1 of the post of the chain (a represented state  *)
(* of the model of the statement of s2n_client_hello_recv, in which the      *)
(* block (p,n) of the new message is carved out of the model of the          *)
(* connection and the configuration, and in which every block of `blocks`    *)
(* is live) to the original model.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_EXIT_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (conn:int64) (config:int64) (cdata:int64) (p:int64) (n:num) (h:H) (h1:H)
   (s0:armstate) (s1:armstate).
    allocator_model regions align heap_repr live alloc free /\
    heap_repr h s0 /\
    MEM (conn,s2n_connection_size) (live h) /\
    MEM (config,s2n_config_size) (live h) /\
    alloc_ib_repr
      (s2n_hsee_carves_repr heap_repr live
        [conn,s2n_connection_size; config,s2n_config_size])
      (s2n_hsee_carves_live live
        [conn,s2n_connection_size; config,s2n_config_size]) p n h1 s1 /\
    (!b. MEM b (S2N_HCH_BLOCKS_OF live conn config cdata h)
         ==> MEM b (alloc_ib_live
               (s2n_hsee_carves_live live
                 [conn,s2n_connection_size; config,s2n_config_size]) p h1))
    ==> heap_repr h1 s1 /\
        MEM (conn,s2n_connection_size) (live h1) /\
        MEM (config,s2n_config_size) (live h1) /\
        MEM (p,n) (live h1) /\
        (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
        ALL (\(a:int64,m:num). ~(a = word 0) /\ aligned align a /\
                               EX (contained (a,m)) regions) (live h1) /\
        PAIRWISE nonoverlapping (live h1) /\
        PAIRWISE (\(a:int64,m:num) (b:int64,k:num). ~(a = b)) (live h1)`;;

(* ------------------------------------------------------------------------- *)
(* The frame. The statement of s2n_establish_session has the callee-saved    *)
(* registers X19, X20, X29, X30 and the stack pointer among those that may   *)
(* change, and the connection and the 8 bytes of the crypto parameters as    *)
(* regions of their own: the contract (s2n_hs_recv_contract_rep) has none of *)
(* them, and the regions of the allocator (in which the connection and the   *)
(* crypto parameters are live blocks) instead of the carved ones. The carved *)
(* regions are in the regions of the original model, and the registers keep  *)
(* their values (R1 is the frame of the registers that the ABI permits, MM   *)
(* that of the memory: both keep the five registers).                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_REGIONS_EX_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (conn:int64) (config:int64) (h:H) (s:armstate).
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\
    heap_repr h s /\
    MEM (conn,s2n_connection_size) (live h) /\
    MEM (config,s2n_config_size) (live h)
    ==> ALL (\r. EX (contained r) regions)
          (s2n_hsee_carves [conn,s2n_connection_size;
                            config,s2n_config_size] regions)`;;

let S2N_HCH_FRAME_REGS_STMT =
 `!(R1:armstate->armstate->bool) (MM:armstate->armstate->bool)
   (s:armstate) (s':armstate).
    (!a b. R1 a b
           ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
               read X29 b = read X29 a /\ read X30 b = read X30 a /\
               read SP b = read SP a) /\
    (!a b. MM a b
           ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
               read X29 b = read X29 a /\ read X30 b = read X30 a /\
               read SP b = read SP a) /\
    (R1 ,, MAYCHANGE [X18; X19; X20; X29; X30; SP] ,, MM) s s' /\
    read X19 s' = read X19 s /\ read X20 s' = read X20 s /\
    read X29 s' = read X29 s /\ read X30 s' = read X30 s /\
    read SP s' = read SP s
    ==> (R1 ,, MAYCHANGE [X18] ,, MM) s s'`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_carve_proof.ml are linked).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCH_CARVE = assume_spec S2N_HCH_CARVE_STMT;;

let S2N_HCH_BLOCKS = assume_spec S2N_HCH_BLOCKS_STMT;;

let S2N_HCH_EXIT = assume_spec S2N_HCH_EXIT_STMT;;

let S2N_HCH_REGIONS_EX = assume_spec S2N_HCH_REGIONS_EX_STMT;;

let S2N_HCH_FRAME_REGS = assume_spec S2N_HCH_FRAME_REGS_STMT;;
