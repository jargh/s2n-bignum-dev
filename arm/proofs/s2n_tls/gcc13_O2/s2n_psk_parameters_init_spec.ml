(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_psk_parameters_init(params) in the image: for NULL params, the error  *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise it zeroes the 64 *)
(* bytes of the struct s2n_psk_parameters at params and calls                *)
(* s2n_array_init(params + s2n_psk_parameters__psk_list, s2n_psk_size) (see  *)
(* s2n_array_init_spec.ml), which makes psk_list an empty array of elements  *)
(* of s2n_psk_size bytes; the result is 0 (the code returns -1 if            *)
(* s2n_array_init fails, which it cannot here). So the 64 bytes are 0 except *)
(* the element size of psk_list, s2n_psk_size, at                            *)
(* s2n_psk_parameters__psk_list__element_size.                               *)
(*                                                                           *)
(* The allocator is abstract (utils/alloc_contract.ml), as for               *)
(* s2n_array_init, which needs its contracts; the allocator stays in state   *)
(* h, with the contents cont of its live blocks. The function uses 16 bytes  *)
(* of stack for its frame and, below it, those of s2n_array_init (sk + 224), *)
(* all in the sk + 240 bytes below the stack pointer. The name s2n_psk_size  *)
(* is installed by s2n_early_data_validate_spec.ml.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_psk_parameters_init"; "S2N_ERR_NULL"; "s2n_psk_size";
   "s2n_psk_parameters_size"; "s2n_psk_parameters__psk_list";
   "s2n_psk_parameters__psk_list__element_size"];;

let S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 240)),sk + 240]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_malloc),8; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_memmove),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,s2n_psk_parameters_size)) regions /\
          ALL (nonoverlapping (params,s2n_psk_parameters_size))
           [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 240)),sk + 240])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_parameters_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if params = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(params,s2n_psk_parameters_size)) s =
                  2 EXP (8 * s2n_psk_parameters__psk_list__element_size) *
                  s2n_psk_size))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(params,s2n_psk_parameters_size);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
