(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_parse_ecc(key_share, curve, ecc_params) in the       *)
(* image: the decoding of the elliptic-curve key_exchange of a key share     *)
(* (RFC 8446, 4.2.8.2) for the curve at curve, the struct                    *)
(* s2n_ecc_named_curve (whose share size, the length of the encoded point,   *)
(* is the byte cs at offset 16), from the struct s2n_stuffer at key_share    *)
(* (data pointer data, read and write cursors rc and wc, as in               *)
(* s2n_stuffer_raw_read_spec.ml) into the struct s2n_ecc_evp_params at       *)
(* ecc_params (16 bytes: the curve negotiated_curve at 0 and the key         *)
(* evp_pkey of the library at 8).                                            *)
(*                                                                           *)
(* For a NULL curve the error S2N_ERR_NULL is reported and the result is -1. *)
(* Otherwise the function reads the cs bytes b of the point with             *)
(* s2n_ecc_evp_read_params_point into a blob of its frame, stores curve as   *)
(* negotiated_curve and parses the point into the key with                   *)
(* s2n_ecc_evp_parse_params_point. If the point is accepted, the result is   *)
(* 0; if it is not, negotiated_curve becomes NULL, the key is freed with     *)
(* s2n_ecc_evp_params_free, and the result is that of the free (0), so that  *)
(* a point that the library rejects is not an error: the caller sees a NULL  *)
(* negotiated_curve. A failure of s2n_ecc_evp_read_params_point would give   *)
(* -1.                                                                       *)
(*                                                                           *)
(* The three callees, which use the cryptographic library, are not proved:   *)
(* their behaviour is given by the contracts below (in the style of          *)
(* ../contracts.ml), hypotheses of the statement. The library's verdict on a *)
(* point is the ghost pv curve b of the statement, a function of the curve   *)
(* and the bytes of the point; the library may change the region (lr,ll),    *)
(* which stands for the memory it owns (its key objects and its heap), and   *)
(* uses at most n bytes of stack. The contracts do not model the library's   *)
(* state: they take the objects that s2n passes to it (keys, curves) to be   *)
(* valid, and its GOT and data to be as the loader sets them.                *)
(*                                                                           *)
(* The statement assumes that key_share and ecc_params are not NULL, that    *)
(* the key of ecc_params is NULL on entry (as for the new parameters of its  *)
(* callers), that cs bytes are left before the write cursor of the stuffer   *)
(* and that its data pointer is not NULL, and that the stack does not wrap  *)
(* around the end of the address space (the blob of the point in the frame  *)
(* is then not NULL). It uses 80 bytes of stack for its frame and 2048 more  *)
(* for its callees (the library may use 2048 bytes).                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_parse_ecc"; "s2n_ecc_evp_read_params_point";
   "s2n_ecc_evp_parse_params_point"; "s2n_ecc_evp_params_free";
   "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_ecc_evp_read_params_point(stuffer, n, point), which   *)
(* calls only s2n_stuffer_raw_read in this build: for a 32-bit n, if stuffer *)
(* and point are not NULL, n is not negative, n bytes are left before the    *)
(* write cursor and the data pointer is not NULL, the blob at point gets the *)
(* data pointer data + rc and the size n, the read cursor advances by n and  *)
(* the result is 0; otherwise the result is -1. It uses 80 bytes of stack    *)
(* (its frame and that of s2n_stuffer_raw_read), and may change the 12 bytes *)
(* of the pointer and the size of the blob, the read cursor and the flags of *)
(* the stuffer (raw_read sets the tainted flag) and s2n-tls's thread-local   *)
(* variables.                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_client_key_share_read_point_contract_gcc13_O2 = new_definition
 `s2n_client_key_share_read_point_contract_gcc13_O2
    (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
  !stuffer n point data rc wc returnaddress stackpointer.
     aligned 16 stackpointer /\ val rc <= val wc /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; stuffer,40; point,12] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stuffer,40; point,12] /\
     ALL (nonoverlapping (point,12))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; stuffer,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_read_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\ read X2 s = point /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(stuffer = word 0) /\ ~(point = word 0) /\ ~bit 31 n /\
                   val rc + val n <= val wc /\ ~(data = word 0)
                then read X0 s = word 0 /\
                     read (memory :> bytes64 point) s =
                     word_add data (word(val rc)) /\
                     read (memory :> bytes32(word_add point (word 8))) s = n /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word_add rc n
                else read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80);
                      memory :> bytes(point,12);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_ecc_evp_parse_params_point(point, params): for the    *)
(* blob at point (data pointer pdata, 32-bit size psize, the bytes b of the  *)
(* point at pdata) and the struct s2n_ecc_evp_params at params with the      *)
(* curve curve and a NULL key, the result is 0 if the library accepts the    *)
(* point (pv curve b) and -1 otherwise. It may set the key (8 bytes at       *)
(* params + 8) to any value, change the region (lr,ll) and s2n-tls's         *)
(* thread-local variables, and use n bytes of stack.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_client_key_share_parse_point_contract_gcc13_O2 = new_definition
 `s2n_client_key_share_parse_point_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (lr:int64) (ll:num) (pv:int64->byte list->bool) <=>
  !point params pdata psize curve b returnaddress stackpointer.
     aligned 16 stackpointer /\ ~(point = word 0) /\ ~(params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; point,12; params,16] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll; point,12; params,16] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; point,12; params,16] /\
     nonoverlapping (params,16) (point,12)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_parse_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = point /\ read X1 s = params /\
               read (memory :> bytes64 point) s = pdata /\
               read (memory :> bytes32(word_add point (word 8))) s = psize /\
               read (memory :> bytelist(pdata,val psize)) s = b /\
               read (memory :> bytes64 params) s = curve /\
               read (memory :> bytes64(word_add params (word 8))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = (if pv curve b then word 0 else word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(lr,ll);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_ecc_evp_params_free(params): the key of the struct    *)
(* s2n_ecc_evp_params at params (not NULL) is freed by the library if it is  *)
(* not NULL and becomes NULL, and the result is 0 (the code returns 0 on all *)
(* paths). It may change the region (lr,ll) and use n bytes of stack.       *)
(* ------------------------------------------------------------------------- *)

let s2n_client_key_share_params_free_contract_gcc13_O2 = new_definition
 `s2n_client_key_share_params_free_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (lr:int64) (ll:num) <=>
  !params returnaddress stackpointer.
     aligned 16 stackpointer /\ ~(params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; params,16] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; params,16]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_params_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read (memory :> bytes64(word_add params (word 8))) s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(lr,ll)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key_share curve ecc_params data rc wc cs b pv pc returnaddress
   stackpointer tga tlsb ea el ev lr ll.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 2128 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_client_key_share_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_client_key_share_parse_point_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll pv /\
     s2n_client_key_share_params_free_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll /\
     ~(key_share = word 0) /\ ~(ecc_params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 2128),2128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; key_share,40;
          ecc_params,16] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (key_share,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ecc_params,16] /\
     ALL (nonoverlapping (ecc_params,16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(curve = word 0)
      ==> val rc + val cs <= val wc /\ ~(data = word 0) /\
          ALL (nonoverlapping (word_add curve (word 16),1))
           [word_sub stackpointer (word 2128),2128] /\
          ALL (nonoverlapping (word_add data (word(val rc)),val cs))
           [word_sub stackpointer (word 2128),2128; tlsb,libs2n_tls_size;
            lr,ll; key_share,40; ecc_params,16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_key_share_parse_ecc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key_share /\ read X1 s = curve /\
               read X2 s = ecc_params /\
               (~(curve = word 0)
                ==> read (memory :> bytes8(word_add curve (word 16))) s =
                    cs) /\
               read (memory :> bytes64 key_share) s = data /\
               read (memory :> bytes32(word_add key_share (word 24))) s = rc /\
               read (memory :> bytes32(word_add key_share (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),val cs))
                    s = b /\
               read (memory :> bytes64(word_add ecc_params (word 8))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add key_share (word 24))) s =
                  word(val rc + val cs) /\
                  read (memory :> bytes64 ecc_params) s =
                  (if pv curve b then curve else word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2128),2128);
                      memory :> bytes(word_add key_share (word 24),4);
                      memory :> bytes(word_add key_share (word 36),1);
                      memory :> bytes(ecc_params,16);
                      memory :> bytes(lr,ll);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
