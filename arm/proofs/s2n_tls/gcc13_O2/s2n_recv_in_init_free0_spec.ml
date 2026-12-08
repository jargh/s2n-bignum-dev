(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_in_init(conn, written, total) in the image, as in                *)
(* s2n_recv_in_init_spec.ml (read its header for what the function does),    *)
(* for a stuffer in that is not alloced (the view of an earlier record) or   *)
(* that is alloced and EMPTY: the first record of a connection finds in as   *)
(* s2n-tls's allocation functions make it with no data (flags: alloced and   *)
(* growable; data NULL, size 0 and allocated size 0), and s2n_stuffer_free   *)
(* then has nothing to release: for an alloced stuffer with a NULL data      *)
(* pointer it zeroes the blob with s2n_blob_zero (which finds the size and   *)
(* the allocated size 0 and calls no memset), s2n_free_without_wipe finds a  *)
(* growable blob with no data, calls no allocation callback, zeroes the 24   *)
(* bytes of the blob and returns 0 (it needs the byte data_initialized to be *)
(* 1), and the 40 bytes of in become 0. The rest of the function is as in    *)
(* the committed statement: s2n_blob_init makes the blob of in the total     *)
(* bytes at bdata + brc, and s2n_stuffer_skip_write marks written of them    *)
(* as written; the state of in afterwards is the same whether in was         *)
(* alloced or not.                                                           *)
(*                                                                           *)
(* The statement is that of s2n_recv_in_init_spec.ml with these changes:     *)
(* three more variables idata, isize and iall (the data pointer, the size    *)
(* and the allocated size of the blob of in, at the offsets                  *)
(* s2n_connection__in, s2n_connection__in__blob__size and                    *)
(* s2n_connection__in__blob__allocated, which the precondition fixes for a   *)
(* connection that is not NULL), msf (the value of the memset slot of the    *)
(* GOT, with its contract memset_contract: the proof of this path does not   *)
(* call memset, and the hypotheses are those that the callers of s2n_free    *)
(* have), the hypothesis "bit 0 of the flags of in ==> idata = 0, isize = 0  *)
(* and iall = 0" in place of "bit 0 of the flags of in is clear", and the    *)
(* facts that the code reads on the new path: data_initialized = 1 (and the  *)
(* GOT slot of memset; their bytes are apart from the connection and from    *)
(* the stack window). The postcondition and the frame are those of the       *)
(* committed statement. The statement for which the theorem is proved is the *)
(* EK variant (the error code kept on success, s2n_ek.ml): the committed     *)
(* statement of the same function with in not alloced follows from the       *)
(* variant of s2n_recv_in_init_ek_spec.ml, which is the one s2n_read_full_   *)
(* record uses when in is not alloced.                                       *)

(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_recv_in_init"; "got_memset"; "data_initialized";
   "s2n_connection__in__blob__allocated"; "s2n_connection__in__alloced"];;

let S2N_RECV_IN_INIT_FREE0_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn written total bdata bsize brc bwc bfl ifl idata isize iall pc
   returnaddress stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val brc <= val bwc /\ val bwc <= val bsize /\
          (bit 0 ifl ==> idata = word 0 /\ isize = word 0 /\ iall = word 0) /\
          val bdata + val bsize < 2 EXP 64 /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__buffer_in),80))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8; word(pc + data_initialized),1;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_in_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = written /\ read W2 s = total /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__buffer_in))) s = bdata /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
                    bsize /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
                    brc /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
                    bwc /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__in))) s = idata /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__allocated))) s =
                    iall) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val total < val written \/
                        val bsize - val bwc < val total - val written then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val bwc < val brc + val written \/ bdata = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s =
                  word_add brc written /\
                  read (memory :> bytes8(word_add conn
                    (word s2n_connection__buffer_in__alloced))) s =
                  word_or bfl (word 4) /\
                  read (memory :> bytes64(word_add conn
                    (word s2n_connection__in))) s =
                  word_add bdata (word(val brc)) /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__blob__size))) s = total /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__blob__allocated))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add conn
                    (word s2n_connection__in__blob__growable))) s) /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__read_cursor))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__write_cursor))) s = written /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__high_water_mark))) s =
                  written /\
                  read (memory :> bytes8(word_add conn
                    (word s2n_connection__in__alloced))) s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if conn = word 0 \/ val total < val written \/
               val bsize - val bwc < val total - val written
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in__read_cursor),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in__alloced),1);
                            memory :> bytes(word_add conn
                              (word s2n_connection__in),40)]))`;;

let S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant S2N_RECV_IN_INIT_FREE0_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_RECV_IN_INIT_FREE0_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> [] ||
     frees S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_RECV_IN_INIT_FREE0_..._STMT";;

let S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
