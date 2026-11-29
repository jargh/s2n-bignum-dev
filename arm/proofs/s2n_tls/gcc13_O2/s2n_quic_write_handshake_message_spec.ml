(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_quic_write_handshake_message(conn) in the image hands the handshake   *)
(* message buffered in the struct s2n_connection at conn to QUIC: it moves   *)
(* the unread bytes of the stuffer handshake.io of the connection (iodata,   *)
(* irc and iwc are the data pointer of its blob and its read and write       *)
(* cursors, x the len = iwc - irc bytes at iodata + irc) to the output       *)
(* stuffer out (odata, osize, oalloc and og are the data pointer, the size,  *)
(* the allocated size and the byte of the growable flag of its blob, owc and *)
(* ohwm its write cursor and high water mark, ofl the byte of its flags):    *)
(*                                                                           *)
(*  - a NULL conn: the error S2N_ERR_NULL is reported and the result is -1;  *)
(*  - s2n_stuffer_resize_if_empty(&out, 8087) gives out a buffer of 8087     *)
(*    bytes (S2N_LARGE_RECORD_LENGTH) if it has none (see                    *)
(*    s2n_stuffer_resize_if_empty_spec.ml: for a NULL odata, a tainted or    *)
(*    static out is an error, and otherwise the allocation callback either   *)
(*    fails, S2N_ERR_ALLOC, or gives the block p); if it fails, the result   *)
(*    is -1;                                                                 *)
(*  - s2n_stuffer_copy(&handshake.io, &out, len) then moves the bytes (see   *)
(*    s2n_stuffer_copy_spec.ml): the error S2N_ERR_STUFFER_IS_FULL if they   *)
(*    do not fit in the buffer of out, S2N_ERR_NULL if len is not 0 and      *)
(*    iodata is NULL, and otherwise the read cursor of handshake.io becomes  *)
(*    iwc, x is written at the write cursor of out, which advances by len,   *)
(*    and the high water mark of out is raised to it; the result is 0, or -1 *)
(*    after an error.                                                        *)
(*                                                                           *)
(* The allocator is as in s2n_stuffer_resize_if_empty_spec.ml (with          *)
(* alloc h 8087 = (p,h1)). The statement assumes that the connection, the    *)
(* bytes of handshake.io and the buffer of out are outside the regions that  *)
(* the allocator owns (as that spec requires of the stuffer), that the       *)
(* stuffers are valid and their data do not wrap around the end of the       *)
(* address space, that the blob of an untainted growable out with a NULL     *)
(* data pointer is empty, and that the bytes fit in the buffer of out once   *)
(* it is allocated, or that out is not growable (as for s2n_stuffer_copy).   *)
(* It uses 32 bytes of stack for its frame and, below it, the stack of       *)
(* s2n_stuffer_resize_if_empty (sk + 192 bytes) or of s2n_stuffer_copy.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_if_empty_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_quic_write_handshake_message"; "s2n_connection_size";
   "s2n_connection__out"; "s2n_connection__out__blob__size";
   "s2n_connection__out__blob__allocated";
   "s2n_connection__out__blob__growable";
   "s2n_connection__out__write_cursor";
   "s2n_connection__out__high_water_mark"; "s2n_connection__out__alloced";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor"; "S2N_ERR_NULL";
   "S2N_ERR_ALLOC"; "S2N_ERR_RESIZE_TAINTED_STUFFER";
   "S2N_ERR_RESIZE_STATIC_STUFFER"; "S2N_ERR_STUFFER_IS_FULL"];;

let S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn odata osize oalloc og owc ohwm ofl iodata irc iwc x h cont p h1 pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h 8087 = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 224)),sk + 224]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 224)),sk + 224))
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
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          (odata = word 0 /\ ~bit 2 ofl /\ bit 1 ofl
           ==> osize = word 0 /\ oalloc = word 0) /\
          val owc <= val osize /\ val odata + val osize <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          (odata = word 0 ==> val owc + val(word_sub iwc irc) <= 8087) /\
          (~(odata = word 0) /\ val osize < val owc + val(word_sub iwc irc)
           ==> ~bit 1 ofl) /\
          ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 224)),sk + 224] /\
          ALL (nonoverlapping (word_add iodata (word(val irc)),
                               val(word_sub iwc irc))) regions /\
          ALL (nonoverlapping (word_add iodata (word(val irc)),
                               val(word_sub iwc irc)))
           [word_sub stackpointer (word(sk + 224)),sk + 224;
            tlsb,libs2n_tls_size; conn,s2n_connection_size] /\
          (~(odata = word 0)
           ==> ALL (nonoverlapping (odata,val osize)) regions /\
               ALL (nonoverlapping (odata,val osize))
                [word pc,libs2n_size; ea,el; tlsb,libs2n_tls_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 conn,s2n_connection_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_quic_write_handshake_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__allocated))) s =
               oalloc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__blob__growable))) s = og /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__alloced))) s = ofl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               iodata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               iwc /\
               read (memory :> bytes(word_add iodata (word(val irc)),
                                     val(word_sub iwc irc))) s = x /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if odata = word 0 /\ bit 2 ofl then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_TAINTED_STUFFER /\
                  heap_repr h s
                else if odata = word 0 /\ ~bit 1 ofl then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_STATIC_STUFFER /\
                  heap_repr h s
                else if odata = word 0 /\ p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h
                else
                  (if odata = word 0
                   then heap_repr h1 s /\ live h1 = CONS (p,8087) (live h) /\
                        read (memory :> bytes64(word_add conn
                               (word s2n_connection__out))) s = p /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__blob__size))) s =
                        word 8087 /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__blob__allocated)))
                             s = word 8087 /\
                        bit 0 (read (memory :> bytes8(word_add conn
                                 (word s2n_connection__out__blob__growable)))
                                    s)
                   else heap_repr h s) /\
                  (if val(if odata = word 0 then word 8087 else osize) <
                      val owc + val(word_sub iwc irc)
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_STUFFER_IS_FULL
                   else if ~(word_sub iwc irc = word 0) /\ iodata = word 0
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__read_cursor))) s =
                     iwc /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__write_cursor))) s =
                     word_add owc (word_sub iwc irc) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__high_water_mark))) s =
                     (if val(word_add owc (word_sub iwc irc)) <= val ohwm
                      then ohwm else word_add owc (word_sub iwc irc)) /\
                     read (memory :> bytes(word_add
                            (if odata = word 0 then p else odata)
                            (word(val owc)),val(word_sub iwc irc))) s = x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else if odata = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                   (word s2n_connection__out),24);
                            memory :> bytes(word_add conn
                                   (word s2n_connection__out__write_cursor),8);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                            4)]
            else if val osize < val owc + val(word_sub iwc irc)
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                   (word s2n_connection__out__write_cursor),8);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                            4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                   (word s2n_connection__out__write_cursor),8);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                            4);
                            memory :> bytes(word_add odata (word(val owc)),
                                            val(word_sub iwc irc))]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
