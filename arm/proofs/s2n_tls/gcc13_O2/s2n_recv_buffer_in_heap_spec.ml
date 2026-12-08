(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The heap-aware fair variant of the statement of s2n_recv_buffer_in        *)
(* (s2n_recv_buffer_in_spec.ml: read its header for what the function does;  *)
(* s2n_recv_buffer_in_fair_spec.ml for the fair callback and the bytes sent) *)
(* for a buffer_in that is EMPTY (the first call of a handshake) or that     *)
(* has no room after its read cursor (the bytes must be compacted).          *)
(*                                                                           *)
(* The allocator is that of the drivers' statements (regions, align,         *)
(* heap_repr, live, alloc, free and the contracts malloc_contract and        *)
(* free_contract of utils/alloc_contract.ml, as in                           *)
(* s2n_stuffer_resize_if_empty_spec.ml: the memory callbacks are the         *)
(* no-mlock implementations and the byte data_initialized is 1). The         *)
(* stuffer buffer_in of the connection is in one of two shapes:              *)
(*                                                                           *)
(*  - shape A: no data (bdata = 0), size = allocated = 0 (so the cursors and *)
(*    the high water mark are 0), growable and not tainted (bit 1 of the     *)
(*    flags byte bfl set, bit 2 clear). s2n_stuffer_resize_if_empty asks     *)
(*    the allocator for 16384 bytes, alloc h 16384 = (p,h1): if p is 0 the   *)
(*    function returns -1 with S2N_ERR_ALLOC, the live blocks and buffer_in  *)
(*    are as they were, and the allocator is in state h1; otherwise          *)
(*    buffer_in becomes the growable block (p,16384), with                   *)
(*    live h1 = CONS (p,16384) (live h), empty, and the function goes on as  *)
(*    in shape B with bsize = 16384 (the receive then writes into the new    *)
(*    block);                                                                *)
(*  - shape B: an owned block, (bdata,ball) in live h (ball the allocated    *)
(*    size of the blob), the size of the blob at most ball, and the cursors  *)
(*    rc <= wc <= hwm <= size, as in the committed statement; nothing is     *)
(*    allocated.                                                             *)
(*                                                                           *)
(* The function needs msz bytes in buffer_in (msz at most the size, 16384    *)
(* in shape A: the statement has no growth of the buffer, which a record     *)
(* longer than the buffer would need). If msz <= wc - rc it returns 0 at     *)
(* once. Otherwise, if bsize < rc + msz (the bytes do not fit after the      *)
(* read cursor) it calls s2n_stuffer_shift (s2n_stuffer_shift_spec.ml): the  *)
(* wc - rc unread bytes (the ghost ub, the bytes at bdata + rc) move to the  *)
(* start, the read cursor becomes 0 and the write cursor wc - rc. Then       *)
(* s2n_read_in_bytes (as in the committed statement: the bytes of the input  *)
(* are written after the write cursor, the result is 0 if msz bytes are      *)
(* then left to read) receives the missing bytes. The variables bd, bsize1,  *)
(* brc1, bwc1 and sh name the data pointer (p in shape A, bdata in shape B), *)
(* the size (16384 or bsize), the cursors after the shift (brc and bwc if    *)
(* there is none) and the test of the shift.                                 *)
(*                                                                           *)
(* The postcondition is the committed one (and the fair clause of           *)
(* s2n_recv_buffer_in_fair_spec.ml) for these values, with these additions:  *)
(* the failed allocation (shape A, p = 0) leaves buffer_in, wire_bytes_in    *)
(* and read_closed as they were; on every other path the blob of buffer_in   *)
(* is that of its shape (the new block (p,16384) in shape A, with bit 0 of   *)
(* the growable byte set, the old blob in shape B), the flags byte is as it  *)
(* was, the unread bytes are still ub at bd + brc1 (they may have moved),    *)
(* the read cursor is brc1; if msz <= wc - rc the write cursor, the high     *)
(* water mark, wire_bytes_in, read_closed and the region of the callback     *)
(* are as they were; the state of the allocator is h1 after a call of the    *)
(* allocator and h otherwise (heap_repr), the live blocks that are not the   *)
(* block of buffer_in keep their contents cont.                              *)
(*                                                                           *)
(* It uses at most skh + 448 bytes of stack below the stack pointer (skh     *)
(* the stack that the allocator's contracts use): 48 bytes for its frame,    *)
(* and below it the windows of its callees, s2n_stuffer_resize_if_empty      *)
(* (skh + 192), s2n_stuffer_shift (224) and s2n_read_in_bytes (400). The     *)
(* window is stated apart from the address 0, which the statement of         *)
(* s2n_stuffer_resize_if_empty needs. The frame has the thread-local block,  *)
(* the stack window and the owned regions of the allocator on every path     *)
(* (the callee s2n_stuffer_resize_if_empty has them in its frame, and the    *)
(* blocks of buffer_in are inside them); on the paths that may write         *)
(* buffer_in (all but a buffer that has its data and the bytes needed) it    *)
(* has also buffer_in, wire_bytes_in, read_closed, the region of the         *)
(* callback and the errno variable.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_if_empty_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_shift_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_recv_buffer_in"; "s2n_stuffer_resize_if_empty"; "got_malloc";
   "got_free"; "got_memset"; "got_memmove"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "s2n_mem_malloc_no_mlock_impl";
   "s2n_mem_free_no_mlock_impl"; "S2N_ERR_ALLOC";
   "s2n_connection__buffer_in__blob__allocated";
   "s2n_connection__buffer_in__blob__growable"];;

let S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn msz bdata bsize brc bwc bhwm bfl ball bg ub cfl recvf ctx wb rcl st
   bd bsize1 brc1 bwc1 sh
   regions align (heap_repr:H->armstate->bool) live alloc free h cont p h1
   fm ff msf mmf skh
   pc returnaddress stackpointer tga errf eloc tlsb ea el ev io iol
   inp intr outp fair.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev skh regions heap_repr live alloc /\
     free_contract ff ea el ev skh regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf 256 pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     alloc h 16384 = (p,h1) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     val(msz:int64) < 2 EXP 32 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     (bdata = word 0
      ==> bsize = word 0 /\ ball = word 0 /\ ~bit 2 bfl /\ bit 1 bfl /\
          val msz <= 16384) /\
     (~(bdata = word 0)
      ==> MEM (bdata,val ball) (live h) /\ val bsize <= val ball /\
          val bdata + val bsize < 2 EXP 64 /\ val msz <= val bsize) /\
     bd = (if bdata = word 0 then p else bdata) /\
     bsize1 = (if bdata = word 0 then word 16384 else bsize) /\
     (sh <=> ~(val msz <= val bwc - val brc) /\
             val bsize1 < val brc + val msz) /\
     brc1 = (if sh then word 0 else brc) /\
     bwc1 = (if sh then word_sub bwc brc else bwc) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_errno_location),8; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
       tlsb,libs2n_tls_size; word_sub stackpointer (word(skh + 448)),skh + 448;
       conn,s2n_connection_size; io,iol; eloc,4]
      regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8; word(pc + got_malloc),8;
          word(pc + got_free),8; word(pc + got_memset),8;
          word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
          word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(skh + 448)),skh + 448))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8; word(pc + got_malloc),8;
          word(pc + got_free),8; word(pc + got_memset),8;
          word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
          word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8; word(pc + got_malloc),8;
          word(pc + got_free),8; word(pc + got_memset),8;
          word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
          word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; conn,s2n_connection_size] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8; word(pc + got_malloc),8;
          word(pc + got_free),8; word(pc + got_memset),8;
          word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
          word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8; word(pc + got_malloc),8;
          word(pc + got_free),8; word(pc + got_memset),8;
          word(pc + got_memmove),8; word(pc + data_s2n_mem_malloc_cb),8;
          word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_buffer_in) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = msz /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__allocated))) s =
               ball /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__blob__growable))) s =
               bg /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ub /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if bdata = word 0 /\ p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__buffer_in))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__blob__size))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__blob__allocated)))
                       s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__buffer_in__blob__growable)))
                       s = bg /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__high_water_mark)))
                       s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__buffer_in__alloced))) s =
                  bfl /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__wire_bytes_in))) s = wb /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = rcl /\
                  read (memory :> bytes(io,iol)) s = st
                else
                  (if bdata = word 0 then
                     heap_repr h1 s /\ live h1 = CONS (p,16384) (live h) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__buffer_in))) s = p /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__blob__size))) s =
                     word 16384 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__blob__allocated)))
                          s = word 16384 /\
                     bit 0 (read (memory :> bytes8(word_add conn
                            (word s2n_connection__buffer_in__blob__growable)))
                            s)
                   else
                     heap_repr h s /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__buffer_in))) s = bdata /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__blob__size))) s =
                     bsize /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__blob__allocated)))
                          s = ball /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__buffer_in__blob__growable)))
                          s = bg) /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\b. ~(b = (bdata,val ball))) (live h)) /\
                  read (memory :> bytelist(word_add bd (word(val brc1)),
                                           val bwc1 - val brc1)) s = ub /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__read_cursor))) s =
                  brc1 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__buffer_in__alloced))) s =
                  bfl /\
                  (if val msz <= val bwc - val brc then
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__write_cursor)))
                          s = bwc /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__high_water_mark)))
                          s = bhwm /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__wire_bytes_in))) s = wb /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = rcl /\
                     read (memory :> bytes(io,iol)) s = st
                   else
                     ?m. m <= LENGTH(inp st) /\ val bwc1 + m <= val bsize1 /\
                         read (memory :> bytelist
                                (word_add bd (word(val bwc1)),m)) s =
                         SUB_LIST(0,m) (inp st) /\
                         inp(read (memory :> bytes(io,iol)) s) =
                         SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__write_cursor)))
                              s =
                         word(val bwc1 + m) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__high_water_mark)))
                              s =
                         word(MAX (val bhwm) (val bwc1 + m)) /\
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__wire_bytes_in))) s =
                         word_add wb (word m) /\
                         (if val brc1 + val msz <= val bwc1 + m then
                            read X0 s = word 0 /\
                            read (memory :> bytes32(word_add conn
                                   (word s2n_connection__read_closed))) s =
                            rcl /\
                            (~bit 21 cfl ==> val bwc1 + m = val brc1 + val msz)
                          else
                            read X0 s = word 0xffffffff /\
                            (read (memory :> bytes32(word_add conn
                                    (word s2n_connection__read_closed))) s =
                             word 1 /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_CLOSED \/
                             read (memory :> bytes32(word_add conn
                                    (word s2n_connection__read_closed))) s =
                             rcl /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             (if read (memory :> bytes32 eloc) s = word 11
                              then word S2N_ERR_IO_BLOCKED
                              else word S2N_ERR_IO)) /\
                            (fair /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_IO_BLOCKED
                             ==> inp(read (memory :> bytes(io,iol)) s) =
                                 ([]:byte list))))) /\
               outp(read (memory :> bytes(io,iol)) s) = outp st)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if ~(bdata = word 0) /\ val msz <= val bwc - val brc
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(skh + 448)),skh + 448)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(skh + 448)),skh + 448);
                            memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in),40);
                            memory :> bytes(word_add conn
                              (word s2n_connection__wire_bytes_in),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () =
  if frees S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_RECV_BUFFER_IN_HEAP_..._STMT";;

let S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
