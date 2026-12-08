(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_post_handshake_send(conn, blocked) in the image, for the connection   *)
(* conn of the scope of the top-level statement: a server at the end of its  *)
(* TLS 1.3 handshake (protocol version 34, mode 0), with tickets off in its  *)
(* configuration (bit 0 of the first byte of the config, read through the    *)
(* pointer cfg, is clear), no KeyUpdate pending (the 32-bit flag at          *)
(* s2n_connection__key_update_pending is 0) and the sequence number of its   *)
(* writing side (the 8 bytes l at offset                                     *)
(* s2n_crypto_parameters__server_sequence_number of the crypto parameters    *)
(* cpar, in network order) below the encryption limit lim of its cipher      *)
(* (the field encryption_limit of the record algorithm ra of the cipher      *)
(* suite cs of cpar, objects of the data of the image), and with nothing     *)
(* unread in the stuffer handshake.io (its two cursors are both irc, its     *)
(* high water mark is 0). It replaces s2n_post_handshake_send_spec.ml (the  *)
(* statement with the contract of a fixed form for the four callees, which   *)
(* s2n_stuffer_resize cannot meet), on the statements of the callees:        *)
(*                                                                           *)
(*  - s2n_post_handshake_write_records finds nothing to send, as the cursors *)
(*    are equal (s2n_flush is not called; in particular nothing is written   *)
(*    to the output stuffer or sent, and *blocked is not touched): it only   *)
(*    wipes handshake.io (its cursors and mark are 0, its tainted flag, bit  *)
(*    2 of the flags byte fl, is cleared), and returns 0                     *)
(*    (s2n_post_handshake_write_records_empty_spec.ml);                      *)
(*  - s2n_key_update_send tests the flag and the sequence number against the *)
(*    limit and returns 0 without any other effect                           *)
(*    (s2n_key_update_send_clear_spec.ml);                                   *)
(*  - s2n_tls13_server_nst_send returns 0 at once (tickets are off:          *)
(*    s2n_tls13_server_nst_send_spec.ml);                                    *)
(*  - s2n_stuffer_resize(&handshake.io, 0) (s2n_stuffer_resize_spec.ml):     *)
(*    if handshake.io is growable (bit 1 of fl) and its blob has a size that *)
(*    is not 0, its memory is released (a live block of the allocator,       *)
(*    which is the block (data,allocated), is freed: the allocator is in     *)
(*    state free h data, and its 24 bytes of blob are 0); if the size is 0   *)
(*    nothing changes; in both cases the result is 0. If handshake.io is not *)
(*    growable the error S2N_ERR_RESIZE_STATIC_STUFFER is reported and the   *)
(*    result is -1 (the stuffer is as the wipe left it). The result of the   *)
(*    function is the sign of that result.                                   *)
(*                                                                           *)
(* The function cannot block and sends nothing on this path (the output      *)
(* stuffer, the record layer, *blocked and AWS-LC's state are not touched).  *)
(*                                                                           *)
(* The connection conn and the crypto parameters cpar are live blocks of the *)
(* allocator (the model with the contracts of malloc and free of the image's *)
(* imports, in the forms of utils/alloc_inblock.ml, as in                    *)
(* s2n_connection_free_spec.ml); so is the buffer (data,allocated) of the    *)
(* blob of handshake.io when it is growable and not empty, which is the one  *)
(* that is freed. The contents of the live blocks are cont: after the call   *)
(* those of the live blocks other than the one at data (the one that is      *)
(* freed, or that nothing is known of if it is not) are the same, but that   *)
(* of the connection, whose 40 bytes of the stuffer may be different (the    *)
(* other bytes of the block of the connection are as before). The frame has  *)
(* the stack window of sk + 208 + 32 bytes (the frame of the function, 32    *)
(* bytes, and the window of the callees, at most the sk + 208 bytes of       *)
(* s2n_stuffer_resize), the thread-local block, the 40 bytes of the stuffer  *)
(* handshake.io, the flag word and the regions of the allocator.             *)
(*                                                                           *)
(* What the invariant of the top-level statement must give (the conjuncts of *)
(* the antecedent, where they come from; the facts that none of its parts    *)
(* gives are marked NOT GIVEN):                                              *)
(*  - MEM (conn,s2n_connection_size) (live h) and the same for cpar (when it *)
(*    is not NULL): s2n_srv_heap (the connection and the secure crypto       *)
(*    parameters); cpar is not NULL: s2n_rel_rec (tls_sent_sh);              *)
(*  - mode 0, version 34: s2n_srv_fields (tls_sent_sh ==> version 34);       *)
(*  - tickets off, no KeyUpdate pending: s2n_cfg_ok (the config flag, the    *)
(*    flag word at s2n_connection__key_update_pending);                      *)
(*  - the sequence number l is below the limit: s2n_rel_rec gives            *)
(*    l = tls_uint 8 0 at the end of the handshake (tls_nfin ms = 2), whose  *)
(*    value is 0; the limit lim > 0 is NOT GIVEN (the objects cs and ra are  *)
(*    static objects of the data of the image: that they lie in it, and the  *)
(*    value of their encryption_limit field, are NOT GIVEN: a statement of   *)
(*    the data of the image for the cipher suites is needed);                *)
(*  - the cursors of handshake.io: s2n_srv_io_state (s2n_srv_hs_in: read    *)
(*    cursor 0, write cursor = high water mark, the bytes between the        *)
(*    cursors are the pending handshake bytes hb) with hb = [] at the end of *)
(*    the handshake gives irc = 0 and the mark 0;                            *)
(*  - the blob of handshake.io: s2n_int_stuffer gives MEM (data,size) (live  *)
(*    h) for an owning stuffer; this statement needs MEM (data,allocated)    *)
(*    with size <= allocated, allocated not 0, the growable bit of the blob  *)
(*    (g) and the stuffer growable (bit 1 of fl): NOT GIVEN (flags byte 3    *)
(*    at the end of the handshake, as measured); data is not the connection; *)
(*  - the GOT slots and the data slots of the image: s2n_srv_env             *)
(*    (elf_relocated, the stack trace flag); data_initialized = 1 and the    *)
(*    allocation callbacks of the image being those that do not lock memory  *)
(*    (s2n_mem_malloc_no_mlock_impl, s2n_mem_free_no_mlock_impl): NOT GIVEN  *)
(*    (the library's state after s2n_init);                                  *)
(*  - the apartness of the regions: s2n_srv_apart_fixed and                  *)
(*    s2n_srv_apart_stack, for the stack window of this statement; the       *)
(*    configuration cfg (its first 4 bytes) apart from the window, the       *)
(*    thread-local block and the connection: NOT GIVEN (where the           *)
(*    configuration lies).                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_send_clear_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_write_records_empty_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_nst_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_post_handshake_send"; "s2n_connection__actual_protocol_version";
   "s2n_connection__mode"; "s2n_connection__config"; "s2n_config__use_tickets";
   "s2n_connection__secure"; "s2n_connection__key_update_pending";
   "s2n_connection__handshake__io"; "s2n_connection_size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__allocated";
   "s2n_connection__handshake__io__blob__growable";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced";
   "S2N_ERR_RESIZE_STATIC_STUFFER"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "got_tls_get_addr"; "data_initialized";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "data_s_s2n_stack_traces_enabled"; "libs2n_data"; "libs2n_data_size";
   "libs2n_size"; "libs2n_tls_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_record_algorithm_size";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__encryption_limit";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl"];;

(* ------------------------------------------------------------------------- *)
(* The stuffer handshake.io has its blob released: it is growable and its    *)
(* size is not 0.                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_psend_freed = new_definition
 `s2n_psend_freed (fl:byte) (size:int32) <=> bit 1 fl /\ ~(size = word 0)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cfg tk cpar cs ra lim l data size allocated g fl irc (h:H)
   (cont:int64#num->num) pc returnaddress stackpointer sk regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff tga msf mmf tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract_ib fm ea el ev sk regions heap_repr live alloc /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word((sk + 208) + 32)),(sk + 208) + 32]
      regions /\
     ALL (nonoverlapping
           (word_sub stackpointer (word((sk + 208) + 32)),(sk + 208) + 32))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; cfg,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       cfg,4] /\
     nonoverlapping (cfg,4) (conn,s2n_connection_size) /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     contained (cs,s2n_cipher_suite_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     contained (ra,s2n_record_algorithm_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ~(cpar = word 0) /\ MEM (cpar,s2n_crypto_parameters_size) (live h) /\
     ~bit 0 tk /\ tls_num l < val lim /\
     (bit 1 fl
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> ~(data = conn) /\ bit 0 g /\
               MEM (data,val allocated) (live h) /\
               ~(allocated = word 0) /\ val size <= val allocated))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_post_handshake_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes8(word_add cfg
                      (word s2n_config__use_tickets))) s = tk /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = cpar /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0 /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64(word_add ra
                      (word s2n_record_algorithm__encryption_limit))) s =
               lim /\
               read (memory :> bytelist(word_add cpar
                      (word s2n_crypto_parameters__server_sequence_number),
                      8)) s = l /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               data /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               size /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__allocated)))
                    s = allocated /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__blob__growable)))
                    s = g /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               fl /\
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
               read X0 s = (if bit 1 fl then word 0 else word 0xffffffff) /\
               (~bit 1 fl
                ==> read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s =
                    word S2N_ERR_RESIZE_STATIC_STUFFER) /\
               heap_repr (if s2n_psend_freed fl size then free h data else h)
                         s /\
               live (if s2n_psend_freed fl size then free h data else h) =
               (if s2n_psend_freed fl size
                then FILTER (\(q,n). ~(q = data)) (live h) else live h) /\
               MEM (conn,s2n_connection_size)
                   (live (if s2n_psend_freed fl size then free h data
                          else h)) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (conn,s2n_connection_size)
                          then alloc_ib_splice (cont blk)
                                 s2n_connection__handshake__io 40
                                 (read (memory :> bytes(word_add conn
                                   (word s2n_connection__handshake__io),40))
                                  s)
                          else cont blk)
                   (FILTER (\(q,n). ~(q = data)) (live h)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               (if s2n_psend_freed fl size then word 0 else data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               (if s2n_psend_freed fl size then word 0 else size) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__allocated)))
                    s =
               (if s2n_psend_freed fl size then word 0 else allocated) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__blob__growable)))
                    s =
               (if s2n_psend_freed fl size then word 0 else g) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               word_and fl (word 0xfb) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                        (word((sk + 208) + 32)),
                                      (sk + 208) + 32);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__io),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__key_update_pending),4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
