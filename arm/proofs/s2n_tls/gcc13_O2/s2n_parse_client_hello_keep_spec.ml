(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_parse_client_hello(conn) in the image, with the contents of the raw   *)
(* message block described exactly (TO BE PROVED: the statement is assumed;  *)
(* the plan of its proof is below). The function is that of                  *)
(* s2n_parse_client_hello_spec.ml, whose header describes it.                *)
(*                                                                           *)
(* WHAT IS ADDED to the committed statement: when the message is decoded     *)
(* (s2n_get_client_hello_gcc13_O2 l is not NONE) (a) the block (p, wc - rc)  *)
(* that holds the raw message contains S2N_CHV2_ERASED l afterwards (the     *)
(* bytes of l with the 32 bytes of the random zeroed); the committed         *)
(* statement says only that those 32 bytes are zero, and it describes the    *)
(* blobs of the struct by the bytes that the memory holds at the end; (b)    *)
(* the flags byte of the struct (offset 3586 of the connection, in the 840   *)
(* bytes of the frame) is zero after a retry (the struct is cleared) and     *)
(* otherwise the byte that it was: the caller tests its bit 1 after the      *)
(* call.                                                                     *)
(*                                                                           *)
(* WHY. The invariant (s2n_int_ch) fixes the bytes of the stored ClientHello *)
(* as the message of the trace with the random zeroed;                       *)
(* s2n_client_hello_recv_gen_spec.ml states it in its postcondition. For the *)
(* second ClientHello after a HelloRetryRequest the comparison of the two    *)
(* views by s2n_pch_retry_ok then becomes a fact about the decoded hello     *)
(* (S2N_CHV2_HVIEW there).                                                   *)
(*                                                                           *)
(* PLAN OF THE PROOF. From s2n_parse_client_hello_proof.ml (4128 lines): the *)
(* call of s2n_collect_client_hello leaves the bytes l in the new block (its *)
(* statement says the block holds l); the call of s2n_client_hello_parse_raw *)
(* is replaced by the call of its strengthened statement of                  *)
(* s2n_client_hello_parse_raw_keep_spec.ml (its frame leaves the other bytes *)
(* of the block alone), whose post gives the contents of the block; the      *)
(* frees on the paths (s2n_free of the copy of the first ClientHello's       *)
(* message) are apart from the new block (the committed statement has it).   *)
(* The flags byte: the clearing of the 840 bytes of the struct on the retry  *)
(* path is the only store that can reach it, and no callee frame covers it   *)
(* (the frame of the strengthened s2n_client_hello_parse_raw ends 2 bytes    *)
(* before it). The rest of the proof is unchanged.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_keep_spec.ml";;

let S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv htype chflags cdata csize calloc cg
   bdata bsize rc wc l u v lv0 r0 sid0 cs0 cm0 e0
   h cont p h1 h2 pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
   tga mcf msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memcpy_contract mcf ea el ev /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h (val(word_sub wc rc)) = (p,h1) /\
     h2 = (if cdata = word 0 then (if wc = rc then h else h1)
           else free (if wc = rc then h else h1) cdata) /\
     ALL (\(a,n). val a + n < 2 EXP 64) regions /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 1296)),sk + 1296]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1296)),sk + 1296))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ~(mode = word 1) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 1296)),sk + 1296] /\
          (~s2n_pch_hrr_gcc13_O2 actual mode cv sv htype ==> ~bit 5 chflags) /\
          (cdata = word 0 ==> csize = word 0 /\ calloc = word 0) /\
          (~(cdata = word 0)
           ==> s2n_pch_hrr_gcc13_O2 actual mode cv sv htype /\ bit 0 cg /\
               MEM (cdata,val calloc) (live h) /\ val csize <= val calloc) /\
          (~(wc = rc)
           ==> val rc <= val wc /\ val wc <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               EX (contained (bdata,val bsize)) (live h)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_parse_client_hello) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_hello__sslv2))) s =
                    chflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__client_hello))) s = cdata /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__client_hello + 8)))) s =
                    csize /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__client_hello + 12)))) s =
                    calloc /\
                    read (memory :> bytes8(word_add conn
                           (word(s2n_connection__client_hello + 16)))) s =
                    cg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__io))) s = bdata /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 8)))) s =
                    bsize /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 24)))) s =
                    rc /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 28)))) s =
                    wc /\
                    read (memory :> bytelist(word_add bdata (word(val rc)),
                                             val(word_sub wc rc))) s = l /\
                    (s2n_pch_hrr_gcc13_O2 actual mode cv sv htype
                     ==> s2n_pch_view_gcc13_O2
                          (word_add conn (word s2n_connection__client_hello))
                          (read memory s) = (lv0,r0,sid0,cs0,cm0,e0) /\
                         s2n_pch_in_gcc13_O2
                          (word_add conn (word s2n_connection__client_hello))
                          cdata (val csize) (read memory s))) /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = u /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_integ_test_value))) s = v /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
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
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
                else if s2n_pch_hrr_gcc13_O2 actual mode cv sv htype /\
                        bit 5 chflags
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
                else
                  heap_repr h2 s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\(q,n). ~(q = cdata)) (live h)) /\
                  (if wc = rc \/ p = word 0 then
                     live h2 = FILTER (\(q,n). ~(q = cdata)) (live h) /\
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(if wc = rc then S2N_ERR_BAD_MESSAGE
                          else S2N_ERR_ALLOC)
                   else
                     live h2 =
                     CONS (p,val(word_sub wc rc))
                          (FILTER (\(q,n). ~(q = cdata)) (live h)) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__client_hello))) s = p /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__client_hello + 8)))) s =
                     word_sub wc rc /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__client_hello + 12)))) s =
                     word_sub wc rc /\
                     bit 0 (read (memory :> bytes8(word_add conn
                                   (word(s2n_connection__client_hello + 16))))
                                 s) /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__handshake__io + 24)))) s =
                     wc /\
                     (if s2n_get_client_hello_gcc13_O2 l = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(s2n_client_hello_error_gcc13_O2 l)
                      else
                        read (memory :> bytes(word_add p (word 2),32)) s = 0 /\
                        read (memory :> bytelist(p,val(word_sub wc rc))) s =
                        S2N_CHV2_ERASED l /\
                        read (memory :> bytes8(word_add conn
                               (word s2n_connection__client_hello__sslv2))) s =
                        (if s2n_pch_hrr_gcc13_O2 actual mode cv sv htype
                         then word 0 else chflags) /\
                        (!h rest.
                           s2n_get_client_hello_gcc13_O2 l = SOME(h,rest)
                           ==> s2n_client_hello_fields_gcc13_O2
                                (word_add conn
                                  (word s2n_connection__client_hello))
                                p h s /\
                               s2n_pch_conn_gcc13_O2 conn p h s) /\
                        s2n_pch_in_gcc13_O2
                         (word_add conn (word s2n_connection__client_hello))
                         p (val(word_sub wc rc)) (read memory s) /\
                        (if ~s2n_pch_hrr_gcc13_O2 actual mode cv sv htype \/
                            s2n_pch_retry_ok_gcc13_O2 (bit 0 u \/ bit 0 v)
                             (lv0,r0,sid0,cs0,cm0,e0)
                             (s2n_pch_view_gcc13_O2
                               (word_add conn
                                 (word s2n_connection__client_hello))
                               (read memory s))
                         then read X0 s = word 0
                         else
                           read X0 s = word 0xffffffff /\
                           read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                           word S2N_ERR_BAD_MESSAGE)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 1296)),sk + 1296)]
            else MAYCHANGE [memory :> bytes(word_add conn
                                             (word s2n_connection__session_id),
                                            34);
                            memory :> bytes(word_add conn
                                    (word(s2n_connection__handshake__io + 24)),
                                            4);
                            memory :> bytes(word_add conn
                                     (word s2n_connection__client_hello),840);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 1296)),sk + 1296)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
