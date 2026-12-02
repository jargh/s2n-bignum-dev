(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Generalized contracts for the callbacks of the extension types of        *)
(* s2n_extension_send_spec.ml, which the send callback of the key_share     *)
(* extension of a server, s2n_server_key_share_send, can meet, and the       *)
(* statement of s2n_extension_send(ext, conn, out) in the image with them.  *)
(*                                                                           *)
(* The contracts of s2n_extension_send_spec.ml fix the data d that a send    *)
(* callback writes and its error err for the bytes cc of the connection, and *)
(* let it change only the bytes of d, the cursors and flags of the stuffer,  *)
(* s2n-tls's thread-local variables and 256 bytes of stack. The send         *)
(* callback of key_share generates a key pair (or encapsulates a KEM         *)
(* secret) through AWS-LC, so its data are chosen per call (an existential, *)
(* as in CRYPTO_CONTRACTS.md) and it may fail whenever AWS-LC or the         *)
(* allocator fails; it changes AWS-LC's region (ka,kl), the owned regions of *)
(* the allocator (whose state, heap_repr h s, it needs), the key-share       *)
(* fields of the connection (in its kex_params, 440 bytes at                 *)
(* s2n_connection__kex_params) and up to sk + 352 bytes of stack; and its    *)
(* statement is for data that fit after the write cursor.                    *)
(*                                                                           *)
(* The generalized send contract (gcontract) therefore has: the stack window *)
(* n; AWS-LC's region (ka,kl), which may change arbitrarily; the allocator's *)
(* regions with the representation heap_repr and the live blocks live (the   *)
(* precondition is heap_repr h s with the contents cont of the live blocks,  *)
(* the postcondition keeps those contents, and some state h' represents the  *)
(* memory afterwards, with at least the live blocks of h); the contents kx   *)
(* of the kex_params of the connection, for which it holds when P kx, and    *)
(* which satisfy Q afterwards (the rest of the bytes of the connection are   *)
(* cc, and for a stuffer handshake.io those of its fields); the contents dv  *)
(* of the writable data of the library (the GOT, the relocated data such as  *)
(* the curves and KEMs, the tables), besides the regions (ea,el) and (xa,xl) *)
(* of the extended contracts; and, for data of the length l that fit, the   *)
(* outcome: the result 0 with some data d of D, of length l, written at the  *)
(* write cursor (which advances over them, the high water mark becoming the  *)
(* larger of itself and the new cursor), or a negative result (bit 31 of     *)
(* w0) with any error. The flags of the stuffer are not specified after the  *)
(* call (the statement of s2n_server_key_share_send leaves them free), nor   *)
(* the blob after the write cursor.                                          *)
(*                                                                           *)
(* The should_send contract keeps the extended form of                       *)
(* s2n_extension_send_spec.ml; the gcontract form of it asks the extended    *)
(* contract for the bytes of the connection with any kex_params kx of P and  *)
(* any fields of handshake.io (when the stuffer is handshake.io).            *)
(*                                                                           *)
(* The extended contracts of the callbacks proved so far imply the           *)
(* generalized ones (S2N_EXTENSION_SEND_SEND_GLIFT and                       *)
(* S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT below, the lifting lemmas: for a    *)
(* callback that holds for the bytes of the connection with any kex_params   *)
(* of P and fields of the stuffer, with the same data d, the kex_params are  *)
(* left in P, so Q = P).                                                     *)
(*                                                                           *)
(* The statement of s2n_extension_send with them, for non-NULL pointers (as *)
(* s2n_extension_list_send calls it; the NULL cases are those of the        *)
(* statement of s2n_extension_send_spec.ml): the error                       *)
(* S2N_ERR_UNRECOGNIZED_EXTENSION for an unsupported type, the result 0 with *)
(* nothing written if the type is not sent (as in                            *)
(* s2n_extension_send_spec.ml), and otherwise, for an extension whose 4 + l  *)
(* bytes fit, the result -1 (with any error) if the callback fails or if l   *)
(* is 2 EXP 16 or more, and otherwise the result 0 with the extension        *)
(* tls_extension (iana,d) written for some d of D of length l (or -1, when   *)
(* the callback fails), the cursors advanced, and for a request the bit of   *)
(* its id set in the bitmap of the requests sent. The kex_params satisfy Q   *)
(* afterwards, with Q including P. It uses 80 bytes of stack for its frame   *)
(* and 65536 more for its callees (the window of the send callback).         *)
(*                                                                           *)
(* The keeping form of the send contract (kcontract, at the end) adds a      *)
(* decoder ko of the contents of AWS-LC's region whose value the callback    *)
(* keeps, for callers that need AWS-LC's objects other than those of the     *)
(* callback afterwards (such as the digest contexts of the transcript, which *)
(* a HelloRetryRequest rebuilds after its extensions). The statement         *)
(* S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT with it keeps   *)
(* ko as well, and implies the statement above (for the decoder \m. T); the  *)
(* lifting lemma S2N_EXTENSION_SEND_SEND_KLIFT gives it from the extended    *)
(* contract for every ko.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_connection__handshake__io"; "s2n_connection__extension_requests_sent";
   "libs2n_data"; "libs2n_data_size"];;

let () = assert (layout "s2n_connection__kex_params" = 592 &&
                 layout "s2n_connection__kex_params_size" = 440);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection at a call: cc with the kex_params kx, and for *)
(* handshake.io (ins) the fields wc, hwm and fl of the stuffer.             *)
(* ------------------------------------------------------------------------- *)

let s2n_esg_conn_gcc13_O2 = new_definition
 `s2n_esg_conn_gcc13_O2 (ins:bool) (cc:num) (kx:num) (wc:int32) (hwm:int32)
                        (fl:byte) =
    s2n_extension_send_io_gcc13_O2 ins
     (s2n_extension_send_put_gcc13_O2 cc s2n_connection__kex_params
       s2n_connection__kex_params_size kx) wc hwm fl`;;

(* ------------------------------------------------------------------------- *)
(* The generalized contract of a should_send callback at f.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_should_send_gcontract_gcc13_O2 = new_definition
 `s2n_extension_send_should_send_gcontract_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num) (ins:bool)
    (conn:int64) (cc:num) (P:num->bool) (b:bool) <=>
  !kx wc hwm fl.
     P kx
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2 f 256 pc
          tga mmf msf tlsb ea el ev xa xl xv conn
          (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) b`;;

(* ------------------------------------------------------------------------- *)
(* The generalized contract of a send callback at g.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_send_gcontract_gcc13_O2 = new_definition
 `s2n_extension_send_send_gcontract_gcc13_O2
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (ka:int64) (kl:num) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (ins:bool) (conn:int64) (cc:num) (P:num->bool) (Q:num->bool)
    (l:num) (D:byte list->bool) <=>
  !out bdata bsize rc wc hwm fl kx h blocks cont returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     P kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word n),n;
       conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; out,40;
       bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      Q kx') /\
               (read W0 s = word 0 /\
                read (memory :> bytes32(word_add out (word 28))) s =
                word_add wc (word l) /\
                read (memory :> bytes32(word_add out (word 32))) s =
                word(MAX (val hwm) (val wc + l)) /\
                (?d. D d /\ LENGTH d = l /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),l))
                          s = d) \/
                bit 31 (read W0 s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The lifting lemmas: an extended contract of a callback that holds for the *)
(* bytes of the connection with any kex_params of P and any fields of the    *)
(* stuffer, with data d (and for should_send the result b), gives the        *)
(* generalized contract with P and Q = P (it leaves the kex_params and the   *)
(* owned regions of the allocator as they are).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT = prove
 (`!f pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc P b.
     (!kx wc hwm fl.
        P kx
        ==> s2n_extension_send_should_send_xcontract_gcc13_O2 f 256 pc
             tga mmf msf tlsb ea el ev xa xl xv conn
             (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) b)
     ==> s2n_extension_send_should_send_gcontract_gcc13_O2 f pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc P b`,
  REWRITE_TAC[s2n_extension_send_should_send_gcontract_gcc13_O2]);;

let S2N_EXTENSION_SEND_SEND_GLIFT_STMT =
 `!g pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc P d.
     allocator_model regions align heap_repr live alloc free /\
     (!kx wc hwm fl.
        P kx
        ==> s2n_extension_send_send_xcontract_gcc13_O2 g 256 pc
             tga mmf msf tlsb ea el ev xa xl xv ins conn
             (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) d)
     ==> s2n_extension_send_send_gcontract_gcc13_O2 g 65536 pc
          tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions heap_repr live
          ins conn cc P P (LENGTH d) (\x. x = d)`;;

let S2N_EXTENSION_SEND_SEND_GLIFT =
  assume_spec S2N_EXTENSION_SEND_SEND_GLIFT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_connection__handshake__io__write_cursor");;

let S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn out ins iana resp minv sendf shouldf cc kx av rcv snt b P Q l D
   bdata bsize rc wc hwm fl h blocks cont pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65616 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_should_send_gcontract_gcc13_O2 shouldf pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc P b /\
     s2n_extension_send_send_gcontract_gcc13_O2 sendf 65536 pc
      tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions heap_repr live
      ins conn cc P Q l D /\
     (!x. P x ==> Q x) /\ P kx /\
     kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ~(ext = word 0) /\ ~(shouldf = word 0) /\ ~(sendf = word 0) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 4 + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65616),65616;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65616),65616))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__send))) s = sendf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__should_send))) s = shouldf /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      Q kx') /\
               (if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 resp /\
                        ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                        val av < val minv \/ ~b then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s = wc /\
                  read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s = snt
                else if 2 EXP 16 <= l then
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + l)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + l)) /\
                  (?d. D d /\ LENGTH d = l /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                                                4 + l)) s =
                       tls_extension(iana,d)) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  (if bit 0 resp then snt
                   else s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana)) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65616),
                                      65616);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The keeping form of the send contract (kcontract): the generalized        *)
(* contract with a decoder ko of the contents of AWS-LC's region (ka,kl)     *)
(* whose value the callback keeps: for the contents m of the region at the   *)
(* call, the contents m' afterwards have ko m' = ko m. With ko the decoder   *)
(* of the objects of AWS-LC other than those that the callback creates or    *)
(* works on (as the ko of crypto_kex_contracts.ml, which the key-agreement   *)
(* functions keep), the callback keeps those objects, for example the digest *)
(* contexts of the transcript; with ko the identity it leaves the region as  *)
(* it is. The generalized contract is the keeping one for the decoder \m. T. *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_send_kcontract_gcc13_O2 = new_definition
 `s2n_extension_send_send_kcontract_gcc13_O2
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (ka:int64) (kl:num) (ko:num->K)
    (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (ins:bool) (conn:int64) (cc:num) (P:num->bool) (Q:num->bool)
    (l:num) (D:byte list->bool) <=>
  !out bdata bsize rc wc hwm fl kx h blocks cont m returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     P kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word n),n;
       conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; out,40;
       bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      Q kx') /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (read W0 s = word 0 /\
                read (memory :> bytes32(word_add out (word 28))) s =
                word_add wc (word l) /\
                read (memory :> bytes32(word_add out (word 32))) s =
                word(MAX (val hwm) (val wc + l)) /\
                (?d. D d /\ LENGTH d = l /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),l))
                          s = d) \/
                bit 31 (read W0 s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_SEND_SEND_KCONTRACT_TRIVIAL = prove
 (`!g n pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions
    (heap_repr:H->armstate->bool) live ins conn cc P Q l D.
     s2n_extension_send_send_gcontract_gcc13_O2 g n pc tga mmf msf tlsb
      ea el ev xa xl xv dv ka kl regions heap_repr live ins conn cc P Q l D
     ==> s2n_extension_send_send_kcontract_gcc13_O2 g n pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl (\m:num. T) regions heap_repr live
          ins conn cc P Q l D`,
  REWRITE_TAC[s2n_extension_send_send_gcontract_gcc13_O2;
              s2n_extension_send_send_kcontract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_X_ASSUM(fun th ->
    let th' = UNDISCH(SPECL [`out:int64`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
      `blocks:(int64#num)list`; `cont:int64#num->num`;
      `returnaddress:int64`; `stackpointer:int64`] th) in
    let args = snd(strip_comb(concl th')) in
    MAP_EVERY EXISTS_TAC [el 1 args; el 2 args] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ACCEPT_TAC th']) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The lifting lemma of the keeping contract: a callback that meets the      *)
(* extended contract (which lets it change neither AWS-LC's region nor the   *)
(* kex_params) meets the keeping contract for every decoder ko.              *)

let S2N_EXTENSION_SEND_SEND_KLIFT_STMT =
 `!g pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc P d.
     allocator_model regions align heap_repr live alloc free /\
     (!kx wc hwm fl.
        P kx
        ==> s2n_extension_send_send_xcontract_gcc13_O2 g 256 pc
             tga mmf msf tlsb ea el ev xa xl xv ins conn
             (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) d)
     ==> s2n_extension_send_send_kcontract_gcc13_O2 g 65536 pc
          tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
          live ins conn cc P P (LENGTH d) (\x. x = d)`;;

let S2N_EXTENSION_SEND_SEND_KLIFT =
  assume_spec S2N_EXTENSION_SEND_SEND_KLIFT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_extension_send with the keeping contract of the send *)
(* callback (the should_send callback, whose contract has a frame of stack   *)
(* only, cannot change AWS-LC's region): as the statement above, and in      *)
(* every case the contents m' of AWS-LC's region afterwards have the value   *)
(* ko m' = ko m of their contents m at the start.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn out ins iana resp minv sendf shouldf cc kx av rcv snt b P Q l D
   bdata bsize rc wc hwm fl h blocks cont pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) m regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65616 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_should_send_gcontract_gcc13_O2 shouldf pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc P b /\
     s2n_extension_send_send_kcontract_gcc13_O2 sendf 65536 pc
      tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live
      ins conn cc P Q l D /\
     (!x. P x ==> Q x) /\ P kx /\
     kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ~(ext = word 0) /\ ~(shouldf = word 0) /\ ~(sendf = word 0) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 4 + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65616),65616;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65616),65616))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__send))) s = sendf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__should_send))) s = shouldf /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      Q kx') /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 resp /\
                        ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                        val av < val minv \/ ~b then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s = wc /\
                  read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s = snt
                else if 2 EXP 16 <= l then
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + l)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + l)) /\
                  (?d. D d /\ LENGTH d = l /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                                                4 + l)) s =
                       tls_extension(iana,d)) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  (if bit 0 resp then snt
                   else s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana)) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65616),
                                      65616);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
