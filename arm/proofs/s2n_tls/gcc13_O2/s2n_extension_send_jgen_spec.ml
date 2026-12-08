(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_send(ext, conn, out) in the image with the key-carrying     *)
(* contract of the send callback (jcontract of s2n_hssh_kx_spec.ml): the     *)
(* statement of s2n_extension_send_gen_spec.ml with the keeping contract     *)
(* (kcontract) replaced by the jcontract, which adds to it a relation J of   *)
(* the data d of the extension, the kex_params kx of the connection and the  *)
(* contents m of AWS-LC's region (ka,kl) before the call and the kex_params  *)
(* and region after it, required in the outcome of the success.              *)
(*                                                                           *)
(* The postcondition is that of the keeping statement with two additions:    *)
(* in the case that the callback is called and succeeds, the data d of the   *)
(* extension satisfy J d kx kx' m m' for the kex_params kx' and the region   *)
(* m' that the function leaves; and in the cases in which the callback is    *)
(* not called and the function returns 0 without writing (the extension is a *)
(* response to a request that was not received, the actual protocol version  *)
(* is below the minimum of the extension, or the should_send callback says   *)
(* no), the kex_params and AWS-LC's region are as before. So a caller that   *)
(* chains the relations (s2n_elsj_gcc13_O2) over a list of extensions has    *)
(* them for the types sent, and the unchanged states for the others. As in   *)
(* the keeping statement, the decoder ko of AWS-LC's region is kept.         *)
(*                                                                           *)
(* The flags byte of the stuffer (at out + 36: bit 0 alloced, bit 1          *)
(* growable, bit 2 tainted) is, when an extension is sent, word_and fl 251:  *)
(* the code clears the tainted bit after the callback, which (by the clause  *)
(* of the jcontract) leaves the other bits as they were; when none is        *)
(* written, it is fl.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;

let S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn out ins iana resp minv sendf shouldf cc kx av rcv snt b P Q l D J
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
     s2n_extension_send_send_jcontract_gcc13_O2 sendf 65536 pc
      tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live
      ins conn cc P Q l D J /\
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
                       s = snt /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx /\
                  read (memory :> bytes(ka,kl)) s = m
                else if 2 EXP 16 <= l then
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + l)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + l)) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  word_and fl (word 251) /\
                  (?d. D d /\ LENGTH d = l /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                                                4 + l)) s =
                       tls_extension(iana,d) /\
                       J d kx (read (memory :> bytes(word_add conn
                                (word s2n_connection__kex_params),
                                s2n_connection__kex_params_size)) s) m
                         (read (memory :> bytes(ka,kl)) s)) /\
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

let S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
