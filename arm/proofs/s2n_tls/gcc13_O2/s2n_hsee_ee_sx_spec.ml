(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The send callbacks of the extension list of EncryptedExtensions that read *)
(* memory outside the connection, stated so that what they read is a fact    *)
(* about the data of the library or about the configuration of the           *)
(* connection and not about the environment region (ea,el):                  *)
(*                                                                           *)
(*  - the send callback of the application_layer_protocol_negotiation        *)
(*    extension calls strlen through the GOT, whose slot is in the data      *)
(*    segment of the library. The theorem S2N_ALPN_SEND_X_GCC13_O2_IMAGE_    *)
(*    SUBROUTINE_CORRECT of s2n_alpn_send_spec.ml has the hypothesis that in *)
(*    every state in which the region (ea,el) has the contents ev the slot   *)
(*    holds slf, which is false for a state that differs from a given one    *)
(*    in the slot only, outside (ea,el). The contract s2n_hsee_send_         *)
(*    sxcontract below is the extended contract of s2n_extension_send_       *)
(*    spec.ml with the slot among the facts of the precondition (with the    *)
(*    slots of __tls_get_addr, memmove and memset) and apart from what the   *)
(*    callback writes. S2N_HSEE_SXLIFT lifts it to the key-carrying          *)
(*    contract (jcontract of s2n_hssh_kx_spec.ml, the lemma S2N_EXTENSION_   *)
(*    SEND_SEND_JLIFT of s2n_hssh_kx_lift_spec.ml for the extended           *)
(*    contract), the slot being given in the states of the precondition of   *)
(*    the jcontract by its fact about the data segment (the contents dv):    *)
(*    in every state in which the data segment of the library has the        *)
(*    contents dv, the slot holds slf.                                       *)
(*  - the should-send callback of the quic_transport_parameters extension    *)
(*    reads the flags byte of the configuration when the connection is not   *)
(*    marked as QUIC and has a configuration: S2N_HSEE_QUIC_SHOULD_SEND_X    *)
(*    is its theorem for the extended contract with the byte given as a      *)
(*    fact about the second region (xa,xl) of the contract (in every state   *)
(*    in which that region has the contents xv, the byte at the pointer of   *)
(*    the configuration is fflags), as the configuration is a block of the   *)
(*    allocator and not a part of the environment.                           *)
(*                                                                           *)
(* STATUS: assumed specs, proved in s2n_hsee_ee_sx_proof.ml (the first two,  *)
(* by the proofs of the committed theorems of the callbacks with the facts   *)
(* about the slot and the byte as facts of the states that the proofs reach) *)
(* and s2n_hsee_ee_sxlift_proof.ml (the lifting lemma, the proof of          *)
(* S2N_EXTENSION_SEND_SEND_JLIFT with the slot).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_lift_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_strlen"; "s2n_connection__quic_enabled"; "s2n_connection__config";
   "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The extended contracts of a send callback with the GOT slot of strlen.    *)
(* ------------------------------------------------------------------------- *)

let s2n_hsee_send_sxcontract = new_definition
 `s2n_hsee_send_sxcontract
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (slf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64)
    (xl:num) (xv:num) (ins:bool) (conn:int64) (cc:num) (d:byte list) <=>
  !out bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + LENGTH d <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; xa,xl; conn,s2n_connection_size;
          out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\ read W0 s = word 0 /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word_add wc (word(LENGTH d)) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm) (val wc + LENGTH d)) /\
               word_and (read (memory :> bytes8(word_add out (word 36))) s)
                        (word 251) =
               word_and fl (word 251) /\
               read (memory :> bytelist(word_add bdata (word(val wc)),
                                        LENGTH d)) s = d)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),LENGTH d);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let s2n_hsee_send_error_sxcontract = new_definition
 `s2n_hsee_send_error_sxcontract
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (slf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64)
    (xl:num) (xv:num) (ins:bool) (conn:int64) (cc:num) (d:byte list)
    (err:num) <=>
  !out bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bsize < val wc + LENGTH d /\ ~bit 1 fl /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; xa,xl; conn,s2n_connection_size;
          out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\ bit 31 (read W0 s) /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               word err)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* s2n_alpn_send for the contract with the slot of strlen: the data and the  *)
(* error of the committed theorem S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE  *)
(* _CORRECT, without the hypothesis about the environment.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ALPN_SEND_SX_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc slf.
     s2n_alpns_strlen_contract slf ea el ev /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0)
     ==> s2n_hsee_send_sxcontract
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf slf tlsb ea el ev xa xl xv ins conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc]) /\
         s2n_hsee_send_error_sxcontract
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf slf tlsb ea el ev xa xl xv ins conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc])
          S2N_ERR_STUFFER_IS_FULL`;;

let S2N_HSEE_ALPN_SEND_SX =
  assume_spec S2N_HSEE_ALPN_SEND_SX_STMT;;

(* ------------------------------------------------------------------------- *)
(* s2n_quic_transport_params_should_send for the extended contract, with the *)
(* flags byte of the configuration given by the second region (xa,xl).       *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_QUIC_SHOULD_SEND_X_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv conn cc fflags.
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(xa,xl)) s = xv
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags)
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_quic_transport_params_should_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv conn cc
          (bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):
                  byte) \/
           ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 =
             word 0) /\
           bit 1 fflags)`;;

let S2N_HSEE_QUIC_SHOULD_SEND_X =
  assume_spec S2N_HSEE_QUIC_SHOULD_SEND_X_STMT;;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma of the contract with the slot: the key-carrying         *)
(* contract of a callback that touches neither the kex_params nor AWS-LC's   *)
(* region (S2N_EXTENSION_SEND_SEND_JLIFT of s2n_hssh_kx_lift_spec.ml) from   *)
(* its contract with the slot of strlen, for the slot that the data segment  *)
(* of the library fixes.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_SXLIFT_STMT =
 `!g pc tga mmf msf slf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions
   align (heap_repr:H->armstate->bool) live alloc free ins conn cc P d.
     allocator_model regions align heap_repr live alloc free /\
     (!s. read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     (!kx wc hwm fl.
        P kx
        ==> s2n_hsee_send_sxcontract g 256 pc
             tga mmf msf slf tlsb ea el ev xa xl xv ins conn
             (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) d)
     ==> s2n_extension_send_send_jcontract_gcc13_O2 g 65536 pc
          tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
          live ins conn cc P P (LENGTH d) (\x. x = d)
          (\d' kx kx' m m'. kx' = kx /\ m' = m)`;;

let S2N_HSEE_SXLIFT =
  assume_spec S2N_HSEE_SXLIFT_STMT;;
