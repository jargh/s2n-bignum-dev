(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image, as in      *)
(* s2n_read_full_record_spec.ml, with the facts that its callers need about  *)
(* the two fields of the connection that the function does not write: the    *)
(* configuration pointer (the 8 bytes at s2n_connection__config, the         *)
(* variable cfg of the statement) and the length of the session id (the byte *)
(* at s2n_connection__session_id_len). The statement is the one of           *)
(* s2n_read_full_record_spec.ml with one more variable, sid0, the contents   *)
(* of the length of the session id in the state before: the precondition     *)
(* says that it is there, and the postcondition that, when the result is -1, *)
(* the configuration pointer (cfg, which the precondition of the statement   *)
(* already fixes) and the length of the session id are still there. The      *)
(* frame is that of the committed statement (the whole connection, so that   *)
(* no caller of that statement can say that a field is kept: the function    *)
(* and its callees may write it, and the postcondition here says that they   *)
(* do not on a failure).                                                     *)
(*                                                                           *)
(* The contract of the error blinding of the statement is                    *)
(* s2n_blinding_contract_gcc13_O2 of s2n_connection_apply_error_blinding_    *)
(* spec.ml, as in s2n_read_full_record_spec.ml. Its frame is precise (the 13 *)
(* bytes of the stuffer in from its read cursor, the two flags, the delay    *)
(* and the timer of the connection, the data of in up to its high water      *)
(* mark, the region of the clock callback, AWS-LC's region, the TLS block    *)
(* and the stack): it leaves out the configuration pointer and the length of *)
(* the session id, and the regions that it writes outside the connection     *)
(* (the data of in, the region of the clock callback, AWS-LC's region) are   *)
(* disjoint from the connection by the hypotheses of the statement, so that  *)
(* the contract of the error blinding of the earlier version of this         *)
(* statement, s2n_read_full_record_blinding_keep_contract_gcc13_O2 below,    *)
(* which kept the two fields out of a frame that was the whole connection,   *)
(* is not taken by any statement any more (it is not met by the code: see    *)
(* CONTRACT_AUDIT.md; s2n_read_full_record_spec.ml has the same remark about *)
(* the contract that it defines).                                            *)
(*                                                                           *)
(* The statement S2N_RI_RFR_STMT of the proof of s2n_recv_impl               *)
(* (s2n_recv_impl_proof.ml) is a corollary of this one for the first record  *)
(* of a stream.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__session_id_len";
   "s2n_connection_size"];;

(* The pieces of the old frame of the contract below were the bytes 0 to 7,  *)
(* 16 to 159 and 161 to 4279 of the connection                               *)

let () = assert (layout "s2n_connection__config" = 8 &&
                 layout "s2n_connection__session_id_len" = 160 &&
                 layout "s2n_connection_size" = 4280);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_connection_apply_error_blinding at f when the guard   *)
(* at its argument holds conn, as in s2n_read_full_record_spec.ml, changing  *)
(* at most the connection except for the fields that are kept, the blob of   *)
(* in, the TLS block and the region (sa,sl), and using at most n bytes of    *)
(* stack. It is the contract that the earlier version of the statement       *)
(* below took; it is not met (CONTRACT_AUDIT.md), no statement takes it any  *)
(* more, and it stays defined.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_read_full_record_blinding_keep_contract_gcc13_O2 = new_definition
 `s2n_read_full_record_blinding_keep_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64)
    (sa:int64) (sl:num) <=>
  !guard idata isize returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          idata,val isize; sa,sl; guard,8] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; idata,val isize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; guard,8]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes64 guard) s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,8);
                      memory :> bytes(word_add conn (word 16),144);
                      memory :> bytes(word_add conn (word 161),4119);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(sa,sl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement: that of s2n_read_full_record_spec.ml with the changes of   *)
(* the header, made on the term (so that the rest of the hypotheses and of   *)
(* the conclusion are those of the committed statement, in the same places). *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let vs,bod =
    strip_forall S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  (* The fields that are kept *)
  let sid0 = `sid0:byte` in
  let s0,prebody = dest_abs(el 1 args) and s1,postbody = dest_abs(el 2 args) in
  let sidfact = `read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sid0` in
  let kept = `read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
              read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sid0` in
  let pre' = mk_abs(s0,mk_conj(prebody,vsubst[s0,`s:armstate`] sidfact))
  and post' = mk_abs(s1,mk_conj(postbody,
        mk_imp(vsubst[s1,`s:armstate`] `read X0 s = word 0xffffffff`,
               vsubst[s1,`s:armstate`] kept))) in
  list_mk_forall(vs @ [sid0],
    mk_imp(hyp,list_mk_comb(f,[el 0 args; pre'; post'; el 3 args])));;

let () =
  if frees S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_FULL_RECORD_KEEP_..._STMT";;

let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
