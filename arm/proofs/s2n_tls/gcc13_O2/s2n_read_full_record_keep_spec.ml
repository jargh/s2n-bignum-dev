(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image, as in      *)
(* s2n_read_full_record_spec.ml, with the facts that its callers need about  *)
(* the two fields of the connection that the error blinding does not write:  *)
(* the configuration pointer (the 8 bytes at s2n_connection__config) and the *)
(* length of the session id (the byte at s2n_connection__session_id_len).    *)
(* The statement is the committed one with these three changes:              *)
(*                                                                           *)
(*  - two more variables, cfg0 and sid0, the contents of the two fields in   *)
(*    the state before: the precondition says that they are there, and the   *)
(*    postcondition that they are still there when the result is -1;         *)
(*  - the contract of the error blinding is s2n_read_full_record_blinding_   *)
(*    keep_contract_gcc13_O2 below, the contract of the committed statement  *)
(*    with a frame that is the connection except for these two fields: the   *)
(*    committed contract (s2n_read_full_record_blinding_contract_gcc13_O2)   *)
(*    lets the callee change the whole connection, so that no statement that *)
(*    uses only it can say that a field is kept (the callee may write it);   *)
(*  - the region (sa,sl) that the error blinding may change, and the data of *)
(*    the stuffer in (idata,isize), which it wipes, are disjoint from the    *)
(*    two fields (the committed statement lets (sa,sl) overlap the           *)
(*    connection, and idata is not related to it): a callee that may write   *)
(*    there may write the fields, and the statement is false for them        *)
(*    otherwise. The two facts are added to the lists of regions that these  *)
(*    two regions avoid, so that the hypotheses keep their places.           *)
(*                                                                           *)
(* The statement S2N_RECV_IMPL_RFR_STMT of s2n_recv_impl_spec.ml has the     *)
(* first change only. It cannot be proved: a callee that meets the committed *)
(* contract may write the two fields, and the error blinding may write them  *)
(* through (sa,sl) or the data of in when these overlap them.                *)
(*                                                                           *)
(* The theorem needs the same contract hypotheses as the committed one, with *)
(* the contract of the error blinding of this file in place of the old one.  *)
(* It is as unmet as the old one in what its precondition fixes (the         *)
(* configuration, the blinding flag, the clock callback, the GOT slots of    *)
(* nanosleep and of the random generator, the state of the stuffer in): the  *)
(* contract that the theorem of s2n_connection_apply_error_blinding_spec.ml  *)
(* meets is s2n_blinding_contract_gcc13_O2 there, whose users have to state  *)
(* the facts that its precondition needs.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__session_id_len";
   "s2n_connection_size"];;

(* The pieces of the frame of the contract are the bytes 0 to 7, 16 to 159   *)
(* and 161 to 4279 of the connection                                         *)

let () = assert (layout "s2n_connection__config" = 8 &&
                 layout "s2n_connection__session_id_len" = 160 &&
                 layout "s2n_connection_size" = 4280);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_connection_apply_error_blinding at f when the guard   *)
(* at its argument holds conn, as in s2n_read_full_record_spec.ml, changing  *)
(* at most the connection except for the fields that are kept, the blob of   *)
(* in, the TLS block and the region (sa,sl), and using at most n bytes of    *)
(* stack.                                                                    *)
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
  (* The contract, and the two lists of regions that sa and idata avoid *)
  let kept_regions =
    [`word_add conn (word s2n_connection__config):int64,8`;
     `word_add conn (word s2n_connection__session_id_len):int64,1`] in
  let pat_sa = `ALL (nonoverlapping (sa:int64,sl:num))
                    (l:(int64#num)list)`
  and pat_id = `ALL (nonoverlapping (idata:int64,val(isize:int32)))
                    (l:(int64#num)list)` in
  let n_contract = ref 0 and n_sa = ref 0 and n_id = ref 0 in
  let fix c =
    match strip_comb c with
      Const("s2n_read_full_record_blinding_contract_gcc13_O2",_),a ->
        incr n_contract;
        list_mk_comb(`s2n_read_full_record_blinding_keep_contract_gcc13_O2`,a)
    | _ ->
        let is_sa = can (term_match [`sa:int64`; `sl:num`] pat_sa) c
        and is_id = can (term_match [`idata:int64`; `isize:int32`] pat_id) c in
        if is_sa || is_id
        then
          (if is_sa then incr n_sa else incr n_id;
           mk_comb(rator c,
                   mk_list(dest_list(rand c) @ kept_regions,`:int64#num`)))
        else c in
  let hyp' = list_mk_conj(map fix (conjuncts hyp)) in
  let () = assert (!n_contract = 1 && !n_sa = 1 && !n_id = 1) in
  (* The fields that are kept *)
  let cfg0 = `cfg0:int64` and sid0 = `sid0:byte` in
  let s0,prebody = dest_abs(el 1 args) and s1,postbody = dest_abs(el 2 args) in
  let kept = `read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg0 /\
              read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sid0` in
  let pre' = mk_abs(s0,mk_conj(prebody,vsubst[s0,`s:armstate`] kept))
  and post' = mk_abs(s1,mk_conj(postbody,
        mk_imp(vsubst[s1,`s:armstate`] `read X0 s = word 0xffffffff`,
               vsubst[s1,`s:armstate`] kept))) in
  list_mk_forall(vs @ [cfg0; sid0],
    mk_imp(hyp',list_mk_comb(f,[el 0 args; pre'; post'; el 3 args])));;

let () =
  if frees S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_FULL_RECORD_KEEP_..._STMT";;

let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
