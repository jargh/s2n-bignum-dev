(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_recv(list_type, conn, in) in the image with the        *)
(* generalized contract of the recv callbacks (s2n_extension_recv_gen_       *)
(* spec.ml), in place of the narrow contract of s2n_extension_list_recv_     *)
(* spec.ml, whose function it computes: the bytes l between the read and     *)
(* write cursors of the stuffer at in are decoded into a table of the parsed *)
(* extensions in the frame (s2n_extension_list_parse), and, if that          *)
(* succeeds, the extensions are processed with s2n_extension_list_process    *)
(* (s2n_extension_list_process_gen_spec.ml), whose result is the result.     *)
(*                                                                           *)
(* The statement is in terms of the extensions es decoded from l, as         *)
(* s2n_extension_list_recv_spec.ml states it, and the relations of           *)
(* s2n_extension_list_process_gen_spec.ml: the states (m,c) that the first i *)
(* calls can leave (s2n_elrg_reach_gcc13_O2 ... i m c: the contents m of     *)
(* AWS-LC's region and the bytes c of the connection, from ma and cc at the  *)
(* call), where the call for the type i is that of s2n_epg_ok_gcc13_O2 for   *)
(* an entry processed already if the IANA value of the type is in a list pre *)
(* of types processed before (empty here; s2n_server_extensions_recv         *)
(* processes one type before its list) or is that of an earlier type of the  *)
(* list, for an extension received if the value is the type of one of es,    *)
(* with the data s2n_elr_data_gcc13_O2, and for an entry of the right type.  *)
(* The callbacks of the type i are given for every state that can be         *)
(* reached, as in s2n_extension_list_process_gen_spec.ml (the recv callback  *)
(* with the generalized contract and the relations R i c and E i c, the      *)
(* if_missing callback with the generalized contract of                      *)
(* s2n_extension_is_missing_gcontract_spec.ml and the results mb i c, mw' i  *)
(* c and merr i c).                                                          *)
(*                                                                           *)
(* The result is -1 with S2N_ERR_NULL for a NULL in, with                    *)
(* S2N_ERR_DUPLICATE_EXTENSION or S2N_ERR_BAD_MESSAGE if the bytes are not   *)
(* decoded (s2n_get_extension_list_gcc13_O2 l = NONE) and the contents of    *)
(* AWS-LC's region unchanged in these cases. Otherwise the read cursor of    *)
(* the stuffer is after the block of the extensions and its tainted flag is  *)
(* set (as s2n_extension_list_parse leaves them), and the result is -1 with  *)
(* S2N_ERR_SAFETY if list_type is not below 10, -1 with the error of the     *)
(* call i that fails for a state m, c that the first i calls can leave, or   *)
(* 0 with a state m', c1 that the n calls can leave. The allocator is in     *)
(* some state that represents the memory afterwards and in which the blocks  *)
(* of the caller are live with their contents; AWS-LC's region keeps the     *)
(* value of the decoder ko.                                                  *)
(*                                                                           *)
(* The statement assumes the preconditions of s2n_extension_list_process_gen *)
(* about the list and its types, those of s2n_extension_list_parse about the *)
(* stuffer (the invariants of a valid stuffer, and its data not NULL and not *)
(* reaching the end of the address space), that the 40 bytes of the stuffer  *)
(* (even for a NULL stuffer, whose cursor and flags s2n_extension_list_parse *)
(* may write) and its data are disjoint from the image, the connection, the  *)
(* stack, AWS-LC's region, the allocator's regions and the thread-local      *)
(* variables, the stuffer also from the array and the types of the list, and *)
(* that the stack does not wrap around the end of the address space or       *)
(* contain the address 0 (the range word 0,4096 is among those disjoint from *)
(* it). It uses 752 bytes of stack for its frame and 65760 more for its      *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The call for the type i, for the types pre processed before and the       *)
(* extensions es received: its relations of success and failure.             *)
(* ------------------------------------------------------------------------- *)

let s2n_elrg_proc_gcc13_O2 = new_definition
 `s2n_elrg_proc_gcc13_O2 (pre:int16 list) (iana:num->int16) (i:num) =
    (MEM (iana i) pre \/ (?j. j < i /\ iana j = iana i))`;;

let s2n_elrg_step_gcc13_O2 = new_definition
 `s2n_elrg_step_gcc13_O2 (pre:int16 list) (es:tls_exts)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (wo:num->num)
    (wl:num->num) (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (i:num)
    (m:num) (c:num) (m':num) (c1:num) <=>
    s2n_epg_ok_gcc13_O2 F (iana i) (resp i) (minv i) (s2n_elp_av_gcc13_O2 c)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_received 3)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_responses_received
       3)
     (if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0)
     (wo i) (wl i) (mw' i c) (mb i c) (R i c)
     (MEM (iana i) (MAP FST es)) T m m' c c1`;;

let s2n_elrg_error_gcc13_O2 = new_definition
 `s2n_elrg_error_gcc13_O2 (pre:int16 list) (es:tls_exts)
    (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (merr:num->num->num) (mb:num->num->bool)
    (E:num->num->num->num->num->bool) (i:num)
    (m:num) (c:num) (m':num) (e:num) <=>
    s2n_epg_err_gcc13_O2 (iana i) (resp i) (minv i) (s2n_elp_av_gcc13_O2 c)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3)
     (if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0)
     (merr i c) (mb i c) (E i c) (MEM (iana i) (MAP FST es)) T m m' e`;;

(* ------------------------------------------------------------------------- *)
(* The states (m,c) that the first i calls can leave.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_elrg_reach_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elrg_reach_gcc13_O2 (pre:int16 list) (es:tls_exts)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (wo:num->num)
    (wl:num->num) (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (cc:num) (ma:num) 0 =
    (\m c. m = ma /\ c = cc) /\
  s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw' mb R cc ma
   (SUC i) =
    (\m' c1. ?m c. s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw' mb
                    R cc ma i m c /\
                   s2n_elrg_step_gcc13_O2 pre es iana resp minv wo wl mw' mb R
                    i m c m' c1)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_list_recv");;
let () = ignore(layout "got_memset");;

let S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn stuffer n arr tys iana resp minv recvf mfn wo wl
   (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
   (mb:num->num->bool) (mw':num->num->num) (merr:num->num->num) cc
   bdata bsize rc wc fl l es r h blocks cont ma
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 66512 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (s2n_get_extension_list_gcc13_O2 l = NONE \/
      s2n_get_extension_list_gcc13_O2 l = SOME(es,r)) /\
     (s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
      ==> !i m c. i < n /\
                  s2n_elrg_reach_gcc13_O2 [] es iana resp minv wo wl mw' mb R
                   cc ma i m c
                  ==> (MEM (iana i) (MAP FST es)
                       ==> s2n_extension_recv_recv_gcontract_gcc13_O2
                            (recvf i) 65536 pc tga mmf msf tlsb ea el ev xa
                            xl xv dv ka kl ko regions heap_repr live conn c
                            (s2n_elr_data_gcc13_O2 (iana i) es) (R i c)
                            (E i c)) /\
                      (~(MEM (iana i) (MAP FST es))
                       ==>
                       s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev xa xl xv dv
                        conn c (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2 c (wo i) (wl i))
                        (mb i c) (mw' i c) (merr i c))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 66512),66512;
       conn,s2n_connection_size; stuffer,40]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 66512),66512))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (arr,8 * n))
      [word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\ ~(mfn j = word 0) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 66512),66512;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                stuffer,40] /\
              ALL (nonoverlapping (tys j,40)) regions /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j) /\
              (wo j + wl j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo j)) /\
     (~(stuffer = word 0)
      ==> (!j. j < n ==> nonoverlapping (tys j,40) (bdata,val bsize)) /\
          ~(bdata = word 0) /\ val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          nonoverlapping (stuffer,40) (bdata,val bsize) /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
            ea,el; xa,xl; ka,kl; conn,s2n_connection_size] /\
          ALL (nonoverlapping (bdata,val bsize)) regions)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\
               read X2 s = stuffer /\
               (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
                ==> read (memory :> bytes64
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__extension_types))) s =
                    arr /\
                    read (memory :> bytes8
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__count))) s =
                    word n) /\
               (!j. j < n
                    ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                             s = tys j /\
                        read (memory :> bytes16(tys j)) s = iana j /\
                        read (memory :> bytes8(word_add (tys j)
                               (word s2n_extension_type__is_response))) s =
                        resp j /\
                        read (memory :> bytes16(word_add (tys j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__recv))) s =
                        recvf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__if_missing))) s =
                        mfn j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko ma /\
                     (if stuffer = word 0 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL /\ m' = ma
                      else if s2n_get_extension_list_gcc13_O2 l = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(if s2n_extension_list_duplicate_gcc13_O2 l
                             then S2N_ERR_DUPLICATE_EXTENSION
                             else S2N_ERR_BAD_MESSAGE) /\ m' = ma
                      else
                        read (memory :> bytes32(word_add stuffer (word 24)))
                             s = word(val wc - LENGTH r) /\
                        read (memory :> bytes8(word_add stuffer (word 36)))
                             s = word_or fl (word 4) /\
                        (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
                         then
                           read X0 s = word 0xffffffff /\
                           read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                           word S2N_ERR_SAFETY /\ m' = ma
                         else
                           (read X0 s = word 0xffffffff /\
                            (?i m c e.
                               i < n /\
                               s2n_elrg_reach_gcc13_O2 [] es iana resp minv
                                wo wl mw' mb R cc ma i m c /\
                               read (memory :> bytes32
                                      (word_add tlsb
                                        (word tls_s2n_errno))) s = word e /\
                               s2n_elrg_error_gcc13_O2 [] es iana resp minv
                                merr mb E i m c m' e) \/
                            read X0 s = word 0 /\
                            (?c1. s2n_elrg_reach_gcc13_O2 [] es iana resp
                                  minv wo wl mw' mb R cc ma n m' c1 /\
                                 read (memory :> bytes
                                        (conn,s2n_connection_size)) s =
                                 c1))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 66512),
                                      66512);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
