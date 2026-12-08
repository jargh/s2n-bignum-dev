(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_process(list_type, conn, parsed) in the image with the *)
(* generalized contract of the recv callbacks (s2n_extension_recv_gen_       *)
(* spec.ml) and the statement of s2n_extension_process_gen_spec.ml for each  *)
(* call, in place of the narrow contract and statement of                    *)
(* s2n_extension_list_process_spec.ml, whose function it computes: if parsed *)
(* is NULL the error S2N_ERR_NULL is reported, if list_type is not below 10  *)
(* S2N_ERR_SAFETY, and otherwise s2n_extension_process(type, conn, parsed)   *)
(* is called for the types of the list in order, the result being 0, or -1   *)
(* as soon as a call fails (the error is the callee's).                      *)
(*                                                                           *)
(* The outcome of a callback is not a function of the state, so the          *)
(* statement threads the states that the calls can leave as the relation     *)
(* s2n_elg_reach_gcc13_O2 ... i m c: the contents m of AWS-LC's region and   *)
(* the bytes c of the connection after the first i calls, from the contents  *)
(* ma and the bytes cc at the call (s2n_elg_step_gcc13_O2 is the relation of *)
(* one call, that of s2n_epg_ok_gcc13_O2). The bytes of the table are those  *)
(* of s2n_elp_table_gcc13_O2: each call that succeeds sets the processed     *)
(* flag of the entry of its id and nothing else of the table changes (the    *)
(* callbacks leave the table as it is: for a table inside the connection,    *)
(* ins, which is part of the bytes c, s2n_erg_same_gcc13_O2 says so). The    *)
(* callbacks of the type i are given for every state that can be reached:    *)
(* for the bytes c of the connection, the recv callback (for an entry with   *)
(* data) has the generalized contract with the outcome relations R i c and E *)
(* i c (a relation of the contents of AWS-LC's region, the bytes of the      *)
(* connection and the error code, for that state), and the if_missing        *)
(* callback (for an entry without data) the generalized contract of          *)
(* s2n_extension_is_missing_gcontract_spec.ml (with the second region        *)
(* (xa,xl) and the data segment of the library that it reads) for a region   *)
(* (conn + wo i,wl i) of the connection that it may write (outside the       *)
(* bitmaps, 9 bytes, and the table of the ClientHello, 704 bytes), with the  *)
(* results mb i c, mw' i c and merr i c for that state; the data d i are     *)
(* those of the entry of the type in the table. The contracts are needed     *)
(* only for the states that are reached (all the calls before the type       *)
(* succeed).                                                                 *)
(*                                                                           *)
(* The result: -1 with S2N_ERR_NULL for a NULL parsed, with S2N_ERR_SAFETY   *)
(* if list_type is not below 10, and, after the calls, either -1 with the    *)
(* error of the call i that fails, for a state m, c that the first i calls   *)
(* can leave (s2n_elg_error_gcc13_O2: the relation s2n_epg_err_gcc13_O2 of   *)
(* the call at that state, with the contents of AWS-LC's region afterwards), *)
(* or 0, with the bytes of the connection and the contents of AWS-LC's       *)
(* region that the n calls can leave and the table after the n calls. The    *)
(* allocator is in some state that represents the memory afterwards and in   *)
(* which the blocks of the caller are live with their contents; AWS-LC's     *)
(* region keeps the value of the decoder ko. On an error the connection and  *)
(* the table may have changed.                                               *)
(*                                                                           *)
(* The array arr, the types tys j, their callbacks and the entry of the list *)
(* are constant data (in the writable data of the library, set by the        *)
(* loader's relocations), given as preconditions of the state as in          *)
(* s2n_extension_list_process_spec.ml; the callbacks are not NULL (the       *)
(* types of the tables of the library have both) and the types are supported *)
(* extensions (as those of the lists of the library are: the IANA value of   *)
(* each is in s2n_supported_extensions_gcc13_O2). The statement assumes      *)
(* that the connection (not NULL) and the table do not wrap around the end   *)
(* of the address space, that the data of the entries of the types are       *)
(* disjoint from what the calls write (with size 0 for NULL data, as the     *)
(* debug-only invariant of blobs says), and the table of the ids as          *)
(* s2n_extension_type_init makes it. It uses 64 bytes of stack for its frame *)
(* and 65696 more for its callees, and assumes that the stack does not       *)
(* contain the address 0 (the range word 0,4096 is among those disjoint from *)
(* it).                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The call for the type i: its relation of success (the state m, c becomes  *)
(* m', c1) and of failure (the error e, with the contents m' of AWS-LC's     *)
(* region afterwards), from the entry of the type in the table after the     *)
(* first i calls, whose bytes are s2n_elp_table_gcc13_O2 iana pt i.          *)
(* ------------------------------------------------------------------------- *)

let s2n_elg_stept_gcc13_O2 = new_definition
 `s2n_elg_stept_gcc13_O2 (ins:bool) (iana:int16) (resp:byte) (minv:int16)
    (wo:num) (wl:num) (mw':num) (mb:bool)
    (R:num->num->num->bool) (t:num)
    (m:num) (c:num) (m':num) (c1:num) <=>
    s2n_epg_ok_gcc13_O2 ins iana resp minv
     (s2n_elp_av_gcc13_O2 c)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_received 3)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_responses_received
       3)
     (s2n_elp_pproc_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana))
     wo wl mw' mb R
     (~(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0))
     (s2n_elp_ptype_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = iana)
     m m' c c1`;;

let s2n_elg_errort_gcc13_O2 = new_definition
 `s2n_elg_errort_gcc13_O2 (iana:int16) (resp:byte) (minv:int16)
    (merr:num) (mb:bool) (E:num->num->num->bool) (t:num)
    (m:num) (c:num) (m':num) (e:num) <=>
    s2n_epg_err_gcc13_O2 iana resp minv (s2n_elp_av_gcc13_O2 c)
     (s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3)
     (s2n_elp_pproc_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana))
     merr mb E
     (~(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0))
     (s2n_elp_ptype_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = iana)
     m m' e`;;

let s2n_elg_step_gcc13_O2 = new_definition
 `s2n_elg_step_gcc13_O2 (ins:bool) (iana:num->int16) (resp:num->byte)
    (minv:num->int16) (wo:num->num) (wl:num->num)
    (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (pt:num) (i:num)
    (m:num) (c:num) (m':num) (c1:num) <=>
    s2n_elg_stept_gcc13_O2 ins (iana i) (resp i) (minv i) (wo i) (wl i)
     (mw' i c) (mb i c) (R i c) (s2n_elp_table_gcc13_O2 iana pt i) m c m' c1`;;

let s2n_elg_error_gcc13_O2 = new_definition
 `s2n_elg_error_gcc13_O2 (iana:num->int16) (resp:num->byte)
    (minv:num->int16) (merr:num->num->num) (mb:num->num->bool)
    (E:num->num->num->num->num->bool) (pt:num) (i:num)
    (m:num) (c:num) (m':num) (e:num) <=>
    s2n_elg_errort_gcc13_O2 (iana i) (resp i) (minv i) (merr i c) (mb i c)
     (E i c) (s2n_elp_table_gcc13_O2 iana pt i) m c m' e`;;

(* ------------------------------------------------------------------------- *)
(* The states (m,c) that the first i calls can leave: the contents of        *)
(* AWS-LC's region and the bytes of the connection.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_elg_reach_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elg_reach_gcc13_O2 (ins:bool) (iana:num->int16) (resp:num->byte)
    (minv:num->int16) (wo:num->num) (wl:num->num) (mw':num->num->num)
    (mb:num->num->bool) (R:num->num->num->num->num->bool) (pt:num)
    (cc:num) (ma:num) 0 =
    (\m c. m = ma /\ c = cc) /\
  s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R pt cc ma (SUC i) =
    (\m' c1. ?m c. s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R
                    pt cc ma i m c /\
                   s2n_elg_step_gcc13_O2 ins iana resp minv wo wl mw' mb R
                    pt i m c m' c1)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_list_process");;
let () = ignore(layout "data_extension_lists");;
let () = ignore(layout "s2n_extension_type_list__count");;
let () = ignore(layout "s2n_parsed_extensions_list_size");;
let () = ignore(layout "s2n_connection__extension_responses_received");;
let () = ignore(layout "s2n_connection__client_hello__extensions");;

let S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn parsed ins n arr tys iana resp minv recvf mfn wo wl d
   (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
   (mb:num->num->bool) (mw':num->num->num) (merr:num->num->num) cc pt
   h blocks cont ma pc returnaddress stackpointer tga mmf msf tlsb ea el ev
   xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65760 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i m c. i < n /\
              s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R pt cc
               ma i m c
              ==> (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                      (s2n_extension_id_gcc13_O2(iana i)) = word 0)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i)
                        65536 pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl
                        ko regions heap_repr live conn c (d i) (R i c)
                        (E i c)) /\
                  (s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                    (s2n_extension_id_gcc13_O2(iana i)) = word 0
                   ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev xa xl xv dv
                        conn c (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2 c (wo i) (wl i))
                        (mb i c) (mw' i c) (merr i c))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word 65760),65760;
       conn,s2n_connection_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     (~(parsed = word 0)
      ==> val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
          (if ins
           then parsed =
                word_add conn (word s2n_connection__client_hello__extensions)
           else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
                 (conn,s2n_connection_size)) /\
          ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
           regions /\
          ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
           [word 0,4096; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
            ea,el; xa,xl; ka,kl] /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
            ka,kl; conn,s2n_connection_size;
            parsed,s2n_parsed_extensions_list_size] /\
          ALL (nonoverlapping (arr,8 * n)) regions /\
          (!j. j < n
               ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\
                   ~(mfn j = word 0) /\
                   MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
                   ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 65760),65760;
                     tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                     parsed,s2n_parsed_extensions_list_size] /\
                   ALL (nonoverlapping (tys j,40)) regions /\
                   wo j + wl j <= s2n_connection_size /\
                   (wo j + wl j <= s2n_connection__extension_requests_sent \/
                    s2n_connection__extension_requests_sent + 9 <= wo j) /\
                   (wo j + wl j <= s2n_connection__client_hello__extensions \/
                    s2n_connection__client_hello__extensions +
                    s2n_parsed_extensions_list_size <= wo j) /\
                   (s2n_elp_pdata_gcc13_O2 pt
                     (s2n_extension_id_gcc13_O2(iana j)) = word 0
                    ==> val(s2n_elp_psize_gcc13_O2 pt
                             (s2n_extension_id_gcc13_O2(iana j))) = 0) /\
                   val(s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2(iana j))) +
                   val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2(iana j))) <
                   2 EXP 64 /\
                   ALL (nonoverlapping
                         (s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2(iana j)),
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2(iana j)))))
                    [word pc,libs2n_size;
                     word(pc + libs2n_data),libs2n_data_size;
                     word_sub stackpointer (word 65760),65760;
                     tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl;
                     conn,s2n_connection_size;
                     parsed,s2n_parsed_extensions_list_size; tys j,40] /\
                   ALL (nonoverlapping
                         (s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2(iana j)),
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2(iana j)))))
                    regions))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\
               read X2 s = parsed /\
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
                        mfn j /\
                        read (memory :> bytelist
                               (s2n_elp_pdata_gcc13_O2 pt
                                 (s2n_extension_id_gcc13_O2(iana j)),
                                val(s2n_elp_psize_gcc13_O2 pt
                                     (s2n_extension_id_gcc13_O2(iana j)))))
                              s = d j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                    s = pt /\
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
                     (if parsed = word 0 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL /\ m' = ma
                      else if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_SAFETY /\ m' = ma
                      else
                        (read X0 s = word 0xffffffff /\
                         (?i m c e.
                            i < n /\
                            s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl
                             mw' mb R pt cc ma i m c /\
                            read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word e /\
                            s2n_elg_error_gcc13_O2 iana resp minv merr mb E
                             pt i m c m' e) \/
                         read X0 s = word 0 /\
                         (?c1. s2n_elg_reach_gcc13_O2 ins iana resp minv wo
                                wl mw' mb R pt cc ma n m' c1 /\
                               read (memory :> bytes(conn,
                                                     s2n_connection_size))
                                    s = c1) /\
                         read (memory :> bytes
                                (parsed,s2n_parsed_extensions_list_size))
                              s = s2n_elp_table_gcc13_O2 iana pt n))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if parsed = word 0 \/
               S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 65760),65760);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 65760),65760);
                   memory :> bytes(conn,s2n_connection_size);
                   memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
