(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_recv(list_type, conn, in) in the image: the receipt of *)
(* the extensions of a message for the struct s2n_connection at conn (whose  *)
(* bytes are cc), with the extension types of the list list_type (the 32-bit *)
(* s2n_extension_list_id in w0). The function puts a table of the parsed     *)
(* extensions (the struct s2n_parsed_extensions_list of                      *)
(* s2n_extension_list_parse_spec.ml, 704 bytes) in its frame, fills it with  *)
(* zeros (memset through the PLT), parses the bytes l between the read and   *)
(* write cursors of the struct s2n_stuffer at in into it with                *)
(* s2n_extension_list_parse, and, if that succeeds, processes the extensions *)
(* with s2n_extension_list_process(list_type, conn, table)                   *)
(* (s2n_extension_list_process_spec.ml, for a table disjoint from the        *)
(* connection), whose result (0 or -1, by its sign) is the result.           *)
(*                                                                           *)
(* So the result is -1 with S2N_ERR_NULL for a NULL in, and with             *)
(* S2N_ERR_DUPLICATE_EXTENSION or S2N_ERR_BAD_MESSAGE if the bytes are not   *)
(* decoded (s2n_get_extension_list_gcc13_O2 l = NONE). Otherwise, for the    *)
(* extensions es decoded and the rest r of the bytes (the statement is for   *)
(* es and r given as the result of the decoding when it succeeds), the read  *)
(* cursor of the stuffer is after the block of the extensions and its        *)
(* tainted flag is set (as s2n_extension_list_parse leaves them), and the    *)
(* result is -1 with S2N_ERR_SAFETY if list_type is not below 10, -1 with    *)
(* the error of the first call of s2n_extension_process that fails, and      *)
(* otherwise 0, with the bytes of the connection after the calls.            *)
(*                                                                           *)
(* The statement gives the processing in terms of es rather than of the      *)
(* bytes of the table. The parsed table has, for each supported type in es,  *)
(* the entry of its id with the data of the extension and that type, not     *)
(* processed; the entries of the other ids are zeros. So for the type i of   *)
(* the list, the call of s2n_extension_process is that of                    *)
(* s2n_elp_type_error_gcc13_O2 and s2n_elp_type_conn_gcc13_O2 of             *)
(* s2n_extension_list_process_spec.ml, for an entry processed already if the *)
(* IANA value of the type is in a list pre of types processed before (empty  *)
(* here; s2n_server_extensions_recv processes one type before its list) or   *)
(* is that of an earlier type of the list, for an extension received if the  *)
(* value is the type of one of es, with the data s2n_elr_data_gcc13_O2       *)
(* below, and for an entry of the right type. s2n_elr_conn_gcc13_O2 and      *)
(* s2n_elr_error_gcc13_O2 below thread the bytes of the connection and the   *)
(* errors through the calls as s2n_extension_list_process_spec.ml does, and  *)
(* the contracts of the callbacks of the type i are for those bytes of the   *)
(* connection and that data.                                                 *)
(*                                                                           *)
(* The statement assumes the preconditions of s2n_extension_list_process     *)
(* about the list and its types, those of s2n_extension_list_parse about the *)
(* stuffer (the invariants of a valid stuffer, and its data not NULL and not *)
(* reaching the end of the address space), that the 40 bytes of the stuffer  *)
(* (even for a NULL stuffer, whose cursor and flags s2n_extension_list_parse *)
(* may write) and its data are disjoint from the image, the connection, the  *)
(* stack and the thread-local variables, the stuffer also from the array and *)
(* the types of the list, and that the stack does not wrap around the end of *)
(* the address space or contain the address 0 (the range word 0,1 among      *)
(* those disjoint from it, as for the recv callbacks). It uses 752 bytes of  *)
(* stack for its frame and 736 more for its callees.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The data of the extension of type t in the extensions es: those of the    *)
(* first one of that type (the only one, for a supported type, if es were    *)
(* decoded by s2n_get_extension_list_gcc13_O2), or no bytes if there is      *)
(* none.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_elr_data_gcc13_O2 = define
 `s2n_elr_data_gcc13_O2 (t:int16) ([]:tls_exts) = [] /\
  s2n_elr_data_gcc13_O2 t (CONS (h:tls_ext) es) =
    if FST h = t then SND h else s2n_elr_data_gcc13_O2 t es`;;

(* ------------------------------------------------------------------------- *)
(* The list in terms of the extensions es received and the types pre         *)
(* processed before it: the bytes of the connection after the first i calls  *)
(* when they succeed (from cc) and the error of the first of the first i     *)
(* calls that fails (or NONE), as s2n_elp_conn_gcc13_O2 and                  *)
(* s2n_elp_error_gcc13_O2 of s2n_extension_list_process_spec.ml give them    *)
(* for the table that s2n_extension_list_parse makes.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_elr_conn_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elr_conn_gcc13_O2 (pre:int16 list) (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (wo:num->num) (wl:num->num) (cw':num->num)
     (mw':num->num) (cc:num) (es:tls_exts) 0 = cc /\
  s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es (SUC i) =
    s2n_elp_type_conn_gcc13_O2 (iana i) (resp i) (minv i) (wo i) (wl i)
     (cw' i) (mw' i)
     (MEM (iana i) pre \/ (?j. j < i /\ iana j = iana i))
     (MEM (iana i) (MAP FST es))
     (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es i)`;;

let s2n_elr_error_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elr_error_gcc13_O2 (pre:int16 list) (iana:num->int16)
     (resp:num->byte) (minv:num->int16) (recvf:num->int64)
     (mfn:num->int64) (wo:num->num) (wl:num->num) (b:num->bool)
     (cw':num->num) (err:num->num) (mb:num->bool) (mw':num->num)
     (merr:num->num) (cc:num) (es:tls_exts) 0 =
    NONE /\
  s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw' err mb mw'
     merr cc es (SUC i) =
    if s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw' err mb
        mw' merr cc es i = NONE
    then s2n_elp_type_error_gcc13_O2 (iana i) (resp i) (minv i) (recvf i)
          (mfn i) (b i) (err i) (mb i) (merr i)
          (MEM (iana i) pre \/ (?j. j < i /\ iana j = iana i))
          (MEM (iana i) (MAP FST es)) T
          (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es i)
    else s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw' err
          mb mw' merr cc es i`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_list_recv");;
let () = ignore(layout "got_memset");;

let S2N_EXTENSION_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn stuffer n arr tys iana resp minv recvf mfn wo wl
   b cw' err mb mw' merr cc bdata bsize rc wc fl l es r
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 1488 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (s2n_get_extension_list_gcc13_O2 l = NONE \/
      s2n_get_extension_list_gcc13_O2 l = SOME(es,r)) /\
     (s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
      ==> !i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
              s2n_elr_error_gcc13_O2 [] iana resp minv recvf mfn wo wl b cw'
               err mb mw' merr cc es i = NONE
              ==> (~(recvf i = word 0)
                   ==> s2n_extension_recv_recv_contract_gcc13_O2 (recvf i) 512
                        pc tga mmf msf tlsb ea el ev conn
                        (s2n_elr_conn_gcc13_O2 [] iana resp minv wo wl cw' mw'
                          cc es i)
                        (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2
                          (s2n_elr_conn_gcc13_O2 [] iana resp minv wo wl cw'
                            mw' cc es i)
                          (wo i) (wl i))
                        (s2n_elr_data_gcc13_O2 (iana i) es) (b i) (cw' i)
                        (err i)) /\
                  (~(mfn i = word 0)
                   ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev conn
                        (s2n_elr_conn_gcc13_O2 [] iana resp minv wo wl cw' mw'
                          cc es i)
                        (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2
                          (s2n_elr_conn_gcc13_O2 [] iana resp minv wo wl cw'
                            mw' cc es i)
                          (wo i) (wl i))
                        (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 1488),1488))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          conn,s2n_connection_size; stuffer,40] /\
     (!j. j < n
          ==> ~(tys j = word 0) /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 1488),1488;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                stuffer,40] /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j)) /\
     (~(stuffer = word 0)
      ==> ~(bdata = word 0) /\ val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          nonoverlapping (stuffer,40) (bdata,val bsize) /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size])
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_extension_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if s2n_extension_list_duplicate_gcc13_O2 l
                       then S2N_ERR_DUPLICATE_EXTENSION
                       else S2N_ERR_BAD_MESSAGE)
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(val wc - LENGTH r) /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4) /\
                  (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SAFETY
                   else if ~(s2n_elr_error_gcc13_O2 [] iana resp minv recvf mfn
                              wo wl b cw' err mb mw' merr cc es n = NONE) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(s2n_elp_code_gcc13_O2
                           (s2n_elr_error_gcc13_O2 [] iana resp minv recvf mfn
                             wo wl b cw' err mb mw' merr cc es n))
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(conn,s2n_connection_size)) s =
                     s2n_elr_conn_gcc13_O2 [] iana resp minv wo wl cw' mw' cc
                      es n)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1488),1488);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EXTENSION_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
