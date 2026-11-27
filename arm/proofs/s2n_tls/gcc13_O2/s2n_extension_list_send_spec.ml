(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_send(list_type, conn, out) in the image writes the     *)
(* extensions of the list list_type (the 32-bit s2n_extension_list_id in w0) *)
(* for the struct s2n_connection at conn to the struct s2n_stuffer at out,   *)
(* as a block of extensions with a length of 2 bytes (RFC 8446, 4.2, the     *)
(* bytes tls_extensions es of common/tls13.ml). It gets the address of the   *)
(* entry list_type of the table data_extension_lists with                    *)
(* s2n_extension_type_list_get (the entry, a struct s2n_extension_type_list  *)
(* of s2n_extension_type_list_get_spec.ml, has a pointer to an array of the  *)
(* pointers to the extension types of the list and their number n, a byte),  *)
(* reserves 2 bytes for the length with s2n_stuffer_reserve_uint16, calls    *)
(* s2n_extension_send(type, conn, out) for the types of the array in order,  *)
(* reloading the number of types from the entry at each iteration, and then  *)
(* writes the length with s2n_stuffer_write_vector_size. The result is 0, or *)
(* -1 as soon as one of the callees fails (the function reports no error of  *)
(* its own: the error is the callee's).                                      *)
(*                                                                           *)
(* The statement is for lists whose types are all responses (bit 0 of their  *)
(* is_response byte set), as the lists that a server sends in reply are;     *)
(* lists with requests are not covered. For a response, s2n_extension_send   *)
(* (s2n_extension_send_spec.ml) does not change the connection, so the       *)
(* contracts of the callbacks, which are about the bytes cc of the           *)
(* connection, are the same for all the calls. The array is at arr, the type *)
(* j < n at tys j (not NULL), with the IANA value iana j, the response flag  *)
(* resp j, the minimum version minv j and the callbacks sendf j and shouldf  *)
(* j (not NULL), whose contracts (those of s2n_extension_send_spec.ml, for   *)
(* the bytes cc) give the result b j of should_send and the data d j that    *)
(* send writes, or the error err j that it reports if d j does not fit.      *)
(* These are constant data in the writable data of the library (its pointers *)
(* set by the loader's relocations, see gcc13_O2/relocs.ml), given as        *)
(* preconditions of the state, as are the pointer arr and the count n in the *)
(* entry of the list.                                                        *)
(*                                                                           *)
(* With the actual protocol version av and the bitmap rcv of the requests    *)
(* received of the connection (as in s2n_extension_send_spec.ml): the type j *)
(* is sent (s2n_els_sent_gcc13_O2) if its bit is set in rcv, av is not below *)
(* its minimum version, and should_send returns true; the extensions written *)
(* are those of the types sent, in the order of the list                     *)
(* (s2n_els_exts_gcc13_O2), and the first call that fails gives the error    *)
(* (s2n_els_error_gcc13_O2): an unsupported type, or a type sent whose       *)
(* extension does not fit after the extensions before it (the 4 bytes of its *)
(* type and length, or its data) or whose data have 2 EXP 16 bytes or more.  *)
(*                                                                           *)
(* The errors: S2N_ERR_SAFETY if list_type is not below 10, S2N_ERR_NULL if  *)
(* out is NULL, S2N_ERR_STUFFER_IS_FULL if the 2 bytes of the length do not  *)
(* fit, the error of the first call that fails, and S2N_ERR_SIZE_MISMATCH if *)
(* the extensions have 2 EXP 16 bytes or more. On success the bytes from the *)
(* write cursor wc are tls_extensions es, the write cursor and the high      *)
(* water mark advance over them, the tainted flag of the stuffer (bit 2 of   *)
(* its byte at 36) is cleared if an extension is written, and the connection *)
(* is unchanged.                                                             *)
(*                                                                           *)
(* As for s2n_extension_send, the statement covers only the cases where the  *)
(* extensions fit or the stuffer is not growable (bit 1 of fl clear); it     *)
(* takes the room of all the extensions of the list (s2n_els_room_gcc13_O2)  *)
(* as the bound. It assumes the invariants of a valid stuffer (read cursor   *)
(* <= write cursor <= high water mark <= size of the blob, a blob with NULL  *)
(* data having size 0), the table of the ids as s2n_extension_type_init      *)
(* makes it, and that the stack does not wrap around the end of the address  *)
(* space. It uses 80 bytes of stack for its frame and 336 more for its       *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_type_list_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The type with the IANA value iana, the minimum version minv and the       *)
(* should_send result b is sent for the actual protocol version av and the   *)
(* bitmap rcv of the requests received.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_els_sent_gcc13_O2 = new_definition
 `s2n_els_sent_gcc13_O2 (iana:int16) (minv:int16) (b:bool) (av:byte)
                        (rcv:num) <=>
    ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) /\
    ~(val av < val minv) /\ b`;;

(* ------------------------------------------------------------------------- *)
(* The extensions (type and data) of the types sent among the first i types  *)
(* of the list, in its order.                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_els_exts_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_els_exts_gcc13_O2 (iana:num->int16) (minv:num->int16) (b:num->bool)
                        (d:num->byte list) (av:byte) (rcv:num) 0 = [] /\
  s2n_els_exts_gcc13_O2 iana minv b d av rcv (SUC i) =
    APPEND (s2n_els_exts_gcc13_O2 iana minv b d av rcv i)
           (if s2n_els_sent_gcc13_O2 (iana i) (minv i) (b i) av rcv
            then [iana i,d i] else [])`;;

(* ------------------------------------------------------------------------- *)
(* The room that the extensions of the first i types can take.               *)
(* ------------------------------------------------------------------------- *)

let s2n_els_room_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_els_room_gcc13_O2 (d:num->byte list) 0 = 0 /\
  s2n_els_room_gcc13_O2 d (SUC i) =
    s2n_els_room_gcc13_O2 d i + 4 + LENGTH(d i)`;;

(* ------------------------------------------------------------------------- *)
(* The error of the call of s2n_extension_send for one type (as above, with  *)
(* the data d and the error err of its send callback) when the write cursor  *)
(* of the stuffer is w and the size of its blob bsize, or NONE if the call   *)
(* succeeds; the error of the first of the calls for the first i types that  *)
(* fails, when the write cursor is w at the first call (each call that       *)
(* succeeds advances it over the extension written), or NONE; and the code   *)
(* of an error.                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_els_call_error_gcc13_O2 = new_definition
 `s2n_els_call_error_gcc13_O2 (iana:int16) (minv:int16) (b:bool)
     (d:byte list) (err:num) (av:byte) (rcv:num) (bsize:num) (w:num) =
    if ~MEM iana s2n_supported_extensions_gcc13_O2
    then SOME S2N_ERR_UNRECOGNIZED_EXTENSION
    else if ~s2n_els_sent_gcc13_O2 iana minv b av rcv then NONE
    else if bsize < w + 4 then SOME S2N_ERR_STUFFER_IS_FULL
    else if bsize < w + 4 + LENGTH d then SOME err
    else if 2 EXP 16 <= LENGTH d then SOME S2N_ERR_SIZE_MISMATCH
    else NONE`;;

let s2n_els_error_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_els_error_gcc13_O2 (iana:num->int16) (minv:num->int16) (b:num->bool)
     (d:num->byte list) (err:num->num) (av:byte) (rcv:num) (bsize:num)
     (w:num) 0 = NONE /\
  s2n_els_error_gcc13_O2 iana minv b d err av rcv bsize w (SUC i) =
    if s2n_els_error_gcc13_O2 iana minv b d err av rcv bsize w i = NONE
    then s2n_els_call_error_gcc13_O2 (iana i) (minv i) (b i) (d i) (err i)
          av rcv bsize
          (w + LENGTH(tls_list tls_extension
                       (s2n_els_exts_gcc13_O2 iana minv b d av rcv i)))
    else s2n_els_error_gcc13_O2 iana minv b d err av rcv bsize w i`;;

let s2n_els_code_gcc13_O2 = define
 `s2n_els_code_gcc13_O2 (SOME(e:num)) = e`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "data_extension_lists");;
let () = ignore(layout "s2n_extension_type_list__count");;
let () = ignore(layout "s2n_extension_type__should_send");;

let S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn out n arr tys iana resp minv sendf shouldf b d err
   cc av rcv bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 416 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_contract_gcc13_O2 (shouldf j)
               256 pc tga mmf msf tlsb ea el ev conn cc (b j) /\
              s2n_extension_send_send_contract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev conn cc (d j) /\
              s2n_extension_send_send_error_contract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev conn cc (d j) (err j) /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0) /\ bit 0 (resp j)) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
          conn,s2n_connection_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 416),416;
                tlsb,libs2n_tls_size; conn,s2n_connection_size]) /\
     (~(out = word 0)
      ==> val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          (bdata = word 0 ==> val bsize = 0) /\
          (val bsize < val wc + 2 + s2n_els_room_gcc13_O2 d n
           ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; conn,s2n_connection_size;
            arr,8 * n] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 416),416; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; arr,8 * n] /\
          (!j. j < n
               ==> ALL (nonoverlapping (tys j,40))
                    [out,40; bdata,val bsize]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\ read X2 s = out /\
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
                               (word s2n_extension_type__send))) s =
                        sendf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__should_send))) s =
                        shouldf j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if ~(s2n_els_error_gcc13_O2 iana minv b d err av rcv
                           (val bsize) (val wc + 2) n = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_els_error_gcc13_O2 iana minv b d err av rcv
                          (val bsize) (val wc + 2) n))
                else if 2 EXP 16 <=
                        LENGTH(tls_list tls_extension
                                (s2n_els_exts_gcc13_O2 iana minv b d av rcv
                                  n)) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc
                   (word(LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana minv b d av rcv n)))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana minv b d av rcv n)))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if s2n_els_exts_gcc13_O2 iana minv b d av rcv n = []
                   then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_extensions
                     (s2n_els_exts_gcc13_O2 iana minv b d av rcv n)))) s =
                  tls_extensions
                   (s2n_els_exts_gcc13_O2 iana minv b d av rcv n) /\
                  read (memory :> bytes(conn,s2n_connection_size)) s = cc))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416)] ,,
           (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add out (word 28),9);
                            memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
