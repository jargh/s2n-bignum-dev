(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_process(list_type, conn, parsed) in the image          *)
(* processes the extensions received in the table at parsed (the struct      *)
(* s2n_parsed_extensions_list of s2n_extension_list_parse_spec.ml, whose 704 *)
(* bytes are pt) with the extension types of the list list_type (the 32-bit  *)
(* s2n_extension_list_id in w0), for the struct s2n_connection at conn       *)
(* (whose bytes are cc). If parsed is NULL the error S2N_ERR_NULL is         *)
(* reported and the result is -1. Otherwise it gets the address of the entry *)
(* list_type of the table data_extension_lists with                          *)
(* s2n_extension_type_list_get (the entry, a struct s2n_extension_type_list  *)
(* of s2n_extension_type_list_get_spec.ml, has a pointer to an array of the  *)
(* pointers to the extension types of the list and their number n, a byte),  *)
(* which fails with S2N_ERR_SAFETY if list_type is not below 10, and calls   *)
(* s2n_extension_process(type, conn, parsed) (s2n_extension_process_spec.ml) *)
(* for the types of the array in order, reloading the number of types from   *)
(* the entry at each iteration. The result is 0, or -1 as soon as a call     *)
(* fails (the error is the callee's).                                        *)
(*                                                                           *)
(* The array is at arr, the type j < n at tys j (not NULL), with the IANA    *)
(* value iana j, the response flag resp j, the minimum version minv j and    *)
(* the callbacks recvf j and mfn j (recv and if_missing). These are constant *)
(* data (in the writable data of the library, set by the loader's            *)
(* relocations, see gcc13_O2/relocs.ml), given as preconditions of the       *)
(* state, as are the pointer arr and the count n in the entry of the list.   *)
(*                                                                           *)
(* The table is either disjoint from the connection (ins false), as the      *)
(* tables that s2n_extension_list_recv puts on its stack are, or the table   *)
(* of the extensions of the ClientHello inside the connection, at            *)
(* s2n_connection__client_hello__extensions (ins true).                      *)
(*                                                                           *)
(* Each call can change the connection, and the callbacks of the later types *)
(* can depend on that (e.g. on the actual protocol version that one of them  *)
(* sets, which s2n_extension_recv also compares with the minimum versions).  *)
(* So the statement threads the bytes of the connection through the calls:   *)
(* the callbacks of the type i have the contracts of                         *)
(* s2n_extension_recv_spec.ml and s2n_extension_is_missing_spec.ml for the   *)
(* bytes of the connection that the first i calls leave when they succeed    *)
(* (s2n_elp_conn_gcc13_O2 below) and for a region (conn + wo i,wl i) of the  *)
(* connection that they may write, which does not overlap the bitmaps of the *)
(* extensions, nor the table if ins (its contents are then the bytes of the  *)
(* connection there); the data d i are those of the entry of the type in the *)
(* table, and b i, cw' i, err i (recv) and mb i, mw' i, merr i (if_missing)  *)
(* are the results of the callbacks for that state of the connection. The    *)
(* contracts are needed only for the supported types that are reached (all   *)
(* the calls before them succeed). The table is threaded likewise            *)
(* (s2n_elp_table_gcc13_O2: each call that succeeds sets the processed flag  *)
(* of the entry of its id; the other bytes of the table do not change). If   *)
(* ins, the bytes of the connection include those of the table, with the     *)
(* processed flags that the earlier calls set (s2n_elp_with_table_gcc13_O2). *)
(*                                                                           *)
(* The call for one type (s2n_elp_call_error_gcc13_O2 and                    *)
(* s2n_elp_call_conn_gcc13_O2, for the bytes c of the connection and t of    *)
(* the table, from s2n_elp_type_error_gcc13_O2 and                           *)
(* s2n_elp_type_conn_gcc13_O2 of the state of the entry) is that of          *)
(* s2n_extension_process_spec.ml: an unsupported type fails                  *)
(* (S2N_ERR_UNRECOGNIZED_EXTENSION); an entry processed already is skipped;  *)
(* for an extension not received (NULL data) the if_missing callback (NULL:  *)
(* S2N_ERR_NULL) is called unless the type is a response whose request was   *)
(* not sent or the protocol version is below its minimum, and its failure is *)
(* the error merr, its success writes mw' to the region; for an extension    *)
(* received, an entry of another type fails                                  *)
(* (S2N_ERR_INVALID_PARSED_EXTENSIONS), as do a NULL recv callback           *)
(* (S2N_ERR_NULL) and a response whose request was not sent                  *)
(* (S2N_ERR_UNSUPPORTED_EXTENSION); a version below the minimum skips the    *)
(* recv callback, whose failure is the error err and whose success writes    *)
(* cw' to the region and sets the bit of the id in the bitmap of the         *)
(* responses received (for a response) or of the requests received.          *)
(*                                                                           *)
(* The result: -1 with S2N_ERR_NULL for a NULL parsed, with S2N_ERR_SAFETY   *)
(* if list_type is not below 10, and with the error of the first call that   *)
(* fails (s2n_elp_error_gcc13_O2); otherwise 0, with the bytes of the        *)
(* connection and of the table after the n calls. On an error the connection *)
(* and the table may have changed.                                           *)
(*                                                                           *)
(* The statement covers callbacks that write only a region of the connection *)
(* (not, e.g., a separate struct). It assumes that the connection (not NULL) *)
(* and the table do not wrap around the end of the address space, that the   *)
(* data of the entries of the types are disjoint from what the calls write   *)
(* (with size 0 for NULL data, as the debug-only invariant of blobs says),   *)
(* and the table of the ids as s2n_extension_type_init makes it. It uses 64  *)
(* bytes of stack for its frame and 672 more for its callees, and assumes    *)
(* that the stack does not contain the address 0 (the range word 0,1 among   *)
(* those disjoint from it), as the contract of the recv callbacks does.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_type_list_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: the l bytes of x from the byte k, and x   *)
(* with those bytes replaced by the l bytes of v.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_elp_bytes_gcc13_O2 = new_definition
 `s2n_elp_bytes_gcc13_O2 (x:num) (k:num) (l:num) =
    (x DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`;;

let s2n_elp_put_gcc13_O2 = new_definition
 `s2n_elp_put_gcc13_O2 (x:num) (k:num) (l:num) (v:num) =
    x MOD 2 EXP (8 * k) + 2 EXP (8 * k) * (v MOD 2 EXP (8 * l)) +
    2 EXP (8 * (k + l)) * (x DIV 2 EXP (8 * (k + l)))`;;

(* ------------------------------------------------------------------------- *)
(* The fields of the entry e (32 bytes from 32 * e) of the table whose bytes *)
(* are t: the data pointer and the size of its blob, its type and its byte   *)
(* with the processed flag (bit 0); the table with that flag set; and the    *)
(* actual protocol version in the bytes c of the connection.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_elp_pdata_gcc13_O2 = new_definition
 `s2n_elp_pdata_gcc13_O2 (t:num) (e:num) =
    (word(s2n_elp_bytes_gcc13_O2 t (32 * e) 8):int64)`;;

let s2n_elp_psize_gcc13_O2 = new_definition
 `s2n_elp_psize_gcc13_O2 (t:num) (e:num) =
    (word(s2n_elp_bytes_gcc13_O2 t (32 * e + 8) 4):int32)`;;

let s2n_elp_ptype_gcc13_O2 = new_definition
 `s2n_elp_ptype_gcc13_O2 (t:num) (e:num) =
    (word(s2n_elp_bytes_gcc13_O2 t (32 * e + 24) 2):int16)`;;

let s2n_elp_pproc_gcc13_O2 = new_definition
 `s2n_elp_pproc_gcc13_O2 (t:num) (e:num) =
    (word(s2n_elp_bytes_gcc13_O2 t (32 * e + 28) 1):byte)`;;

let s2n_elp_mark_gcc13_O2 = new_definition
 `s2n_elp_mark_gcc13_O2 (t:num) (e:num) =
    s2n_elp_put_gcc13_O2 t (32 * e + 28) 1
     (val(word_or (s2n_elp_pproc_gcc13_O2 t e) (word 1)))`;;

let s2n_elp_av_gcc13_O2 = new_definition
 `s2n_elp_av_gcc13_O2 (c:num) =
    (word(s2n_elp_bytes_gcc13_O2 c
           s2n_connection__actual_protocol_version 1):byte)`;;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_process for the type with the IANA value iana,  *)
(* the response flag resp, the minimum version minv and the callbacks recvf  *)
(* and mfn, with the bytes c of the connection: its error (NONE if it        *)
(* succeeds), and the bytes of the connection after it succeeds, for the     *)
(* region (conn + wo,wl) and the results of the callbacks (b, cw', err for   *)
(* recv, mb, mw', merr for if_missing), given whether the entry of the type  *)
(* is processed already (proc), whether its extension was received (recd,    *)
(* its data pointer is not NULL) and whether the type of the entry is iana   *)
(* (tyok); then the same for the entry in the table whose bytes are t.       *)
(* ------------------------------------------------------------------------- *)

let s2n_elp_type_error_gcc13_O2 = new_definition
 `s2n_elp_type_error_gcc13_O2 (iana:int16) (resp:byte) (minv:int16)
     (recvf:int64) (mfn:int64) (b:bool) (err:num) (mb:bool) (merr:num)
     (proc:bool) (recd:bool) (tyok:bool) (c:num) =
    if ~MEM iana s2n_supported_extensions_gcc13_O2
    then SOME S2N_ERR_UNRECOGNIZED_EXTENSION
    else if proc then NONE
    else if ~recd
    then (if mfn = word 0 then SOME S2N_ERR_NULL
          else if bit 0 resp /\
                  ~ODD(s2n_elp_bytes_gcc13_O2 c
                        s2n_connection__extension_requests_sent 3 DIV
                       2 EXP s2n_extension_id_gcc13_O2 iana) \/
                  val(s2n_elp_av_gcc13_O2 c) < val minv \/ mb
          then NONE else SOME merr)
    else if ~tyok then SOME S2N_ERR_INVALID_PARSED_EXTENSIONS
    else if recvf = word 0 then SOME S2N_ERR_NULL
    else if bit 0 resp /\
            ~ODD(s2n_elp_bytes_gcc13_O2 c
                  s2n_connection__extension_requests_sent 3 DIV
                 2 EXP s2n_extension_id_gcc13_O2 iana)
    then SOME S2N_ERR_UNSUPPORTED_EXTENSION
    else if val(s2n_elp_av_gcc13_O2 c) < val minv \/ b then NONE
    else SOME err`;;

let s2n_elp_type_conn_gcc13_O2 = new_definition
 `s2n_elp_type_conn_gcc13_O2 (iana:int16) (resp:byte) (minv:int16)
     (wo:num) (wl:num) (cw':num) (mw':num) (proc:bool) (recd:bool)
     (c:num) =
    if proc then c
    else if ~recd
    then (if bit 0 resp /\
             ~ODD(s2n_elp_bytes_gcc13_O2 c
                   s2n_connection__extension_requests_sent 3 DIV
                  2 EXP s2n_extension_id_gcc13_O2 iana) \/
             val(s2n_elp_av_gcc13_O2 c) < val minv
          then c else s2n_elp_put_gcc13_O2 c wo wl mw')
    else if val(s2n_elp_av_gcc13_O2 c) < val minv then c
    else s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl cw')
            s2n_connection__extension_requests_received 3
            (if bit 0 resp
             then s2n_elp_bytes_gcc13_O2 c
                   s2n_connection__extension_requests_received 3
             else s2n_extension_send_mark_gcc13_O2
                   (s2n_elp_bytes_gcc13_O2 c
                     s2n_connection__extension_requests_received 3)
                   (s2n_extension_id_gcc13_O2 iana)))
          s2n_connection__extension_responses_received 3
          (if bit 0 resp
           then s2n_extension_send_mark_gcc13_O2
                 (s2n_elp_bytes_gcc13_O2 c
                   s2n_connection__extension_responses_received 3)
                 (s2n_extension_id_gcc13_O2 iana)
           else s2n_elp_bytes_gcc13_O2 c
                 s2n_connection__extension_responses_received 3)`;;

let s2n_elp_call_error_gcc13_O2 = new_definition
 `s2n_elp_call_error_gcc13_O2 (iana:int16) (resp:byte) (minv:int16)
     (recvf:int64) (mfn:int64) (b:bool) (err:num) (mb:bool) (merr:num)
     (c:num) (t:num) =
    s2n_elp_type_error_gcc13_O2 iana resp minv recvf mfn b err mb merr
     (bit 0 (s2n_elp_pproc_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)))
     (~(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0))
     (s2n_elp_ptype_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = iana) c`;;

let s2n_elp_call_conn_gcc13_O2 = new_definition
 `s2n_elp_call_conn_gcc13_O2 (iana:int16) (resp:byte) (minv:int16)
     (wo:num) (wl:num) (cw':num) (mw':num) (c:num) (t:num) =
    s2n_elp_type_conn_gcc13_O2 iana resp minv wo wl cw' mw'
     (bit 0 (s2n_elp_pproc_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)))
     (~(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0))
     c`;;

(* The bytes c of the connection with the bytes t of the table in it (at     *)
(* s2n_connection__client_hello__extensions) if ins, for a table inside the  *)
(* connection                                                                *)

let s2n_elp_with_table_gcc13_O2 = new_definition
 `s2n_elp_with_table_gcc13_O2 (ins:bool) (c:num) (t:num) =
    if ins
    then s2n_elp_put_gcc13_O2 c s2n_connection__client_hello__extensions
          s2n_parsed_extensions_list_size t
    else c`;;

(* ------------------------------------------------------------------------- *)
(* The list: the bytes of the table after the first i calls (each sets the   *)
(* processed flag of the entry of its id when it succeeds), those of the     *)
(* connection after the first i calls when they succeed (from cc; with the   *)
(* table in it if ins), the error of the first of the first i calls that     *)
(* fails (or NONE), and the code of an error.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_elp_table_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elp_table_gcc13_O2 (iana:num->int16) (pt:num) 0 = pt /\
  s2n_elp_table_gcc13_O2 iana pt (SUC i) =
    s2n_elp_mark_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
     (s2n_extension_id_gcc13_O2 (iana i))`;;

let s2n_elp_conn_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elp_conn_gcc13_O2 (ins:bool) (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (wo:num->num) (wl:num->num) (cw':num->num)
     (mw':num->num) (cc:num) (pt:num) 0 = cc /\
  s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt (SUC i) =
    s2n_elp_with_table_gcc13_O2 ins
     (s2n_elp_call_conn_gcc13_O2 (iana i) (resp i) (minv i) (wo i) (wl i)
       (cw' i) (mw' i)
       (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt i)
       (s2n_elp_table_gcc13_O2 iana pt i))
     (s2n_elp_table_gcc13_O2 iana pt (SUC i))`;;

let s2n_elp_error_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elp_error_gcc13_O2 (ins:bool) (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (recvf:num->int64) (mfn:num->int64) (wo:num->num)
     (wl:num->num) (b:num->bool) (cw':num->num) (err:num->num)
     (mb:num->bool) (mw':num->num) (merr:num->num) (cc:num) (pt:num) 0 =
    NONE /\
  s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb mw'
     merr cc pt (SUC i) =
    if s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
        mw' merr cc pt i = NONE
    then s2n_elp_call_error_gcc13_O2 (iana i) (resp i) (minv i) (recvf i)
          (mfn i) (b i) (err i) (mb i) (merr i)
          (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt i)
          (s2n_elp_table_gcc13_O2 iana pt i)
    else s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err
          mb mw' merr cc pt i`;;

let s2n_elp_code_gcc13_O2 = define
 `s2n_elp_code_gcc13_O2 (SOME(e:num)) = e`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_list_process");;
let () = ignore(layout "data_extension_lists");;
let () = ignore(layout "s2n_extension_type_list__count");;
let () = ignore(layout "s2n_parsed_extensions_list_size");;
let () = ignore(layout "s2n_connection__extension_responses_received");;
let () = ignore(layout "s2n_connection__client_hello__extensions");;

let S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn parsed ins n arr tys iana resp minv recvf mfn wo wl d
   b cw' err mb mw' merr cc pt pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
          s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err
           mb mw' merr cc pt i = NONE
          ==> (~(recvf i = word 0)
               ==> s2n_extension_recv_recv_contract_gcc13_O2 (recvf i) 512 pc
                    tga mmf msf tlsb ea el ev conn
                    (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                      pt i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                        cc pt i)
                      (wo i) (wl i))
                    (d i) (b i) (cw' i) (err i)) /\
              (~(mfn i = word 0)
               ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                    (mfn i) 256 pc tga mmf msf tlsb ea el ev conn
                    (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                      pt i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                        cc pt i)
                      (wo i) (wl i))
                    (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 736),736))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          ea,el] /\
     (~(parsed = word 0)
      ==> val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
          (if ins
           then parsed =
                word_add conn (word s2n_connection__client_hello__extensions)
           else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
                 (conn,s2n_connection_size)) /\
          ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
            ea,el] /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
            conn,s2n_connection_size;
            parsed,s2n_parsed_extensions_list_size] /\
          (!j. j < n
               ==> ~(tys j = word 0) /\
                   ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 736),736;
                     tlsb,libs2n_tls_size; conn,s2n_connection_size;
                     parsed,s2n_parsed_extensions_list_size] /\
                   wo j + wl j <= s2n_connection_size /\
                   (wo j + wl j <= s2n_connection__extension_requests_sent \/
                    s2n_connection__extension_requests_sent + 9 <= wo j) /\
                   (ins
                    ==> wo j + wl j <=
                        s2n_connection__client_hello__extensions \/
                        s2n_connection__client_hello__extensions +
                        s2n_parsed_extensions_list_size <= wo j) /\
                   (MEM (iana j) s2n_supported_extensions_gcc13_O2
                    ==> (s2n_elp_pdata_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j)) = word 0
                         ==> val(s2n_elp_psize_gcc13_O2 pt
                                  (s2n_extension_id_gcc13_O2(iana j))) =
                             0) /\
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
                          word_sub stackpointer (word 736),736;
                          tlsb,libs2n_tls_size; ea,el;
                          conn,s2n_connection_size;
                          parsed,s2n_parsed_extensions_list_size])))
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
                        (MEM (iana j) s2n_supported_extensions_gcc13_O2
                         ==> read (memory :> bytelist
                                (s2n_elp_pdata_gcc13_O2 pt
                                  (s2n_extension_id_gcc13_O2(iana j)),
                                 val(s2n_elp_psize_gcc13_O2 pt
                                      (s2n_extension_id_gcc13_O2(iana j)))))
                                  s =
                             d j)) /\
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if parsed = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if ~(s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn
                           wo wl b cw' err mb mw' merr cc pt n = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_elp_code_gcc13_O2
                        (s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn
                          wo wl b cw' err mb mw' merr cc pt n))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(conn,s2n_connection_size)) s =
                  s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt
                   n /\
                  read (memory :> bytes(parsed,
                                        s2n_parsed_extensions_list_size)) s =
                  s2n_elp_table_gcc13_O2 iana pt n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 736),736)] ,,
           (if parsed = word 0 \/
               S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(conn,s2n_connection_size);
                   memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
