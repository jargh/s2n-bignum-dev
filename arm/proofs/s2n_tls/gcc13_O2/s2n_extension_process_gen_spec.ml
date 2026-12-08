(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_process(ext, conn, parsed) in the image, with the           *)
(* generalized contract of the recv callbacks (s2n_extension_recv_gen_       *)
(* spec.ml) in place of the narrow one of s2n_extension_process_spec.ml.     *)
(*                                                                           *)
(* The function does what the statement of s2n_extension_process_spec.ml     *)
(* says (it computes the internal id of the type, looks at the entry of that *)
(* id in the table of the parsed extensions, calls the if_missing callback   *)
(* for an extension that was not received, and for one that was received     *)
(* puts a stuffer over its data in its frame and calls s2n_extension_recv,   *)
(* then sets the processed flag of the entry), for pointers ext, conn,       *)
(* parsed and the callbacks that are not NULL (the NULL cases of that        *)
(* statement are those of s2n_extension_list_process, which tests parsed,    *)
(* and of the tables of types, whose pointers are not NULL).                 *)
(*                                                                           *)
(* The recv callback has the generalized contract: it may allocate, call     *)
(* AWS-LC and use 65536 bytes of stack, and its outcome is not a function of *)
(* the data: it succeeds leaving the bytes c' of the connection and the      *)
(* contents m' of AWS-LC's region that the relation R allows (R m c' m', for *)
(* the contents m at the call), or fails with an error code e and contents   *)
(* m' that E allows (E m e m'); R and E are the relations of the contract    *)
(* for the bytes cc of the connection at the call. The if_missing callbacks  *)
(* have the generalized contract of                                          *)
(* s2n_extension_is_missing_gcontract_spec.ml (they do not allocate; they    *)
(* may read a second region (xa,xl) and the data segment of the library),    *)
(* for the region (conn + wo,wl) of the connection that they may write,      *)
(* which lies outside the 9 bytes of the bitmaps of the extensions and       *)
(* outside the table of the parsed extensions; their results are mb, mw' and *)
(* merr for the bytes cc.                                                    *)
(*                                                                           *)
(* The outcomes are given by the relations s2n_epg_ok_gcc13_O2 and           *)
(* s2n_epg_err_gcc13_O2 below, which are those of s2n_elp_type_conn_gcc13_O2 *)
(* and s2n_elp_type_error_gcc13_O2 (s2n_extension_list_process_spec.ml)      *)
(* for relations instead of functions: the result is 0 and the bytes of the  *)
(* connection afterwards are some c1 with the ok relation (the bytes that    *)
(* the callback left with the bit of the id set in the bitmap, and, if the   *)
(* table of the parsed extensions is inside the connection (ins, at          *)
(* s2n_connection__client_hello__extensions), the processed flag of the      *)
(* entry), or the result is -1 and s2n_errno is some code with the err       *)
(* relation. The entry of the table has the flag set and the other memory    *)
(* that the callbacks may change is as the generalized contract says (the    *)
(* blocks of the caller keep their contents and stay live, AWS-LC's region   *)
(* keeps the value of the decoder ko).                                       *)
(*                                                                           *)
(* The table (the struct s2n_parsed_extensions_list of s2n_extension_list_   *)
(* parse_spec.ml, 704 bytes) and its data must be disjoint from what the     *)
(* callbacks may write: the table is the one inside the connection, which    *)
(* the callbacks leave as they find it, or lies outside it. The data of an   *)
(* extension are not NULL exactly if it was received, as the debug-only      *)
(* invariant of blobs says (a NULL data pointer has size 0), and they do not *)
(* reach the end of the address space. The statement uses 112 bytes of stack *)
(* for its frame and 65584 more for the call of s2n_extension_recv, and      *)
(* assumes that the stack does not contain the address 0 (the range word     *)
(* 0,4096 is among those disjoint from it).                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gen_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extension_process"; "s2n_extension_type__if_missing";
   "s2n_parsed_extension__processed"; "S2N_ERR_INVALID_PARSED_EXTENSIONS";
   "s2n_connection__client_hello__extensions";
   "s2n_connection__actual_protocol_version"];;

(* ------------------------------------------------------------------------- *)
(* The outcomes of s2n_extension_process for one extension type: the call    *)
(* succeeds, from the bytes c of the connection to the bytes c1, or fails    *)
(* with the error code e.                                                    *)
(*                                                                           *)
(* The type is described by its IANA value iana, response flag resp, minimum *)
(* version minv and its callbacks; the entry of its id in the table of the   *)
(* parsed extensions by the processed flag pproc, whether the data pointer   *)
(* is not NULL (recd) and whether the type of the entry is iana (tyok); the  *)
(* connection by the actual protocol version av and the bitmaps snt, rcv and *)
(* rsp (the requests sent, the requests received and the responses received) *)
(* at the call. The recv callback (not NULL) has the outcome relations R     *)
(* (the bytes of the connection that it may leave) and E (its error codes)   *)
(* of the generalized contract, for the bytes c; the if_missing callback     *)
(* (not NULL) is that of the generalized contract of                         *)
(* s2n_extension_is_missing_gcontract_spec.ml: it succeeds as mb says,       *)
(* writes the region (conn + wo,wl) with mw' and fails with merr.            *)
(*                                                                           *)
(* The bytes of the connection after a success include the processed flag    *)
(* of the entry when the table is inside the connection (ins): the byte at   *)
(* s2n_connection__client_hello__extensions + 32 * id + 28.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_epg_flag_gcc13_O2 = new_definition
 `s2n_epg_flag_gcc13_O2 (ins:bool) (iana:int16) (pproc:byte) (c:num) =
    if ins
    then s2n_elp_put_gcc13_O2 c
          (s2n_connection__client_hello__extensions +
           32 * s2n_extension_id_gcc13_O2 iana + 28) 1
          (val(word_or pproc (word 1)))
    else c`;;

let s2n_epg_bitmap_offset_gcc13_O2 = new_definition
 `s2n_epg_bitmap_offset_gcc13_O2 (resp:byte) =
    if bit 0 resp then s2n_connection__extension_responses_received
    else s2n_connection__extension_requests_received`;;

let s2n_epg_ok_gcc13_O2 = new_definition
 `s2n_epg_ok_gcc13_O2 (ins:bool) (iana:int16) (resp:byte) (minv:int16)
    (av:byte) (snt:num) (rcv:num) (rsp:num) (pproc:byte) (wo:num) (wl:num)
    (mw':num) (mb:bool) (R:num->num->num->bool) (recd:bool) (tyok:bool)
    (m:num) (m':num) (c:num) (c1:num) <=>
    MEM iana s2n_supported_extensions_gcc13_O2 /\
    (if bit 0 pproc then c1 = c /\ m' = m
     else if ~recd
     then (if bit 0 resp /\
              ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
              val av < val minv
           then c1 = s2n_epg_flag_gcc13_O2 ins iana pproc c /\ m' = m
           else mb /\
                c1 = s2n_epg_flag_gcc13_O2 ins iana pproc
                      (s2n_elp_put_gcc13_O2 c wo wl mw') /\ m' = m)
     else tyok /\ ~(bit 0 resp /\
                    ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana)) /\
          (if val av < val minv
           then c1 = s2n_epg_flag_gcc13_O2 ins iana pproc c /\ m' = m
           else ?c'. R m c' m' /\ s2n_erg_same_gcc13_O2 c c' /\
                     c1 = s2n_epg_flag_gcc13_O2 ins iana pproc
                           (s2n_elp_put_gcc13_O2 c'
                             (s2n_epg_bitmap_offset_gcc13_O2 resp) 3
                             (s2n_extension_send_mark_gcc13_O2
                               (if bit 0 resp then rsp else rcv)
                               (s2n_extension_id_gcc13_O2 iana)))))`;;

let s2n_epg_err_gcc13_O2 = new_definition
 `s2n_epg_err_gcc13_O2 (iana:int16) (resp:byte) (minv:int16) (av:byte)
    (snt:num) (pproc:byte) (merr:num) (mb:bool)
    (E:num->num->num->bool) (recd:bool) (tyok:bool) (m:num) (m':num)
    (e:num) <=>
    if ~MEM iana s2n_supported_extensions_gcc13_O2
    then e = S2N_ERR_UNRECOGNIZED_EXTENSION /\ m' = m
    else ~(bit 0 pproc) /\
         (if ~recd
          then ~(bit 0 resp /\
                 ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                 val av < val minv) /\ ~mb /\ e = merr /\ m' = m
          else if ~tyok then e = S2N_ERR_INVALID_PARSED_EXTENSIONS /\ m' = m
          else if bit 0 resp /\
                  ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana)
          then e = S2N_ERR_UNSUPPORTED_EXTENSION /\ m' = m
          else ~(val av < val minv) /\ E m e m')`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_type__if_missing");;
let () = ignore(layout "s2n_parsed_extension__processed");;
let () = ignore(layout "S2N_ERR_INVALID_PARSED_EXTENSIONS");;

let S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn parsed ins iana resp minv recvf mfn cc av snt rcv rsp wo wl
   pdata psize ptype pproc d (R:num->num->num->bool)
   (E:num->num->num->bool) mb mw' merr
   h blocks cont mka pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(pdata = word 0)
      ==> s2n_extension_recv_recv_gcontract_gcc13_O2 recvf 65536 pc tga mmf
           msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live
           conn cc d R E) /\
     (pdata = word 0
      ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 mfn 256 pc
           tga mmf msf tlsb ea el ev xa xl xv dv conn cc
           (word_add conn (word wo)) wl (s2n_elp_bytes_gcc13_O2 cc wo wl) mb
           mw' merr) /\
     wo + wl <= s2n_connection_size /\
     (wo + wl <= 80 \/ 89 <= wo) /\ (wo + wl <= 2808 \/ 3512 <= wo) /\
     (if ins then parsed = word_add conn
                    (word s2n_connection__client_hello__extensions)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     ~(parsed = word 0) /\ ~(ext = word 0) /\ ~(recvf = word 0) /\
     ~(mfn = word 0) /\ ~(conn = word 0) /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (pdata = word 0 ==> psize = word 0) /\
     val pdata + val psize < 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65696),65696;
       ext,40; conn,s2n_connection_size;
       word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32;
       pdata,val psize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32;
       pdata,val psize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size;
       word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32;
       pdata,val psize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size;
       word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32;
       pdata,val psize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; pdata,val psize] /\
     ALL (nonoverlapping (word_add parsed
                           (word(32 * s2n_extension_id_gcc13_O2 iana)),32))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; pdata,val psize;
       conn,80; word_add conn (word 83),2725;
       word_add conn (word 3512),768] /\
     ALL (nonoverlapping (pdata,val psize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = parsed /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__recv))) s = recvf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__if_missing))) s = mfn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_responses_received),3))
                    s = rsp /\
               read (memory :> bytes64
                      (word_add parsed
                        (word(32 * s2n_extension_id_gcc13_O2 iana)))) s =
               pdata /\
               read (memory :> bytes32
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 8))) s = psize /\
               read (memory :> bytes16
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 24))) s = ptype /\
               read (memory :> bytes8
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 28))) s = pproc /\
               read (memory :> bytelist(pdata,val psize)) s = d /\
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
               read (memory :> bytes(ka,kl)) s = mka /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko mka /\
                     (read X0 s = word 0 /\
                      read (memory :> bytes8
                             (word_add (word_add parsed
                                (word(32 * s2n_extension_id_gcc13_O2 iana)))
                               (word 28))) s = word_or pproc (word 1) /\
                      (?c1. s2n_epg_ok_gcc13_O2 ins iana resp minv av snt rcv
                             rsp pproc wo wl mw' mb R (~(pdata = word 0))
                             (ptype = iana) mka m' cc c1 /\
                            read (memory :> bytes(conn,s2n_connection_size))
                                 s = c1) \/
                      read X0 s = word 0xffffffff /\
                      (?e. read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                           word e /\
                           s2n_epg_err_gcc13_O2 iana resp minv av snt pproc
                            merr mb E (~(pdata = word 0)) (ptype = iana)
                            mka m' e))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(conn,80);
                      memory :> bytes(word_add conn (word 83),2725);
                      memory :> bytes(word_add conn (word 3512),768);
                      memory :> bytes(word_add (word_add parsed
                        (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 28),1);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
