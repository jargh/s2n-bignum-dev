(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_apply_error_blinding(guard) in the image: the error        *)
(* blinding of a connection after an error. guard is the address of a        *)
(* 64-bit variable that holds a pointer conn to a struct s2n_connection (the *)
(* variable that the record-reading functions clean up on exit: it holds     *)
(* NULL unless the function stopped on an error that must be blinded). The   *)
(* function does the following, in this order.                               *)
(*                                                                           *)
(*  - A NULL guard: the error S2N_ERR_NULL is reported (s2n_errno and the    *)
(*    debug information are set and s2n_calculate_stacktrace is called) and  *)
(*    the result is -1.                                                      *)
(*  - A guard that holds NULL: the result is 0 and nothing else happens.     *)
(*  - It reads s2n_errno, the 32-bit error code e of the thread: if its type *)
(*    (e shifted right arithmetically by 26 bits, s2n_error_get_type) is     *)
(*    S2N_ERR_T_OK (0) or S2N_ERR_T_BLOCKED (3) the result is 0 and nothing  *)
(*    else happens (s2n_blinding_ignored_gcc13_O2 below).                    *)
(*  - Otherwise the stuffer in of the connection (at s2n_connection__in) is  *)
(*    wiped (s2n_stuffer_wipe: its high water mark hwm bytes of data at     *)
(*    idata become 0x77, its cursors and high water mark 0, its tainted flag *)
(*    clear); if that fails, which it does for a NULL data pointer with a    *)
(*    nonzero hwm (S2N_ERR_NULL), the result is -1.                          *)
(*  - If e is one of S2N_ERR_CLOSED, S2N_ERR_MISSING_CLIENT_CERT,            *)
(*    S2N_ERR_CIPHER_NOT_SUPPORTED, S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED,    *)
(*    S2N_ERR_CANCELLED or S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK            *)
(*    (s2n_blinding_closes_gcc13_O2 below), the atomic flags read_closed and *)
(*    write_closed of the connection (the 32-bit words at s2n_connection__   *)
(*    read_closed and s2n_connection__write_closed) are set to 1 and the     *)
(*    result is 0.                                                           *)
(*  - For any other error, which is blinded, the two flags are set, then     *)
(*    s2n_connection_calculate_blinding(conn, &min, &max) gives the bounds   *)
(*    of the delay in nanoseconds from the configuration of the connection   *)
(*    (the pointer cfg at s2n_connection__config: -1 if it fails, i.e. for a *)
(*    NULL configuration, S2N_ERR_NULL); if max is 0 the result is 0 (no    *)
(*    delay); otherwise s2n_public_random(max - min, &r) draws r below       *)
(*    max - min (-1 if it fails), the delay min + r is stored at the 64-bit  *)
(*    field s2n_connection__delay, and s2n_timer_start(cfg, &write_timer)    *)
(*    starts the timer s2n_connection__write_timer with the monotonic clock  *)
(*    of the configuration (-1 and S2N_ERR_CANCELLED if its callback fails). *)
(*    If the 32-bit field s2n_connection__blinding of the connection is not  *)
(*    0 the result is 0 (the function does not sleep);                       *)
(*    otherwise the function sleeps for the delay, as the seconds (delay     *)
(*    DIV 10^9) and the nanoseconds (delay MOD 10^9) of a timespec on its    *)
(*    stack, by nanosleep (repeated until it returns 0), and the result is   *)
(*    0.                                                                     *)
(*                                                                           *)
(* The statement gives the connection's fields that the code reads at the    *)
(* start as ghosts (the error e, the data pointer idata, the high water mark *)
(* hwm and the flags byte ifl of the stuffer in, the pointer cfg to the      *)
(* configuration, the field bl, and, for a configuration that is not NULL,   *)
(* its first word cfw, its max_blinding field mbd and its monotonic clock    *)
(* callback clk with context ctx), and is relative to the contracts of the   *)
(* functions outside the image that the code calls (tls_get_addr_contract,   *)
(* memset_contract, the clock callback s2n_timer_clock_contract_gcc13_O2     *)
(* with its own region (fr,frl) and the slot of the GOT of clock_gettime     *)
(* (cgf: the contract has it as a fact of its precondition, and so does the  *)
(* statement), nanosleep_contract with the 4016 bytes of stack that it may   *)
(* use, and rand_public_bytes_contract with 3904 bytes)                      *)
(* and to the contract s2n_public_random_contract_gcc13_O2 of the function   *)
(* s2n_public_random of the image, which has no proof (see s2n_connection_   *)
(* apply_error_blinding_callees_spec.ml; it has the contract of the          *)
(* generator inside, which the statement gives too). That contract cannot be *)
(* discharged: the rejection loop of s2n_public_random ends only if the      *)
(* generator does not return rejected numbers for ever, which the contract   *)
(* of the generator does not say. A final claim that rests on this theorem   *)
(* (through s2n_blinding_contract_gcc13_O2 below) therefore needs the        *)
(* hypothesis that the generator does not return rejected numbers for ever.  *)
(* All the regions that the function writes are in its frame, and the others *)
(* keep their contents: of the connection, only the 13 bytes of the stuffer  *)
(* in from its read cursor, the two flags (8 bytes), the delay (8 bytes) and *)
(* the timer (8 bytes) change, so the configuration pointer and the length   *)
(* of the session id, for example, are kept. The function uses 80 bytes of   *)
(* stack for its frame and, below it, at most 4016 bytes for its callees     *)
(* (4096 in all).                                                            *)
(*                                                                           *)
(* s2n_blinding_contract_gcc13_O2, defined after the theorem, is the         *)
(* corrected contract of the function for the callers that call it with a    *)
(* guard that holds a connection, as the theorem with its parameters and     *)
(* ghosts: it has the shape of s2n_read_full_record_spec.ml's s2n_read_full_ *)
(* record_blinding_contract_gcc13_O2 (the function f, the connection conn,   *)
(* the contracts of the library functions, the stack, and a quantified guard *)
(* and stack pointer), which is not met because it fixes nothing of the      *)
(* connection and nothing of the environment of the function (the GOT slots  *)
(* and contracts of nanosleep and of the random generator, the               *)
(* configuration with its clock callback), and its frame is the whole        *)
(* connection. Here they are parameters (nsf, rpf, cfg, clk, ctx, fr, frl,   *)
(* ka, kl, ko), and the fields that the code reads are ghosts that a caller  *)
(* instantiates with their values at the call (as it does idata and isize    *)
(* of the old contract). The region that the wipe of in may change is        *)
(* (idata, hwm bytes): a caller has to show that it is inside the region     *)
(* that its own frame declares, which needs hwm <= the size of the blob of   *)
(* in (the invariant of stuffers, which the release build does not check).   *)
(* Its antecedents include the contract s2n_public_random_contract_gcc13_O2, *)
(* as the theorem's do (its users have it as a hypothesis, and with it the   *)
(* hypothesis on the generator that it needs).                               *)
(* s2n_contracts_discharged_blinding.ml proves that the code meets it.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_callees_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_apply_error_blinding"; "s2n_connection_size";
   "s2n_connection__in"; "s2n_connection__in__high_water_mark";
   "s2n_connection__in__alloced"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__config";
   "s2n_connection__blinding"; "s2n_connection__write_timer";
   "s2n_connection__delay"; "s2n_connection__read_closed";
   "s2n_connection__write_closed"; "s2n_config_size";
   "s2n_config__max_blinding"; "s2n_config__monotonic_clock";
   "s2n_config__monotonic_clock_ctx"; "got_tls_get_addr"; "got_memset";
   "got_nanosleep"; "got_RAND_public_bytes"; "got_clock_gettime";
   "data_s_s2n_stack_traces_enabled"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"; "S2N_ERR_CANCELLED"; "S2N_ERR_CLOSED";
   "S2N_ERR_MISSING_CLIENT_CERT"; "S2N_ERR_CIPHER_NOT_SUPPORTED";
   "S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED";
   "S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK"; "S2N_ERR_T_OK";
   "S2N_ERR_T_BLOCKED"];;

(* ------------------------------------------------------------------------- *)
(* The errors that the function ignores (their type, the error code shifted  *)
(* right arithmetically by 26 bits, is S2N_ERR_T_OK or S2N_ERR_T_BLOCKED),   *)
(* and those after which it closes the connection without a delay.           *)
(* ------------------------------------------------------------------------- *)

let s2n_blinding_ignored_gcc13_O2 = new_definition
 `s2n_blinding_ignored_gcc13_O2 (e:int32) <=>
    word_ishr e 26 = word S2N_ERR_T_OK \/
    word_ishr e 26 = word S2N_ERR_T_BLOCKED`;;

let s2n_blinding_closes_gcc13_O2 = new_definition
 `s2n_blinding_closes_gcc13_O2 (e:int32) <=>
    e = word S2N_ERR_CLOSED \/ e = word S2N_ERR_MISSING_CLIENT_CERT \/
    e = word S2N_ERR_CIPHER_NOT_SUPPORTED \/
    e = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED \/
    e = word S2N_ERR_CANCELLED \/
    e = word S2N_ERR_CONFIG_NULL_BEFORE_CH_CALLBACK`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
 `!guard conn pc returnaddress stackpointer tga msf nsf rpf tlsb ea el ev e
   idata hwm ifl cfg cfw mbd clk ctx bl fr frl ka kl (ko:num->K) m cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl ctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl ko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl ko tlsb ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
          4096] /\
     (~(guard = word 0)
      ==> ALL (nonoverlapping (guard,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word 4096),4096; ka,kl]) /\
     (~(guard = word 0) /\ ~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; fr,frl; ka,kl] /\
          ALL (nonoverlapping (fr,frl))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; ka,kl]) /\
     (~(guard = word 0) /\ ~(conn = word 0) /\ ~(idata = word 0)
      ==> ALL (nonoverlapping (idata,val hwm))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; fr,frl; ka,kl; conn,s2n_connection_size]) /\
     (~(guard = word 0) /\ ~(conn = word 0) /\ ~(cfg = word 0)
      ==> val cfg + s2n_config_size <= 2 EXP 64 /\
          ALL (nonoverlapping (cfg,s2n_config_size))
           [tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),4096;
            guard,8; fr,frl; ka,kl; conn,s2n_connection_size] /\
          (~(idata = word 0)
           ==> nonoverlapping (cfg,s2n_config_size) (idata,val hwm)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_connection_apply_error_blinding) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = e /\
               (~(guard = word 0)
                ==> read (memory :> bytes64 guard) s = conn) /\
               (~(guard = word 0) /\ ~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__in))) s = idata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__high_water_mark))) s =
                    hwm /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__in__alloced))) s = ifl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__blinding))) s = bl) /\
               (~(guard = word 0) /\ ~(conn = word 0) /\ ~(cfg = word 0)
                ==> read (memory :> bytes32 cfg) s = cfw /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__max_blinding))) s = mbd /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock))) s = clk /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock_ctx))) s = ctx) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_nanosleep))) s = nsf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (if guard = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if conn = word 0 \/ s2n_blinding_ignored_gcc13_O2 e then
                  read X0 s = word 0
                else if ~(hwm = word 0) /\ idata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__high_water_mark))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s =
                  word_and ifl (word 0xfb) /\
                  read (memory :> bytelist(idata,val hwm)) s =
                  REPLICATE (val hwm) (word 0x77) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = word 1 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__write_closed))) s = word 1 /\
                  (if s2n_blinding_closes_gcc13_O2 e then
                     read X0 s = word 0
                   else if cfg = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else if s2n_blinding_max_gcc13_O2 cfw mbd = 0 then
                     read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff \/
                     (?r. val r < s2n_blinding_max_gcc13_O2 cfw mbd -
                                  s2n_blinding_min_gcc13_O2 cfw mbd /\
                          read (memory :> bytes64(word_add conn
                                 (word s2n_connection__delay))) s =
                          word_add r (word(s2n_blinding_min_gcc13_O2 cfw mbd))
                          /\
                          (read X0 s = word 0xffffffff /\
                           read (memory :> bytes32(word_add tlsb
                                  (word tls_s2n_errno))) s =
                           word S2N_ERR_CANCELLED \/
                           read X0 s = word 0)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__write_timer),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__delay),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),8);
                      memory :> bytes(idata,val hwm);
                      memory :> bytes(fr,frl);
                      memory :> bytes(ka,kl)])`;;

let S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The contract of the function for its callers, in the form of              *)
(* s2n_read_full_record_blinding_contract_gcc13_O2 of s2n_read_full_record_  *)
(* spec.ml (which fixes nothing of the connection or of the environment, so  *)
(* that the code does not meet it): for the function at f, the connection    *)
(* conn, its configuration cfg (the pointer at s2n_connection__config, which *)
(* may be NULL), the monotonic clock callback clk with context ctx and the   *)
(* region (fr,frl) of the callback, the AWS-LC region (ka,kl) with the       *)
(* decoder ko, the GOT slots of the library functions that the code calls    *)
(* and the environment (ea,el) of contents ev, it is the theorem above for   *)
(* a guard that holds conn: with the contracts of the library functions as   *)
(* hypotheses, the 4096 bytes of stack, the fields of the connection that    *)
(* the code reads given by ghosts, and the frame of the fields that it       *)
(* writes. The callers instantiate the ghosts with the values at the call.   *)
(* ------------------------------------------------------------------------- *)

let s2n_blinding_contract_gcc13_O2 = new_definition
 `s2n_blinding_contract_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (msf:int64) (nsf:int64) (rpf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cfg:int64)
    (clk:int64) (ctx:int64) (fr:int64) (frl:num) (ka:int64) (kl:num)
    (ko:num->K) (cgf:int64) <=>
  !guard returnaddress stackpointer e idata hwm ifl cfw mbd bl m.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl ctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl ko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl ko tlsb ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
          4096] /\
     (~(guard = word 0)
      ==> ALL (nonoverlapping (guard,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word 4096),4096; ka,kl]) /\
     (~(guard = word 0) /\ ~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; fr,frl; ka,kl] /\
          ALL (nonoverlapping (fr,frl))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; ka,kl]) /\
     (~(guard = word 0) /\ ~(conn = word 0) /\ ~(idata = word 0)
      ==> ALL (nonoverlapping (idata,val hwm))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),
            4096; guard,8; fr,frl; ka,kl; conn,s2n_connection_size]) /\
     (~(guard = word 0) /\ ~(conn = word 0) /\ ~(cfg = word 0)
      ==> val cfg + s2n_config_size <= 2 EXP 64 /\
          ALL (nonoverlapping (cfg,s2n_config_size))
           [tlsb,libs2n_tls_size; word_sub stackpointer (word 4096),4096;
            guard,8; fr,frl; ka,kl; conn,s2n_connection_size] /\
          (~(idata = word 0)
           ==> nonoverlapping (cfg,s2n_config_size) (idata,val hwm)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = e /\
               (~(guard = word 0)
                ==> read (memory :> bytes64 guard) s = conn) /\
               (~(guard = word 0) /\ ~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__in))) s = idata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__high_water_mark))) s =
                    hwm /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__in__alloced))) s = ifl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__blinding))) s = bl) /\
               (~(guard = word 0) /\ ~(conn = word 0) /\ ~(cfg = word 0)
                ==> read (memory :> bytes32 cfg) s = cfw /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__max_blinding))) s = mbd /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock))) s = clk /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock_ctx))) s = ctx) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_nanosleep))) s = nsf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (if guard = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if conn = word 0 \/ s2n_blinding_ignored_gcc13_O2 e then
                  read X0 s = word 0
                else if ~(hwm = word 0) /\ idata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__high_water_mark))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s =
                  word_and ifl (word 0xfb) /\
                  read (memory :> bytelist(idata,val hwm)) s =
                  REPLICATE (val hwm) (word 0x77) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = word 1 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__write_closed))) s = word 1 /\
                  (if s2n_blinding_closes_gcc13_O2 e then
                     read X0 s = word 0
                   else if cfg = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else if s2n_blinding_max_gcc13_O2 cfw mbd = 0 then
                     read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff \/
                     (?r. val r < s2n_blinding_max_gcc13_O2 cfw mbd -
                                  s2n_blinding_min_gcc13_O2 cfw mbd /\
                          read (memory :> bytes64(word_add conn
                                 (word s2n_connection__delay))) s =
                          word_add r (word(s2n_blinding_min_gcc13_O2 cfw mbd))
                          /\
                          (read X0 s = word 0xffffffff /\
                           read (memory :> bytes32(word_add tlsb
                                  (word tls_s2n_errno))) s =
                           word S2N_ERR_CANCELLED \/
                           read X0 s = word 0)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__write_timer),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__delay),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),8);
                      memory :> bytes(idata,val hwm);
                      memory :> bytes(fr,frl);
                      memory :> bytes(ka,kl)])`;;
