(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE PROOF OF s2n_handshake_read_io (statements, assumed).   *)
(*                                                                           *)
(* The proof of S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT cuts *)
(* the code at labels (offsets from s2n_handshake_read_io):                  *)
(*                                                                           *)
(*   +0x000 .. +0x1fc  the prologue and the test of QUIC (proved in the main *)
(*                     proof)                                                *)
(*   +0x1fc .. +0x20c  the call of s2n_read_full_record: RD (below), in two *)
(*                     parts, from the head invariant                        *)
(*   +0x20c ..         the test of the result, the error test (a failure of *)
(*                     the read), the event checkpoint and the dispatch on   *)
(*                     the type of the record (the main proof)               *)
(*   +0x308            handshake record: T22 (the call of                    *)
(*                     s2n_handshake_message_process)                        *)
(*   +0x374            change_cipher_spec record: T20                        *)
(*   +0x1e8            alert record: T21                                     *)
(*   +0x280            application data record: T23                          *)
(*   +0x328            any other type: TX                                    *)
(*                                                                           *)
(* Each statement has the hypotheses, the postcondition and the frame of the *)
(* statement of the function (they are made from it by term surgery, so that *)
(* the hypotheses are the same text), and a precondition at its label. The   *)
(* states inside the function have the stack frame of the function: SP and   *)
(* X29 are word_sub stackpointer (word 112), X19 is the connection, the      *)
(* callee-saved registers X21 .. X28 those of the entry (X20 as said), the   *)
(* saved registers are at SP, SP + 8, SP + 16 and SP + 24.                   *)
(*                                                                           *)
(* RD: the call of s2n_read_full_record(conn, &type, &sslv2) with the type   *)
(* at stackpointer - 37 and the flag isSSLv2 at stackpointer - 36 (both 0)   *)
(* from the head invariant. The postcondition is the escape (the classes    *)
(* X0, X11 and X14: the first byte of the bytes read is 128 or more; the     *)
(* length field of a record is above 16384; 2^64 protected records have been *)
(* read), or the state at +0x20c, after the call: with the result -1 and     *)
(* s2n_rio_rdf (the read is blocked: the head                                *)
(* invariant at the new ghost state; or it failed with an error that is not  *)
(* of the type blocked), or with the result 0 and s2n_rio_rdok (a record is  *)
(* in `in`, the invariant at the ghost state with the record in ri when the  *)
(* wire accepts it). Its two parts, RD_SPECIAL (the stream starts with a     *)
(* byte of 128 or more, or has the header of a record longer than 16384, or  *)
(* the ghost state is in X14: the statements of                              *)
(* s2n_read_full_record_sslv2_spec.ml and                                    *)
(* s2n_read_full_record_prefix_spec.ml) and RD_TLS (any other stream:        *)
(* s2n_read_full_record_heap_spec.ml), give RD (s2n_rio_rd_proof.ml).        *)
(*                                                                           *)
(* BLIND: the invariants of the states inside the function are blind to the *)
(* writes of the stack window of the function (and to the registers): a      *)
(* state s' that is reached from s by a frame that has only registers and   *)
(* one window inside the stack window has the invariant that s has. These    *)
(* are the lemmas of the blindness of the invariants (s2n_mp_kblind_spec.ml, *)
(* the blindness lemmas of the write pass) for the frames of the stack.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_defs.ml";;

(* ------------------------------------------------------------------------- *)
(* The statement of the function cut into its parts, and a statement of the  *)
(* same form with another precondition and postcondition.                    *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_stmt =
  S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_rio_vars,s2n_rio_body) = strip_forall s2n_rio_stmt;;
let (s2n_rio_hyps,s2n_rio_ens) = dest_imp s2n_rio_body;;
let (s2n_rio_ensc,s2n_rio_ensargs) = strip_comb s2n_rio_ens;;
let s2n_rio_arm = el 0 s2n_rio_ensargs
and s2n_rio_pre = el 1 s2n_rio_ensargs
and s2n_rio_post = el 2 s2n_rio_ensargs
and s2n_rio_frame = el 3 s2n_rio_ensargs;;

let s2n_rio_mk_stmt (extras:term list) (pre:term) (post:term) : term =
  list_mk_forall(s2n_rio_vars @ extras,
    mk_imp(s2n_rio_hyps,
      list_mk_comb(s2n_rio_ensc,
        [s2n_rio_arm; mk_abs(`s:armstate`,pre); mk_abs(`s:armstate`,post);
         s2n_rio_frame])));;

(* ------------------------------------------------------------------------- *)
(* The states inside the function: the registers and the saved registers at  *)
(* the offset off of the code, with the value of X30 and of X20 given.       *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_inner (off:int) (x30:string) (x20:string) : term =
  parse_term
   ("read PC s = word(pc + s2n_handshake_read_io + " ^ string_of_int off ^
    ") /\\ read X30 s = " ^ x30 ^ " /\\ \
     read SP s = word_sub stackpointer (word 112) /\\ \
     read X29 s = word_sub stackpointer (word 112) /\\ \
     read X19 s = conn /\\ read X20 s = " ^ x20 ^ " /\\ \
     read X21 s = x21_0 /\\ read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ \
     read X24 s = x24_0 /\\ read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ \
     read X27 s = x27_0 /\\ read X28 s = x28_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 112))) s = \
       x29_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 104))) s = \
       returnaddress /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 96))) s = x19_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 88))) s = x20_0");;

let s2n_rio_head_txt =
  "s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
   (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io iol \
   inpf outpf (live:H->(int64#num)list) (h:H) g s";;

let s2n_rio_loaded =
  "aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";;

(* the stream that the call reads: the bytes read and not yet in a record,  *)
(* then the bytes that the callback has to deliver                           *)

let s2n_rio_stream = new_definition
 `s2n_rio_stream (g:tls_ghost) : byte list =
    APPEND (tls_g_rest g) (tls_g_inp g)`;;

let s2n_rio_cond_ssl2 = new_definition
 `s2n_rio_cond_ssl2 (g:tls_ghost) <=>
    ~(s2n_rio_stream g = []) /\ 128 <= val(HD(s2n_rio_stream g))`;;

(* the exit class X11 (tls_x11 of common/tls13_server_machine.ml): the     *)
(* header and the fragment of the record do not fit in the 16384 bytes of   *)
(* buffer_in (5 + the length field above tls_rec_cap, a limit of the scope  *)
(* of the model, a226c)                                                     *)

let s2n_rio_cond_x11 = new_definition
 `s2n_rio_cond_x11 (g:tls_ghost) <=>
    5 <= LENGTH(s2n_rio_stream g) /\
    tls_rec_cap < 5 + tls_num [EL 3 (s2n_rio_stream g);
                               EL 4 (s2n_rio_stream g)]`;;

(* ------------------------------------------------------------------------- *)
(* RD: the state at +0x1fc (the registers set for the call, the type and the *)
(* flag zeroed on the stack) and the states after it.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_rd_pre_t =
  parse_term
   (s2n_rio_loaded ^ " /\\ " ^
    string_of_term (s2n_rio_inner 508
      "word(pc + s2n_handshake_read_io + 28)" "x20_0") ^ " /\\ \
    read (memory :> bytes8 (word_sub stackpointer (word 37))) s = word 0 /\\ \
    read (memory :> bytes32 (word_sub stackpointer (word 36))) s = word 0 /\\ \
    read (memory :> bytes(ea,el)) s = ev /\\ \
    (heap_repr:H->armstate->bool) (h:H) s /\\ " ^ s2n_rio_head_txt ^
   " /\\ tls_srv_reads P cfg g /\\ tls_g_S g = tls_g_wire P g");;

(* after the call (at +0x20c, X30 is the return address) *)

let s2n_rio_rd_after_txt =
  s2n_rio_loaded ^ " /\\ read (memory :> bytes(ea,el)) s = ev /\\ " ^
  string_of_term (s2n_rio_inner 524 "word(pc + s2n_handshake_read_io + 524)"
                    "x20_0");;

let s2n_rio_rd_fail_txt =
  "(?(g':tls_ghost) (h':H). read X0 s = word 0xffffffff /\\ \
    s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
     (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf \
     rctx sctx tlsb eloc io iol inpf outpf (heap_repr:H->armstate->bool) \
     (live:H->(int64#num)list) g g' h' s)";;

let s2n_rio_rd_ok_txt =
  "(?(ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H). \
    read X0 s = word 0 /\\ \
    s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg \
     fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr \
     live stackpointer g ty d p k hb h' s)";;

let s2n_rio_escape_txt =
  "s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s";;

(* the TLS part: any stream but those that start with a byte of 128 or more *)
(* and those with the header of a record longer than 16384, at a ghost state *)
(* that is not in the class X14 (2^64 protected records read: the sequence   *)
(* number of the library is a 64-bit counter, the model counts them as a     *)
(* number: tls_x14 of common/tls13_server_machine.ml)                        *)

let s2n_rio_rd_tls_stmt =
  s2n_rio_mk_stmt []
    (mk_conj(s2n_rio_rd_pre_t,
       parse_term "~(s2n_rio_cond_ssl2 g) /\\ ~(s2n_rio_cond_x11 g) /\\ \
                   ~(tls_x14 P cfg (tls_g_R g) (tls_g_S g))"))
    (parse_term
      ("(" ^ s2n_rio_rd_after_txt ^ " /\\ (" ^ s2n_rio_rd_fail_txt ^
       " \\/ " ^ s2n_rio_rd_ok_txt ^ "))"));;

(* the special part: the escape (X0, X11, and X14 at the entry state) or a  *)
(* read that does not complete the first 5 bytes of the stream               *)

let s2n_rio_rd_special_stmt =
  s2n_rio_mk_stmt []
    (mk_conj(s2n_rio_rd_pre_t,
       parse_term "s2n_rio_cond_ssl2 g \\/ s2n_rio_cond_x11 g \\/ \
                   tls_x14 P cfg (tls_g_R g) (tls_g_S g)"))
    (parse_term
      (s2n_rio_escape_txt ^ " \\/ (" ^ s2n_rio_rd_after_txt ^ " /\\ " ^
       s2n_rio_rd_fail_txt ^ ")"));;

(* the call as the main proof uses it *)

let s2n_rio_rd_stmt =
  s2n_rio_mk_stmt [] s2n_rio_rd_pre_t
    (parse_term
      (s2n_rio_escape_txt ^ " \\/ (" ^ s2n_rio_rd_after_txt ^ " /\\ (" ^
       s2n_rio_rd_fail_txt ^ " \\/ " ^ s2n_rio_rd_ok_txt ^ "))"));;

(* ------------------------------------------------------------------------- *)
(* The tails: from the dispatch on the type of the record (the event         *)
(* checkpoint has been sent, X30 is the return address of that call, X20 is  *)
(* its result 0) to the end of the function.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_tail_extras =
  [`ty:byte`; `d:byte list`; `p:bool`; `k:num`; `hb:byte list`; `h':H`];;

let s2n_rio_tail_pre (off:int) (tyc:string) : term =
  parse_term
   (s2n_rio_loaded ^ " /\\ " ^
    string_of_term (s2n_rio_inner off "word(pc + s2n_handshake_read_io + 80)"
                      "word 0") ^ " /\\ \
    read (memory :> bytes(ea,el)) s = ev /\\ \
    tls_inv_abs P cfg g /\\ tls_head_ok P cfg g /\\ tls_srv_reads P cfg g /\\ \
    tls_g_S g = tls_g_wire P g /\\ \
    s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
      (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf \
      rctx sctx io iol inpf outpf (heap_repr:H->armstate->bool) \
      (live:H->(int64#num)list) stackpointer g (ty:byte) (d:byte list) \
      (p:bool) (k:num) (hb:byte list) (h':H) s /\\ " ^ tyc);;

let s2n_rio_tail_stmt off tyc =
  s2n_rio_mk_stmt s2n_rio_tail_extras (s2n_rio_tail_pre off tyc)
    (snd(dest_abs s2n_rio_post));;

let S2N_RIO_T22_STMT = s2n_rio_tail_stmt 776 "ty = word 22";;
let S2N_RIO_T20_STMT = s2n_rio_tail_stmt 884 "ty = word 20";;
let S2N_RIO_T21_STMT = s2n_rio_tail_stmt 488 "ty = word 21";;
let S2N_RIO_T23_STMT = s2n_rio_tail_stmt 640 "ty = word 23";;
let S2N_RIO_TX_STMT =
  s2n_rio_tail_stmt 808
    "~(ty = word 22) /\\ ~(ty = word 20) /\\ ~(ty = word 21) /\\ \
     ~(ty = word 23)";;

(* ------------------------------------------------------------------------- *)
(* The blindness of the invariants to a window of the stack of the function  *)
(* (and to the registers): a frame with the registers and one window inside  *)
(* the stack window of the statement.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_stk_frame =
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
               SP] ,,
    MAYCHANGE [memory :> bytes(a:int64,n:num)] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list)))
   (s:armstate) (s':armstate)`;;

(* The window of the lemma is the part of the stack region given by len     *)
(* bytes from its bottom: sk + 130832 (the whole region) for the invariants *)
(* that say nothing of the frame of the function, sk + 130720 (the part     *)
(* below the frame of the function, 112 bytes) for the invariant that says  *)
(* something of its locals (s2n_rio_rdok: the type byte and the SSLv2 flag  *)
(* of the record, at sp - 37 and sp - 36).                                  *)

let s2n_rio_blind_stmt_w (len:string) (extras:term list) (j:term) : term =
  let j' = vsubst [`s':armstate`,`s:armstate`] j in
  list_mk_forall(s2n_rio_vars @ extras @
                 [`a:int64`; `n:num`; `s:armstate`; `s':armstate`],
    mk_imp(s2n_rio_hyps,
      mk_imp(list_mk_conj
        [parse_term
          ("contained (a:int64,n:num) \
            (word_sub stackpointer (word (sk + 130832)),(" ^ len ^ "))");
         j; s2n_rio_stk_frame],
        j')));;

let s2n_rio_blind_stmt = s2n_rio_blind_stmt_w "sk + 130832";;

let s2n_rio_j_head =
  parse_term
   ("read (memory :> bytes(ea,el)) s = ev /\\ \
     (heap_repr:H->armstate->bool) (h:H) s /\\ " ^ s2n_rio_head_txt);;

let s2n_rio_j_rec =
  parse_term
   ("read (memory :> bytes(ea,el)) s = ev /\\ \
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
       (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf \
       rctx sctx io iol inpf outpf (heap_repr:H->armstate->bool) \
       (live:H->(int64#num)list) stackpointer g (ty:byte) (d:byte list) \
       (p:bool) (k:num) (hb:byte list) (h':H) s");;

let s2n_rio_j_rdf =
  parse_term
   ("read (memory :> bytes(ea,el)) s = ev /\\ \
     s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
       (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf \
       rctx sctx tlsb eloc io iol inpf outpf (heap_repr:H->armstate->bool) \
       (live:H->(int64#num)list) g (g':tls_ghost) (h':H) s");;

let S2N_RIO_BLIND_HEAD_STMT = s2n_rio_blind_stmt [] s2n_rio_j_head;;
let S2N_RIO_BLIND_REC_STMT =
  s2n_rio_blind_stmt_w "sk + 130720" s2n_rio_tail_extras s2n_rio_j_rec;;
let S2N_RIO_BLIND_RDF_STMT =
  s2n_rio_blind_stmt [`g':tls_ghost`; `h':H`] s2n_rio_j_rdf;;

(* ------------------------------------------------------------------------- *)
(* The statements of the parts of the read.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_RD_TLS_STMT = s2n_rio_rd_tls_stmt;;
let S2N_RIO_RD_SPECIAL_STMT = s2n_rio_rd_special_stmt;;
let S2N_RIO_RD_STMT = s2n_rio_rd_stmt;;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith (n ^ " has invented type variables"))
 ["RD_TLS",S2N_RIO_RD_TLS_STMT; "RD_SPECIAL",S2N_RIO_RD_SPECIAL_STMT;
  "RD",S2N_RIO_RD_STMT; "T22",S2N_RIO_T22_STMT; "T20",S2N_RIO_T20_STMT;
  "T21",S2N_RIO_T21_STMT; "T23",S2N_RIO_T23_STMT; "TX",S2N_RIO_TX_STMT;
  "BLIND_HEAD",S2N_RIO_BLIND_HEAD_STMT; "BLIND_REC",S2N_RIO_BLIND_REC_STMT;
  "BLIND_RDF",S2N_RIO_BLIND_RDF_STMT];;

(* ------------------------------------------------------------------------- *)
(* The assumed statements (the hypotheses of the proof of the function until *)
(* the parts are proved). S2N_RIO_RD follows from RD_TLS and RD_SPECIAL      *)
(* (s2n_rio_rd_proof.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_RD_TLS = assume_spec S2N_RIO_RD_TLS_STMT;;
let S2N_RIO_RD_SPECIAL = assume_spec S2N_RIO_RD_SPECIAL_STMT;;
let S2N_RIO_T22 = assume_spec S2N_RIO_T22_STMT;;
let S2N_RIO_T20 = assume_spec S2N_RIO_T20_STMT;;
let S2N_RIO_T21 = assume_spec S2N_RIO_T21_STMT;;
let S2N_RIO_T23 = assume_spec S2N_RIO_T23_STMT;;
let S2N_RIO_TX = assume_spec S2N_RIO_TX_STMT;;
let S2N_RIO_BLIND_HEAD = assume_spec S2N_RIO_BLIND_HEAD_STMT;;
let S2N_RIO_BLIND_REC = assume_spec S2N_RIO_BLIND_REC_STMT;;
let S2N_RIO_BLIND_RDF = assume_spec S2N_RIO_BLIND_RDF_STMT;;
