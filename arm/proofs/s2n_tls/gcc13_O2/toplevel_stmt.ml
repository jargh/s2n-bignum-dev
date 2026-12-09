(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statements of the top-level theorem and the abstract run lemma: the   *)
(* invariant between two calls of s2n_negotiate (s2n_srv_inv: the abstract   *)
(* part, the callbacks' region, the memory part, the internal part, the      *)
(* heap), the step theorem                                                   *)
(* S2N_NEGOTIATE_STEP_STMT (one call: the postcondition of s2n_neg_post),    *)
(* the contracts of the handlers of the handshake (s2n_hs_send_contract,     *)
(* s2n_hs_recv_contract), the runs of calls (s2n_runs), the statement that   *)
(* the invariant gives conformance and the proved lemmas that the step       *)
(* theorem implies the run lemma (S2N_RUNS_LEMMA, S2N_RUNS_CLOSED). The step *)
(* theorem itself is a statement only (TOPLEVEL_DESIGN.md, 6.5 and 7.3).     *)
(* The theorem is about a deployment in which AWS-LC has an allocator of its *)
(* own (H-AWSLC, toplevel_env.ml: the region (ka,kl) of AWS-LC's objects is  *)
(* apart from the blocks of s2n-tls); for the default build, where both      *)
(* allocate from one heap, its hypotheses cannot be met and it says nothing. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_env.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_internal.ml";;
needs "common/tls13_server_iter.ml";;

(* ------------------------------------------------------------------------- *)
(* THE INVARIANT between two calls, in its parts: the abstract part (a view  *)
(* of the ghost state g that conforms, tls_inv_abs), the callbacks' region   *)
(* (the input still to be delivered, the output sent), the memory part       *)
(* (s2n_srv_mem: the fields, the pending input, the configuration with its   *)
(* certificates, the flags of the scope, the image's data), the internal     *)
(* part (s2n_srv_int2 of toplevel_internal.ml: the buffers, the record       *)
(* layer, the hash states, the secrets at their slots, handshake.io, the     *)
(* stored choices, the session keys and the key objects of AWS-LC, tied to   *)
(* the ghosts of part 7) and the heap part. The six decoders of the          *)
(* library's contracts (mds, mdr, blkv, aeadv, cipv, kv: the contents of     *)
(* the region (ka,kl) of AWS-LC as digest contexts, blocks, AEAD and cipher  *)
(* contexts and key objects) are parameters of the invariant, as they are    *)
(* of the environment s2n_srv_env_hyp.                                       *)
(* tls_head_ok (tls13_server_iter.ml) is a conjunct of the abstract part:    *)
(* what is in flight is one message or change_cipher_spec record of the      *)
(* server, and the handshake bytes that the client has sent beyond the       *)
(* messages of the trace are there only while the server reads, or in an     *)
(* exit class. A state in which they are there while the server owes a       *)
(* message would be an invariant state that the code does not reach, from    *)
(* which it sends those bytes (handshake.io is not empty: the loop resumes   *)
(* a message); every reachable state has it (the first draft left it out and *)
(* the statements of the drivers were false of those states).                *)
(* The last conjunct (D1 of the proof of the read and tail passes): when     *)
(* nothing is in flight the bytes sent are all the bytes written (the wire): *)
(* tls_srv_view says only that the bytes sent are a prefix of the wire (a    *)
(* record may be partly sent), and s2n_srv_out ties the unsent bytes of out  *)
(* to the wire after them; a write that blocks keeps its message in flight,  *)
(* so that the states with nothing in flight (the heads of the loops) have   *)
(* no unsent bytes (on the dumps of the image: 0 violations in the 1359      *)
(* in-scope boundary states). The same conjunct is the last one of           *)
(* s2n_drv_core.                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_inv = new_definition
 `s2n_srv_inv (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_inv_abs P cfg g /\
    tls_head_ok P cfg g /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s /\
    s2n_srv_heap conn live h s /\
    (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g)`;;

(* THE POSTCONDITION of one call of s2n_negotiate, relative to the ghost     *)
(* state g before it, with the allocator state h' after it: the abstract     *)
(* step tls_step with its outcome oc, the state of the callbacks that the    *)
(* new ghost state describes, and for each outcome the result, s2n_errno,    *)
(* *blocked and the invariant for the new ghost state: done, blocked on      *)
(* read and blocked on write keep the invariant (done: with the application  *)
(* keys installed); failed and exit keep nothing but the consistency of the  *)
(* allocator (a call after an error is outside the theorem, H-APP of         *)
(* section 8: the connection is not always closed, finding 57). A failed     *)
(* call has s2n_errno of another type than "blocked", or the flag            *)
(* negotiate_in_use still set: s2n_negotiate leaves the flag set when its    *)
(* own clock or event fails, and then returns -1 with the s2n_errno that the *)
(* driver left, IO_BLOCKED after a blocked call (the outcome is a failure:   *)
(* the next call fails with S2N_ERR_REENTRANCY). The outcomes done, blocked  *)
(* on read and blocked on write have the new ghost state in tls_head_ok (the *)
(* part of the invariant that is about the ghost state alone) and, with      *)
(* nothing in flight, the bytes sent are the wire (the last conjunct of the  *)
(* invariants). The libc errno (eloc) is not claimed by the blocked          *)
(* outcomes: s2n_negotiate reads the clock again after the driver, and the   *)
(* contract of the clock says nothing of errno on success (the application   *)
(* reads s2n_errno); s2n_drv_post, the postcondition of the driver, which    *)
(* does not call the clock, keeps the clause (errno 11).                     *)

let s2n_neg_post = new_definition
 `s2n_neg_post (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (blocked:int64) (tlsb:int64) (eloc:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (h':H)
    (g:tls_ghost) (g':tls_ghost) (oc:tls_oc) (s:armstate) <=>
    tls_step P cfg fair_r fair_w g g' oc /\
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
    ((oc = OcDone \/ oc = OcBlockedRead \/ oc = OcBlockedWrite)
     ==> tls_head_ok P cfg g' /\
         (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g')) /\
    (oc = OcDone
     ==> read X0 s = word 0 /\ read (memory :> bytes32 blocked) s = word 0 /\
         s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s /\
         s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g'))
           (tls_g_ss g') s) /\
    (oc = OcBlockedRead
     ==> read X0 s = word 0xffffffff /\
         read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 1 /\
         s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcBlockedWrite
     ==> read X0 s = word 0xffffffff /\
         read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 blocked) s = word 2 /\
         s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcFailed
     ==> read X0 s = word 0xffffffff /\
         (~(read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
            word S2N_ERR_IO_BLOCKED) \/
          read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
          word 1))`;;

(* ------------------------------------------------------------------------- *)
(* The handshake stuffer (handshake.io) at the points between the driver     *)
(* and a handler: for a message that the server sends, the bytes of the      *)
(* message (header and body) from its start to its write cursor, read cursor *)
(* 0; for a message that the server receives, the unread bytes (the body,    *)
(* the header having been parsed) between the cursors: the read cursor is    *)
(* the 32-bit value that the code adds, zero-extended, to the blob pointer   *)
(* (word rc with rc = val of the 32-bit read), the write cursor is that plus *)
(* the length of the body, and the body is shorter than 2^24 bytes: the      *)
(* length field of the header of a handshake message has 3 bytes. The body   *)
(* is inside the blob of handshake.io: the write cursor, as a number, is at  *)
(* most the size of the blob (the stuffer invariant read cursor <= write     *)
(* cursor <= size, which the release build does not check and the handler    *)
(* invariants do not carry: the driver has the room of the blob, s2n_int_hio *)
(* and the capacity of the class X10, when it reads the message into it).    *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_io_msg = new_definition
 `s2n_srv_io_msg (conn:int64) (m:byte list) (s:armstate) <=>
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__read_cursor))) s
    = word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__write_cursor)))
         s = word(LENGTH m) /\
    read (memory :> bytelist
           (read (memory :> bytes64
                   (word_add conn
                     (word s2n_connection__handshake__io__blob__data))) s,
            LENGTH m)) s = m`;;

let s2n_srv_io_body = new_definition
 `s2n_srv_io_body (conn:int64) (body:byte list) (s:armstate) <=>
    let rc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__read_cursor))) s) in
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__handshake__io__write_cursor))) s =
    word(rc + LENGTH body) /\
    read (memory :> bytelist
           (word_add
             (read (memory :> bytes64
                     (word_add conn
                       (word s2n_connection__handshake__io__blob__data))) s)
             (word rc),
            LENGTH body)) s = body /\
    LENGTH body < 2 EXP 24 /\
    rc + LENGTH body <=
    val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__handshake__io__blob__size))) s)`;;

(* The invariant at a receive handler: the message m (header and body) that  *)
(* the driver has parsed from the records read is the pending message of the *)
(* view (RFC 8446, 5.1: it is in the handshake data of the records and not   *)
(* yet in the trace); the rest of the invariant is that between calls.       *)

let s2n_srv_inv_pend = new_definition
 `s2n_srv_inv_pend (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (m:byte list) (s:armstate) <=>
    tls_g_fl g = [] /\ tls_rec_incomplete (tls_g_rest g) /\
    (?st. tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
            (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F) /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s`;;

(* The invariant at a send handler: handshake.io holds the 4-byte header of  *)
(* the message that the driver has just written (s2n_srv_io_msg), and not    *)
(* the bytes of the handshake data read that s2n_srv_io_state of             *)
(* s2n_srv_int2 describes (the two contradict each other unless those        *)
(* bytes are the header); everything else is the invariant between calls.    *)

let s2n_srv_inv_send = new_definition
 `s2n_srv_inv_send (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_inv_abs P cfg g /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s`;;

(* ------------------------------------------------------------------------- *)
(* THE STEP THEOREM (the statement): one call of s2n_negotiate(conn,blocked) *)
(* on a server connection that satisfies the invariant for the ghost state   *)
(* g, in an environment that meets s2n_srv_env_hyp (callbacks that meet      *)
(* their contracts: any prefix of the pending input or a failure for the     *)
(* receive callback, a non-empty prefix of the output or a failure for the   *)
(* send callback), ends with the abstract step tls_step to a ghost state g'  *)
(* and an outcome oc, with the memory facts of s2n_neg_post for the outcome: *)
(*  - done: the result is 0, *blocked is 0, the invariant holds, with the    *)
(*    application traffic keys installed;                                    *)
(*  - blocked: the result is -1, s2n_errno is S2N_ERR_IO_BLOCKED, *blocked   *)
(*    is 1 (read) or 2 (write), the invariant holds;                         *)
(*  - failed: the result is -1, s2n_errno is not IO_BLOCKED, the messages    *)
(*    accepted are legal and what was sent conforms to them;                 *)
(*  - exit: the bytes read hold a ClientHello of a named class: no claim.    *)
(* P is s2n_prims_of the parameters of the library contracts, the allocator  *)
(* state h' after the call is consistent and keeps the connection live.      *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGOTIATE_STEP_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg g.
     s2n_srv_env_hyp pc imp sk 131072 cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
                 g s)
          (\s. read PC s = returnaddress /\
               ?h' g' oc.
                 s2n_neg_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                   cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                   blocked tlsb eloc io iol inpf outpf heap_repr live h' g g'
                   oc s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                        (word(sk + 131072)),sk + 131072);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* THE HANDLER CONTRACTS: the common form of the handlers of the state       *)
(* machine, which s2n_negotiate_impl and s2n_handshake_message_process call  *)
(* through the relocated pointers of tls13_state_machine; the handler at the *)
(* offset off of the image, for the message type mt, using at most n bytes   *)
(* of stack (and sk of the library). They are hypotheses of the proof of the *)
(* driver, discharged one by one from the specs of the handlers.             *)
(*                                                                           *)
(* A send handler is called with handshake.io holding the 4-byte header      *)
(* [mt; 0; 0; 0], at the head of the loop (no message in flight); it         *)
(* returns -1, or 0 with handshake.io holding a message m (header and body), *)
(* and the invariant with m in flight (the shared secret may be chosen: the  *)
(* ServerHello handler picks the key pair); that m is legal given the        *)
(* messages before it is part of the invariant (tls_srv_legal). A receive    *)
(* handler is called with the body of the message m (the pending message of  *)
(* the view) in handshake.io; it returns -1 (m stays pending), or 0 and then *)
(* m is legal for the server to receive (so the handler checks what the RFC  *)
(* asks it to check) and is in flight; or m is a ClientHello in an exit      *)
(* class (no claim). The frame is the stack window, the thread-local block,  *)
(* AWS-LC's region, errno and the owned regions: no I/O.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hs_send_contract = new_definition
 `s2n_hs_send_contract (off:num) (mt:byte) (sh:bool) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = []
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s /\
               s2n_srv_io_msg conn [mt; word 0; word 0; word 0] s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     ?ss' m.
                       (~sh ==> ss' = tls_g_ss g) /\
                       s2n_srv_io_msg conn m s /\
                       s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv
                         aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
                         inpf outpf live h'
                         (TlsGhost ss' (tls_g_tr g) [EvMsg F m] (tls_g_ri g)
                                   (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
                                   (tls_g_S g) (tls_g_inp g)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let s2n_hs_recv_contract = new_definition
 `s2n_hs_recv_contract (off:num) (mt:byte) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g body.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_pend pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g (tls_handshake (mt,body)) s /\
               s2n_srv_io_body conn body s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g))
                       (tls_handshake (mt,body)) \/
                     read X0 s = word 0 /\
                     s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                       cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                       outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g)
                                 [EvMsg T (tls_handshake (mt,body))]
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* INV_0, the invariant of a fresh connection: the invariant for the ghost   *)
(* state of nothing read, nothing sent, nothing done (any shared secret ss,  *)
(* the input inp that the receive callback has to deliver). Its abstract     *)
(* part holds (TLS_INV_ABS_INIT of part 7); its memory part is that of a     *)
(* connection that s2n_connection_new made and an application configured:    *)
(* mode 0, the position 0 of the tables, no input read (the cursors of       *)
(* header_in and buffer_in at 0), a configuration related to cfg and with    *)
(* the flags of the scope. That s2n_connection_new gives the fields (the     *)
(* statement S2N_CN_WIPE_FRESH of its spec file) and that the configuration  *)
(* may be as stated is the hypothesis H-INIT of the final theorem.           *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_init = new_definition
 `s2n_srv_init (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (ss:byte list) (inp:byte list) (s:armstate) <=>
    s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h
      (TlsGhost ss [] [] [] [] [] [] [] inp) s`;;

(* ------------------------------------------------------------------------- *)
(* THE RUNS (the run lemma, as a term): the states at the boundaries of the  *)
(* calls of s2n_negotiate on a fresh connection, with the ghost state g, the *)
(* allocator state h and the last outcome oc, in three rules.                *)
(*  - A fresh connection satisfies INV_0 (ghost: nothing yet; oc: blocked    *)
(*    read, for the form of the rules).                                      *)
(*  - What the application and the peer may do between two calls (the        *)
(*    model of the environment, H-APP of section 8): anything that keeps the *)
(*    invariant, with a ghost state that has more input to deliver           *)
(*    (tls_world), the callbacks' region changed by the peer, and nothing    *)
(*    else of the ghost state. This rules out other calls on the connection  *)
(*    (s2n_send, s2n_free, ...) and writes into the connection, its blocks,  *)
(*    the allocator, AWS-LC's memory, the TLS block and the tables, because  *)
(*    they would not keep the invariant; a call on another connection or any *)
(*    other change of memory is allowed. No application step follows done.   *)
(*  - A call: the state after it has the postcondition of the step theorem   *)
(*    (s2n_neg_post, where the outcome and the new ghost state are those of  *)
(*    tls_step), and ends the run unless it is blocked (or done).            *)
(* The step theorem says that every call of the machine from a state of a    *)
(* run is such a step; the theorem about real executions is then the lemma   *)
(* below on the states of these runs.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_runs_RULES,s2n_runs_INDUCT,s2n_runs_CASES = new_inductive_definition
 `(!pc imp hs12 sm12 (pkv:num->int64->num option) ka kl
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) conn recvf sendf rctx sctx tlsb eloc io iol
    (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (env:bool)
    ss inp (h:H) (s:armstate).
     env /\ heap_repr h s /\
     s2n_srv_init pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h ss inp s
     ==> s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
           fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
           outpf heap_repr live env
           OcBlockedRead (TlsGhost ss [] [] [] [] [] [] [] inp) h s) /\
  (!pc imp hs12 sm12 (pkv:num->int64->num option) ka kl
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) conn recvf sendf rctx sctx tlsb eloc io iol
    (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (env:bool)
    oc g g' (h:H) (h':H) (s:armstate) (s':armstate).
     s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live env oc g h s /\
     (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
     tls_world g g' /\ heap_repr h' s' /\
     s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h' g' s'
     ==> s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
           fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
           outpf heap_repr live env
           oc g' h' s') /\
  (!pc imp hs12 sm12 (pkv:num->int64->num option) ka kl
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) conn recvf sendf rctx sctx blocked tlsb eloc io
      iol
    (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (env:bool)
    oc oc' g g' (h:H) (h':H) (s:armstate) (s':armstate).
     s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live env oc g h s /\
     (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
     s2n_neg_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol inpf
       outpf heap_repr live h' g g' oc' s' /\
     (oc' = OcDone \/ oc' = OcBlockedRead \/ oc' = OcBlockedWrite)
     ==> s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
           fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
           outpf heap_repr live env
           oc' g' h' s')`;;

(* ------------------------------------------------------------------------- *)
(* THE RUN LEMMA: at every call boundary of every run the abstract run       *)
(* exists (tls_runs), the invariant holds, the bytes read and sent conform   *)
(* to RFC 8446 (tls_srv_conforms), and after done the application traffic    *)
(* keys are installed.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RUNS_LEMMA_STMT =
 `!pc imp hs12 sm12 (pkv:num->int64->num option) ka kl
   (mds:num->int64) (mdr:num->int64->num->byte list->bool)
   (blkv:num->int64->num option)
   (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
   (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
   (fair_r:bool) (fair_w:bool) conn recvf sendf rctx sctx tlsb eloc io iol
   (inpf:num->byte list) (outpf:num->byte list)
   (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (env:bool)
   oc g (h:H) (s:armstate).
     s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live env oc g h s
     ==> env /\ heap_repr h s /\ tls_runs P cfg fair_r fair_w g /\
         s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
           cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
         tls_srv_conforms P cfg (tls_g_R g) (tls_g_rest g)
           (outpf (read (memory :> bytes(io,iol)) s)) /\
         (oc = OcDone
          ==> s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g))
                (tls_g_ss g) s)`;;

(* The invariant gives conformance (the one-call statement of the design).   *)

let S2N_INV_CONFORMS_STMT =
 `!pc imp hs12 sm12 (pkv:num->int64->num option) ka kl
   (mds:num->int64) (mdr:num->int64->num->byte list->bool)
   (blkv:num->int64->num option)
   (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
   (kv:num->int64->kex_obj option) (P:tls_prims)
   (cfg:tls_cfg) conn recvf sendf rctx sctx io iol (inpf:num->byte list)
   (outpf:num->byte list) (live:H->(int64#num)list) (h:H) g (s:armstate).
     s2n_srv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_srv_conforms P cfg (tls_g_R g) (tls_g_rest g)
           (outpf (read (memory :> bytes(io,iol)) s))`;;



(* The statements are closed terms; their type variables are those of the   *)
(* contracts (K, L, M, N, X, D, R, Q the types of the decoders of the other  *)
(* objects of AWS-LC, C of the cipher objects, H of the allocator).          *)

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("toplevel_stmt.ml: " ^ n ^ " has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("toplevel_stmt.ml: " ^ n ^ " has invented type variables"))
   ["S2N_NEGOTIATE_STEP_STMT",S2N_NEGOTIATE_STEP_STMT;
    "S2N_RUNS_LEMMA_STMT",S2N_RUNS_LEMMA_STMT;
    "S2N_INV_CONFORMS_STMT",S2N_INV_CONFORMS_STMT];;

(* ------------------------------------------------------------------------- *)
(* Proofs: the invariant gives conformance, and the run lemma (by induction  *)
(* on the rules of s2n_runs; the step theorem is not used: its postcondition *)
(* is the hypothesis of the third rule).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_INV_CONFORMS = prove(S2N_INV_CONFORMS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_inv] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_INV_ABS_CONFORMS THEN
  ASM_REWRITE_TAC[]);;

let S2N_RUNS_TAC =
  FIRST [MATCH_MP_TAC (el 3 (CONJUNCTS tls_runs_RULES)) THEN
         EXISTS_TAC `g:tls_ghost` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC (el 2 (CONJUNCTS tls_runs_RULES)) THEN
         EXISTS_TAC `g:tls_ghost` THEN EXISTS_TAC `OcBlockedRead` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC (el 2 (CONJUNCTS tls_runs_RULES)) THEN
         EXISTS_TAC `g:tls_ghost` THEN EXISTS_TAC `OcBlockedWrite` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_RUNS_LEMMA = prove(S2N_RUNS_LEMMA_STMT,
  MATCH_MP_TAC s2n_runs_INDUCT THEN REPEAT CONJ_TAC THENL
   [(* a fresh connection *)
    REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_init] THEN STRIP_TAC THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [MATCH_ACCEPT_TAC (CONJUNCT1 tls_runs_RULES);
                     ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP S2N_INV_CONFORMS);
                    ALL_TAC]) THEN
    REWRITE_TAC[TLS_OC_NE];
    (* a step of the application and the peer *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC (CONJUNCT1(CONJUNCT2 tls_runs_RULES)) THEN
       EXISTS_TAC `g:tls_ghost` THEN ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP S2N_INV_CONFORMS);
                     ALL_TAC]) THEN
    ASM_REWRITE_TAC[TLS_OC_NE];
    (* a call *)
    REPEAT GEN_TAC THEN REWRITE_TAC[s2n_neg_post] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_var(lhand(concl th)) &&
         is_const(rand(concl th))
      then SUBST_ALL_TAC th else NO_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_OC_NE]) THEN
    (SUBGOAL_THEN `tls_inv_abs P cfg g'` ASSUME_TAC THENL
      [ASM_MESON_TAC[TLS_STEP_INV]; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [S2N_RUNS_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [REWRITE_TAC[s2n_srv_inv] THEN ASM_REWRITE_TAC[];
                     ALL_TAC]) THEN
    (CONJ_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_INV_ABS_CONFORMS THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    ASM_REWRITE_TAC[TLS_OC_NE]]);;

(* ------------------------------------------------------------------------- *)
(* THE BRIDGE FROM EXECUTIONS TO RUNS (item 2.4 of the second review). The   *)
(* step theorem, S2N_NEGOTIATE_STEP_STMT, says that a call of s2n_negotiate  *)
(* from a state that satisfies the invariant ends (the machine eventually    *)
(* reaches the return address) in a state with the postcondition s2n_neg_    *)
(* post. S2N_RUNS_CLOSED_STMT says what that makes of the runs: a state of a *)
(* run (s2n_runs, whose environment env is the part of s2n_srv_env_hyp that  *)
(* does not depend on the call: the contracts of the library and of the      *)
(* callbacks, the allocator, the regions), at which the application has set  *)
(* up a call (the registers, the stack of this call) and the last call was   *)
(* blocked, leads, on every path of the machine, to a state at which the     *)
(* call has returned and that is again a state of the run, if the outcome is *)
(* done or blocked. The run lemma (S2N_RUNS_LEMMA) is about the states of    *)
(* runs; this is the statement that real executions stay among them: the    *)
(* theorem S2N_NEGOTIATE_STEP_STMT ==> S2N_RUNS_CLOSED_STMT is proved below, *)
(* so that the claim about executions is the step theorem plus H-APP (the    *)
(* rule of the application's steps) and H-INIT (the first rule).             *)
(* ------------------------------------------------------------------------- *)

let S2N_RUNS_CLOSED_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg oc g (s:armstate).
     s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev ka kl conn io
       iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align
       heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL
       OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo
       dhv dho rko ro tl tt /\
     s2n_srv_env_stack pc sk 131072 stackpointer tlsb ea el ka kl blocked io
       iol eloc regions /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live
       (s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev ka kl conn
          io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
            regions align
          heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads
          SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps
          xv xo dhv dho rko ro tl tt)
       oc g h s /\
     (oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read PC s = word(pc + s2n_negotiate) /\
     read X30 s = returnaddress /\
     read SP s = stackpointer /\
     read X0 s = conn /\ read X1 s = blocked /\
     read (memory :> bytes(ea,el)) s = ev
     ==> eventually arm
          (\s'. read PC s' = returnaddress /\
                ?h' g' oc'.
                  s2n_neg_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                    blocked tlsb eloc io iol inpf outpf heap_repr live h' g g'
                    oc' s' /\
                  ((oc' = OcDone \/ oc' = OcBlockedRead \/
                    oc' = OcBlockedWrite)
                   ==> s2n_runs pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                     cipv kv P cfg fair_r fair_w
                         conn recvf sendf rctx sctx tlsb eloc io iol
                         inpf outpf heap_repr live
                         (s2n_srv_env_lib pc imp sk 131072 cbw tlsb ea el ev ka
                            kl conn io iol eloc fair_r fair_w recvf sendf rctx
                            sctx inpf outpf intr regions align heap_repr live
                            alloc free mdr mo mds H HL aeadv blkv cipv ao
                            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
                            scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl
                            tt)
                         oc' g' h' s'))
          s`;;

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("toplevel_stmt.ml: " ^ n ^ " has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("toplevel_stmt.ml: " ^ n ^ " has invented type variables"))
   ["S2N_RUNS_CLOSED_STMT",S2N_RUNS_CLOSED_STMT];;
let EVENTUALLY_MONO_GEN = prove
 (`!step:A->A->bool P Q s. (!x. P x ==> Q x)
      ==> eventually step P s ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

let S2N_RUNS_CLOSED = prove
 (mk_imp(S2N_NEGOTIATE_STEP_STMT, S2N_RUNS_CLOSED_STMT),
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_RUNS_LEMMA) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then MP_TAC(SPEC_ALL th) else NO_TAC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[s2n_srv_env_hyp] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EVENTUALLY_MONO_GEN THEN
  X_GEN_TAC `s':armstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':H` (X_CHOOSE_THEN `g':tls_ghost`
         (X_CHOOSE_THEN `oc':tls_oc` ASSUME_TAC)))) (K ALL_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h':H`; `g':tls_ghost`; `oc':tls_oc`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(el 2 (CONJUNCTS s2n_runs_RULES)) THEN
  MAP_EVERY EXISTS_TAC [`blocked:int64`; `oc:tls_oc`; `g:tls_ghost`; `h:H`;
                        `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;
