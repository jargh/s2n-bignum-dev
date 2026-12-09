(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The PREFIX of s2n_read_full_record(conn, record_type, isSSLv2) in the     *)
(* image: from its entry to the point at which the 5 bytes of the record     *)
(* header are in header_in (the instruction at s2n_read_full_record + 88,    *)
(* where the function parses the header), for the states of the statement of *)
(* s2n_read_full_record_heap_spec.ml (the allocator of the drivers,          *)
(* buffer_in empty or an owned block, the first receive allocating           *)
(* buffer_in), but WITHOUT any assumption on the length len that the header  *)
(* will give: the bytes of the record after the header are not received by   *)
(* the prefix. It is the statement that leads to the state at which the      *)
(* length field is known to be above 16384, the case that the statement of   *)
(* the heap file excludes (a record longer than buffer_in needs a growth of  *)
(* the buffer). The state at the point is labelled by its program counter    *)
(* and left unclaimed afterwards.                                            *)
(*                                                                           *)
(* The precondition is that of the statement of the heap file with these     *)
(* differences: the stuffer in is not used (its flags, its cursors and its   *)
(* data play no role: ic as in the statement of the codes file), nothing is  *)
(* assumed on len (the room of buffer_in is only 5 <= bsize in shape B and   *)
(* nothing in shape A), and the callee-saved registers of the entry (X19 to  *)
(* X23 and X29) are x19_0 to x23_0 and x29_0.                                *)
(*                                                                           *)
(* The postcondition has the outcomes of the function that return before the *)
(* header is complete, as in the statement of the heap file (in_status 1,    *)
(* the failed allocation of buffer_in, the header incomplete after the      *)
(* receive, with the codes S2N_ERR_CLOSED, S2N_ERR_IO_BLOCKED and S2N_ERR_IO *)
(* and the fair clause), now with the registers of the return (the           *)
(* callee-saved registers have the values of the entry), and otherwise the   *)
(* state at the point s2n_read_full_record + 88: header_in holds the 5 bytes *)
(* CONS t (APPEND (tls_u16 v) (tls_u16 len)) of the stream (read cursor 0,   *)
(* write cursor and high water mark 5), buffer_in has the bytes of the       *)
(* stream after them as unread bytes (at bd + rcF, wcF - rcF of them: the    *)
(* cursors are existential, since the compaction of buffer_in may have moved *)
(* them), the state of the callback is that after m bytes of its input       *)
(* (wire_bytes_in is wb + m and read_closed is as it was), the heap is as in *)
(* the statement of the heap file, and the stuffer in is as it was. The      *)
(* program counter is s2n_read_full_record + 88; the registers and the stack *)
(* are not claimed.                                                          *)
(*                                                                           *)
(* The frame has the registers of the function (X19 to X23, X29, X30, SP)    *)
(* and the owned regions of the allocator, as the statement of the heap      *)
(* file for the paths that may write them.                                   *)
(*                                                                           *)
(* As in the statement of the heap file, the fields of the blob of buffer_in *)
(* are as they were if it was an owned block, the flags byte of buffer_in    *)
(* (the one at s2n_connection__buffer_in__alloced) is as it was at the       *)
(* point, and the cipher structures are apart from the owned regions.        *)
(*                                                                           *)
(* The hypothesis that, while the header is incomplete (hwc < 5), the read   *)
(* cursor of buffer_in is brc = hwc (as in the statement of the heap file)   *)
(* is made, and the label says that then the read cursor of buffer_in is 5   *)
(* (rcF = 5), and that a receive that is not buffered (bit 21 of cfl clear)  *)
(* and that has received bytes (m not 0) has delivered just the bytes that   *)
(* the header lacked: buffer_in has no unread byte after the header (wcF =   *)
(* rcF). The hypothesis that the first byte of the header is below 128       *)
(* is not made: the code up to the label never looks at it (the test for an  *)
(* SSL 2.0 header comes after the label). The outcome of the header          *)
(* incomplete keeps the rest of the connection (as the statement of the heap *)
(* file: the client and server pointers and the regions cr0 to cr9, in, the  *)
(* status, the version bytes and the keys), and so does the outcome of the   *)
(* failed allocation.                                                        *)
(*                                                                           *)
(* The stack window of the receive callback is a parameter cbw (256 <= cbw), *)
(* as in the statement of the heap file, with the stack region skh + 4368 +  *)
(* cbw, and the outcome of the header incomplete says, as there, that the    *)
(* code S2N_ERR_IO_BLOCKED is only reported with the errno 11 (EAGAIN) of    *)
(* the callback in (eloc,4).                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_heap_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_full_record"; "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__header_in__high_water_mark";
   "s2n_connection__header_in_data"];;

(* The point at s2n_read_full_record + 88 as the statement for the driver    *)
(* gives it (the registers and the stack are not claimed)                    *)

let rfp_pat_rt = `rt:int64`;;

let rfp_min_label (s1:term) (m:term) : term =
  rfh_at s1 (vsubst [m,`m:num`]
   `read PC s = word(pc + s2n_read_full_record + 88) /\
    read (memory :> bytes32 ssl2) s = word 0 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__header_in__read_cursor))) s = word 0 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__header_in__write_cursor))) s = word 5 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__header_in__high_water_mark))) s = word 5 /\
    read (memory :> bytelist(word_add conn
           (word s2n_connection__header_in_data),5)) s =
    CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__in__read_cursor))) s = ic /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__in__write_cursor))) s = ic /\
    read (memory :> bytes64(word_add conn
           (word s2n_connection__wire_bytes_in))) s = word_add wb (word m) /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__read_closed))) s = rcl /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__buffer_in__alloced))) s = bfl /\
    (?rcF wcF hF.
       read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__read_cursor))) s = word rcF /\
       read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__write_cursor))) s =
       word wcF /\
       read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__high_water_mark))) s =
       word hF /\
       val(bhwm:int32) <= hF /\ rcF <= wcF /\ wcF <= hF /\
       hF <= val(bsize1:int32) /\
       (val(hwc:int32) < 5 ==> rcF = 5) /\
       (~bit 21 (cfl:int32) /\ ~(m = 0) ==> wcF = rcF) /\
       wcF - rcF = (val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m)
                   - 5 /\
       read (memory :> bytelist(word_add (bd:int64) (word rcF),wcF - rcF))
            s =
       SUB_LIST(5,(val hwc + (val bwc - val brc) + m) - 5)
        (APPEND hb (APPEND ub (SUB_LIST(0,m) ((inp:num->byte list)
                                              (st:num))))))`);;

(* The statement, from the label and the frame of the paths that reach it:   *)
(* the statement of the driver (above) or the statement of the proof, which  *)
(* has all the state at the label and a frame without the whole connection   *)

let rfp_build (mk_label:term->term->term) (mk_frame:term->term) : term =
  let stmt = S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
  in
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 then failwith "rfp: not an ensures statement" else
  let s0,preb = dest_abs(el 1 args) and s1,postb = dest_abs(el 2 args) in
  (* ---- the precondition: the facts of the allocator and the registers *)
  let new_pre = map (rfh_at s0)
   [`read (memory :> bytes32(word_add conn
        (word s2n_connection__buffer_in__blob__allocated))) s = ball`;
    `read (memory :> bytes8(word_add conn
        (word s2n_connection__buffer_in__blob__growable))) s = bg`;
    `read (memory :> bytes64(word(pc + got_malloc))) s = fm`;
    `read (memory :> bytes64(word(pc + got_free))) s = ff`;
    `read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
     word(pc + s2n_mem_malloc_no_mlock_impl)`;
    `read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
     word(pc + s2n_mem_free_no_mlock_impl)`;
    `read (memory :> bytes8(word(pc + data_initialized))) s = word 1`;
    `read X19 s = x19_0`; `read X20 s = x20_0`; `read X21 s = x21_0`;
    `read X22 s = x22_0`; `read X23 s = x23_0`; `read X29 s = x29_0`;
    `(heap_repr:H->armstate->bool) (h:H) (s:armstate)`;
    `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
         (live (h:H))`] in
  let pre' = mk_abs(s0,list_mk_conj(conjuncts preb @ new_pre @
                                    map (rfh_at s0) rfh_new_ghost_pre)) in
  (* ---- the hypotheses: no room for len, the shapes, the allocator *)
  let hcs = conjuncts hyp in
  let drops =
   [`~(bdata:int64 = word 0)`;
    `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`;
    `(val(brc:int32) + 5) - val(hwc:int32) + val(len:int16) <=
     val(bsize:int32)`;
    `~bit 0 (ifl:byte)`] in
  let hcs1 = filter (fun t -> not(mem t drops)) hcs in
  if length hcs1 <> length hcs - 4 then
    failwith "rfp: the hypotheses on the room were not found" else
  (* the code before the label never looks at the first byte of the header
     (the test for an SSL 2.0 header comes after the label) *)
  let hcs1 = filter (fun t -> t <> `~bit 7 (t:byte)`) hcs1 in
  let hcs2 = map (rfh_drop_elems
    (fun e -> e = rfh_pat_bsize_pair)) hcs1 in
  let new_hyp = [
    `allocator_model regions align (heap_repr:H->armstate->bool) live alloc
       free`;
    `malloc_contract fm ea el ev skh regions (heap_repr:H->armstate->bool)
       live alloc`;
    `free_contract ff ea el ev skh regions (heap_repr:H->armstate->bool)
       live free`;
    `alloc (h:H) 16384 = (pb:int64,h1:H)`;
    `bdata:int64 = word 0
     ==> bsize:int32 = word 0 /\ ball:int32 = word 0 /\ ~bit 2 (bfl:byte) /\
         bit 1 bfl /\ val(hwc:int32) < 5`;
    `~(bdata:int64 = word 0)
     ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
         val(bsize:int32) <= val ball /\
         val bdata + val bsize < 2 EXP 64 /\ 5 <= val bsize`;
    `256 <= cbw`;
    `val(hwc:int32) < 5 ==> val(brc:int32) = val hwc`;
    `bd:int64 = (if bdata:int64 = word 0 then pb else bdata)`;
    `bsize1:int32 = (if bdata:int64 = word 0 then word 16384
                     else (bsize:int32))`;
    `ALLPAIRS nonoverlapping
      [word 0:int64,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       ea,el; word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; p,s2n_crypto_parameters_size; ka,kl;
       cfg,s2n_config_size; io,iol; eloc,4; rt,1; ssl2,4]
      regions`] in
  let hcs3 = map (fun t ->
    if is_imp t && lhand t = `~(recvf:int64 = word 0)` then
      rfc_map (fun u -> u = `256`) (fun _ -> rfh_cbw) t
    else t) hcs2 in
  let hyp' = list_mk_conj(hcs3 @ new_hyp) in
  (* ---- the postcondition: the outcomes of the codes statement that
     return before the header is complete, and the point after it *)
  let pcs = conjuncts postb in
  let isvc = find is_cond pcs in
  let isvb,(thn,els) = dest_cond isvc in
  let m,elsb = dest_exists els in
  let ecs = conjuncts elsb in
  let sel = find is_cond ecs in
  let c1,(b1,_) = dest_cond sel in
  let rc_f = rfh_at s1
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s`
  and wc_f = rfh_at s1
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s` in
  let blocked = rfh_at s1
   `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
    word S2N_ERR_IO_BLOCKED
    ==> read (memory :> bytes32 eloc) s = word 11` in
  let b1' = mk_conj(rfh_set rc_f `word w:int32`
                      (rfh_set wc_f `word w:int32` b1),
                    list_mk_conj [blocked; rfh_at s1 rfh_kept_tm;
                                  vsubst [m,`m:num`]
                                    (rfh_at s1 rfh_c1_tm)]) in
  let ret = rfh_at s1
   `read PC s = returnaddress /\ read SP s = stackpointer /\
    read X30 s = returnaddress /\ read X29 s = x29_0 /\ read X19 s = x19_0 /\
    read X20 s = x20_0 /\ read X21 s = x21_0 /\ read X22 s = x22_0 /\
    read X23 s = x23_0 /\ read (memory :> bytes32 ssl2) s = word 0` in
  let label = mk_label s1 m in
  let heap_isv = rfh_at s1
   `heap_repr (h:H) s /\
    ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
        (live (h:H))` in
  let alloc_br = rfh_at s1
   `read X0 s = word 0xffffffff /\
    read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
    word S2N_ERR_ALLOC /\
    heap_repr (h1:H) s /\ live h1 = live (h:H) /\
    ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
        (live h) /\
    read (memory :> bytes64(word_add conn
           (word s2n_connection__buffer_in))) s = word 0 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__buffer_in__blob__size))) s = word 0 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__buffer_in__blob__allocated))) s = word 0 /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__buffer_in__blob__growable))) s = bg /\
    read (memory :> bytes(io,iol)) s = st` in
  let alloc_br = mk_conj(alloc_br,
    mk_conj(rfh_at s1 rfh_kept_tm,rfh_at s1 rfh_alloc_tm)) in
  let heap_ok = rfh_at s1
   `(if bdata:int64 = word 0 then
       heap_repr (h1:H) s /\ live h1 = CONS (pb:int64,16384) (live (h:H)) /\
       read (memory :> bytes64(word_add conn
              (word s2n_connection__buffer_in))) s = pb /\
       read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__blob__size))) s =
       word 16384 /\
       read (memory :> bytes32(word_add conn
              (word s2n_connection__buffer_in__blob__allocated))) s =
       word 16384 /\
       bit 0 (read (memory :> bytes8(word_add conn
              (word s2n_connection__buffer_in__blob__growable))) s)
     else heap_repr (h:H) s /\
          read (memory :> bytes64(word_add conn
                 (word s2n_connection__buffer_in))) s = bdata /\
          read (memory :> bytes32(word_add conn
                 (word s2n_connection__buffer_in__blob__size))) s = bsize /\
          read (memory :> bytes32(word_add conn
                 (word s2n_connection__buffer_in__blob__allocated))) s =
          ball /\
          read (memory :> bytes8(word_add conn
                 (word s2n_connection__buffer_in__blob__growable))) s = bg) /\
    ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
        (FILTER (\b. ~(b = (bdata:int64,val(ball:int32)))) (live (h:H)))` in
  let inner = mk_cond(c1,mk_conj(ret,b1'),label) in
  let mpart = list_mk_exists([m;`w:num`],
    list_mk_conj(map (fun t -> if t = sel then inner else t) ecs)) in
  let els2 = mk_cond(`bdata:int64 = word 0 /\ pb:int64 = word 0`,
                     mk_conj(ret,alloc_br),mk_conj(heap_ok,mpart)) in
  let isvc' = mk_cond(isvb,
    mk_conj(rfh_at s1 `read PC s = returnaddress /\
                       read (memory :> bytes32 ssl2) s = word 0`,
            mk_conj(thn,heap_isv)),
    els2) in
  let keep = filter (fun t -> t <> isvc &&
    not(is_eq t && lhand t = rfh_at s1 `read PC s`) &&
    not(is_eq t && lhand t = rfh_at s1 `read (memory :> bytes32 ssl2) s`))
    pcs in
  let post' = mk_abs(s1,list_mk_conj(isvc' :: keep)) in
  (* ---- the frame *)
  let frame' = rfc_map
   (fun t -> is_comb t && is_const(rator t) &&
             fst(dest_const(rator t)) = "MAYCHANGE" &&
             can (find_term (fun u -> u = rfh_pat_bdata)) t)
   (fun t ->
      let es = rfh_drop_elems
        (fun e -> can (find_term (fun u -> u = rfh_pat_bdata)) e ||
                  can (find_term (fun u -> u = rfh_pat_idata)) e ||
                  can (find_term (fun u -> u = rfp_pat_rt)) e) t in
      mk_comb(mk_comb(seq_const,
                      `MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP]`),
              es))
   (el 3 args) in
  let frame' = rfh_add_regions seq_const frame' in
  let frame'' = mk_frame frame' in
  let body = mk_imp(hyp',list_mk_comb(c,[el 0 args; pre'; post'; frame''])) in
  let body = rfc_map (fun t -> t = rfh_pat_stack) (fun _ -> rfh_new_stack)
   body in
  (* the 28 bytes at 1668 of the statement of the codes file cover the blob
     of buffer_in: only the 4 bytes before it remain *)
  let body = rfc_map
   (fun t -> t = `memory :> bytes(word_add (conn:int64) (word 1668),28)`)
   (fun _ -> `memory :> bytes(word_add (conn:int64) (word 1668),4)`) body in
  let body = rfh_drop_conj (rfh_cr4_lhs s0)
               (rfh_drop_conj (rfh_cr4_lhs s1) body) in
  let fv = frees body in
  let vs' = filter (fun v -> mem v fv) vs in
  let nv = subtract fv vs' in
  list_mk_forall(vs' @ nv,body);;

let S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rfp_build rfp_min_label (fun f -> f);;

let () =
  if frees S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_FULL_RECORD_PREFIX_..._STMT";;

let S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
