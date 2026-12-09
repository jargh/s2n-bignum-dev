(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image, as in      *)
(* s2n_read_full_record_codes_spec.ml (whose statement it extends: the       *)
(* error code of every failing outcome), for the states that the handshake   *)
(* driver reaches and that the statement of that file excludes: the FIRST    *)
(* call of a connection (buffer_in empty, so that the first receive          *)
(* allocates its buffer, and the stuffer in alloced but empty), a            *)
(* RESUMPTION after a blocked read of a fragment (the stuffer in is the view *)
(* of the bytes received so far), and a buffer_in with no room after its     *)
(* read cursor (its unread bytes are compacted to the start). The allocator  *)
(* is the one of the drivers' statements (regions, align, heap_repr, live,   *)
(* alloc, free, and the contracts malloc_contract and free_contract of       *)
(* utils/alloc_contract.ml; the memory callbacks are the no-mlock            *)
(* implementations and the byte data_initialized is 1), as in                *)
(* s2n_recv_buffer_in_heap_spec.ml, whose theorem the proof uses for every   *)
(* receive.                                                                  *)
(*                                                                           *)
(* The precondition differs from that of the statement of the codes file as  *)
(* follows (the variables of that statement keep their meaning).             *)
(*                                                                           *)
(*  - buffer_in is in shape A (bdata = 0, size = allocated = 0, so brc = bwc *)
(*    = bhwm = 0, growable and not tainted: bit 1 of the flags byte bfl set, *)
(*    bit 2 clear; the header is not complete, hwc < 5, and len <= 16384) or *)
(*    in shape B (an owned block (bdata,ball) in live h with bsize <= ball,  *)
(*    bdata + bsize < 2^64, 5 <= bsize and len <= bsize). The room of the    *)
(*    statement of the codes file ((brc + 5) - hwc + len <= bsize) is not    *)
(*    assumed: if the bytes needed do not fit after the read cursor, the     *)
(*    code compacts the unread bytes (s2n_stuffer_shift) and the room that   *)
(*    remains is that of the whole buffer. A record longer than the buffer   *)
(*    (len > bsize, which needs a growth of the buffer) is not covered: it   *)
(*    is an exit class of the model of the peer. The block that the first    *)
(*    receive allocates in shape A, pb (alloc h 16384 = (pb,h1)), does not   *)
(*    end at 2^64: pb + 16384 < 2^64, as bdata + bsize < 2^64 in shape B.    *)
(*  - the stuffer in is not alloced (bit 0 of its flags ifl clear), or it is *)
(*    alloced and empty (idata = 0, isize = 0 and its allocated size iall =  *)
(*    0). Its cursors are ir (read) and iw (write), with ir <= iw <= ihwm.   *)
(*    The bytes of in that are not read yet, avail = iw - ir of them, are    *)
(*    the first avail bytes of the unread bytes of buffer_in after the       *)
(*    rewind that the code makes (s2n_stuffer_rewind_read(buffer_in,         *)
(*    avail)): the read cursor of buffer_in is brc, avail <= brc, the        *)
(*    unread bytes of buffer_in from brc - avail are ub (avail bytes of the  *)
(*    view of in followed by the bytes after the read cursor), and the       *)
(*    record is not complete in in (avail = 0 or avail < len). When the      *)
(*    header is not complete (hwc < 5) in is empty (ir = iw) and the read   *)
(*    cursor of buffer_in is brc = hwc. The data of in                      *)
(*    is inside the block of buffer_in (a view) or empty.                    *)
(*                                                                           *)
(* The postcondition differs as follows. The stream is hb (the header bytes  *)
(* in header_in), then ub, then what the callback delivers; the number ucnt  *)
(* of the bytes of ub is (bwc - brc) + avail, in place of bwc - brc. The     *)
(* cursors of buffer_in after the call are not those of the statement of the *)
(* codes file (the compaction may have moved the bytes, once for the header  *)
(* and once for the fragment): the position off of the first byte of the     *)
(* fragment in the block (the data of in is bd + off, bd = pb, the block     *)
(* that the first receive has allocated, in shape A and bdata in shape B;    *)
(* off + len is the read cursor of buffer_in if the record is complete), the *)
(* write cursor and the high water mark are given by existential values     *)
(* related to the bytes that the stream has beyond the header (the high      *)
(* water mark by bhwm <= hF and the write cursor <= hF <= bsize1, where     *)
(* bsize1 is 16384 in shape A and bsize in shape B). A first receive that    *)
(* fails to allocate gives the error S2N_ERR_ALLOC (result -1, no bytes      *)
(* received, buffer_in as it was, the live blocks of h kept, heap_repr in    *)
(* the state h1 of the allocator after its call with live h1 = live h). In   *)
(* shape A otherwise live h1 = CONS (p,16384) (live h), buffer_in is the     *)
(* growable block (p,16384), and heap_repr holds in the state h1; in shape B *)
(* heap_repr holds in the state h. The live blocks other than the block of   *)
(* buffer_in keep their contents cont. On the path of in_status 1 nothing of *)
(* the heap changes.                                                         *)
(*                                                                           *)
(* The frame has the owned regions of the allocator (the blocks of buffer_in *)
(* and of in are inside them) instead of the regions bdata and idata.        *)
(*                                                                           *)
(* Two facts are stated for the sake of the callers and of the proof: the    *)
(* cipher structures cs, ra and c that the record parser reads are apart     *)
(* from the owned regions (the record is decrypted inside the block of       *)
(* buffer_in), and, when buffer_in was an owned block (shape B), the fields  *)
(* of its blob (data, size, allocated size and growable byte) are as they    *)
(* were after every outcome that does not fail to allocate.                  *)
(*                                                                           *)
(* In the outcome of the header incomplete the cursors of buffer_in are both *)
(* bwc + m (the read cursor of buffer_in is brc = hwc, so that the bytes     *)
(* that the header lacks fit after it and nothing is compacted; the bytes    *)
(* of buffer_in are all copied to header_in).                                *)
(*                                                                           *)
(* A failure after a receive (the header incomplete, or the fragment         *)
(* incomplete) keeps the rest of the connection: the client and server       *)
(* pointers cp and spp and the regions cr0 to cr9 of the bytes of the        *)
(* connection outside the fields that the function writes (the regions are   *)
(* those of the success branch; cr3 is the 4 bytes at                        *)
(* s2n_connection__header_in__alloced, before the blob of buffer_in, whose   *)
(* fields the heap part of the postcondition gives; the 3 bytes of padding   *)
(* at the end of the 40 bytes of the stuffer buffer_in, cr4 of the           *)
(* statements of the files before, are not kept: the frames of the callees   *)
(* cover the whole stuffer). The outcome of the header incomplete keeps      *)
(* more: the stuffer in (bytes of it, cin), the status, the version bytes    *)
(* (cv), the sequence number, the MAC state (macv) and the state of AWS-LC;  *)
(* the stuffer in of the outcome of the fragment incomplete is the view of   *)
(* the bytes received, with its high water mark equal to its write cursor    *)
(* and its blob not growable, and header_in as it was after the parse (read  *)
(* cursor 0, write cursor and high water mark 5, its 5 bytes). The outcome  *)
(* of the failed allocation keeps the same                                   *)
(* (cp, spp, cr0 to cr9, in, the status, the version bytes, the sequence     *)
(* number, the MAC state and AWS-LC), the counters wire_bytes_in and         *)
(* read_closed, header_in as it was except for its read cursor (0 after the  *)
(* reread) and buffer_in as it was (empty). The outcomes in which the error  *)
(* blinding is applied (the header rejected, and the record that does not    *)
(* parse, the first disjunct of the complete record) keep the connection     *)
(* except for what the blinding writes: its write timer and delay (in cr0),  *)
(* the bytes of in from its read cursor and the word read_closed with the    *)
(* one after it (in cr8): the ghosts cra, crb and crc are the bytes of cr0   *)
(* and crd those of cr8 that it does not write; cp and spp are kept too     *)
(* (the record parse puts the pointers back whether it succeeds or not).     *)
(* In the outcomes with a complete header (rejected,                         *)
(* fragment incomplete, complete record) the bits 1 to 7 of the byte at      *)
(* s2n_connection__client_hello__legacy_record_version + 1 (the flag         *)
(* record_version_recorded, whose bit 0 the header parse sets) are as they   *)
(* were (the ghost cvb). While the header is incomplete at the start (hwc <  *)
(* 5) the fragment starts at the offset 5 of the block of buffer_in (off =   *)
(* 5) in the outcomes of the fragment incomplete and of the complete record  *)
(* if the block has room for it after the header (5 + len <= bsize1), and at *)
(* 0 (after the compaction of the bytes that are there) if it has not; for   *)
(* hwc = 5 it is the read cursor after the rewind of the view of in, brc -   *)
(* (iw - ir), if the block has room for len bytes after it, and 0 if it has  *)
(* not. When the header parses badly (an established version with a content  *)
(* type outside 20 to 23, or a version that is not the expected one) the     *)
(* stream has the 5 bytes of the header (5 <= hwc + ucnt + m) and, if the    *)
(* receive is not buffered (bit 21 of cfl clear) and bytes were received (m  *)
(* not 0), exactly the 5: the callback is asked only for the bytes that the  *)
(* header lacks.                                                             *)
(*                                                                           *)
(* The flags of buffer_in (the byte at s2n_connection__buffer_in__alloced)   *)
(* and the allocated size and the flags of in (the word at                   *)
(* s2n_connection__in__blob__allocated and the byte at                       *)
(* s2n_connection__in__alloced) are given in the three outcomes that keep    *)
(* the connection except for the blinding and the view of the fragment,      *)
(* together with the AWS-LC region. The header rejected: the flags of        *)
(* buffer_in are bfl, the blob of in (its data and size, the fields at       *)
(* s2n_connection__in and s2n_connection__in__blob__size) is as it was       *)
(* (idata, isize) and its allocated size is iall (the blinding writes only   *)
(* the cursors and the flags byte of in), the flags byte of in is word_and   *)
(* ifl 0xfb (the blinding clears its tainted bit), and the region (ka,kl)    *)
(* has contents am' with the tie rko am' = rko am of the contract of the     *)
(* blinding. The fragment incomplete: the flags of buffer_in are word_or bfl *)
(* 4 (the view of the fragment marks it), and in is a view (no allocated     *)
(* size, flags 0). The record that does not parse (the blinding after a      *)
(* failed parse, or no blinding after a failed parse of the type of a        *)
(* decrypted record): the flags of buffer_in are word_or bfl 4, in is the    *)
(* view of the fragment as it was set up before the parse (data bd + off,    *)
(* size len, allocated size 0), the flags byte of in is 0 (the blinding      *)
(* clears the tainted bit that the parse sets) or 4 (no blinding), and the   *)
(* region (ka,kl) has contents am' that come from am by the frame of the     *)
(* parse (s2n_hmac_frame for the null cipher, aead_frame for an AEAD: both   *)
(* keep the decoder ko) to some am1, and then by the blinding with the tie   *)
(* rko am' = rko am1 (am' = am1 without blinding).                           *)
(*                                                                           *)
(* The stack window of the receive callback is a parameter cbw (with         *)
(* 256 <= cbw): the callback contract s2n_recv_contract_of1 is at the        *)
(* window cbw, and the stack region of the statement is skh + 4368 + cbw     *)
(* bytes (skh + 4624 for cbw = 256). A receive that does not complete (the   *)
(* header incomplete, or the fragment incomplete) leaves the errno of the    *)
(* callback in (eloc,4) when its code is S2N_ERR_IO_BLOCKED: the code is     *)
(* IO_BLOCKED only if read (memory :> bytes32 eloc) s = word 11 (EAGAIN).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_free0_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_shift_spec.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_malloc"; "got_free"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "s2n_mem_malloc_no_mlock_impl";
   "s2n_mem_free_no_mlock_impl"; "S2N_ERR_ALLOC";
   "s2n_connection__buffer_in__blob__allocated";
   "s2n_connection__buffer_in__blob__growable";
   "s2n_connection__in__blob__allocated"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark"];;

(* ------------------------------------------------------------------------- *)
(* Term surgery on the statement of the codes file.                          *)
(* ------------------------------------------------------------------------- *)

(* The elements of the list literals of a term that satisfy p are dropped    *)

let rec rfh_drop_elems (p:term->bool) (t:term) : term =
  match t with
    Comb(l,r) ->
      if is_list t then
        let es = dest_list t in
        if exists p es then
          mk_list(filter (fun e -> not(p e)) es,type_of(hd es))
        else mk_comb(rfh_drop_elems p l,rfh_drop_elems p r)
      else mk_comb(rfh_drop_elems p l,rfh_drop_elems p r)
  | Abs(v,b) -> mk_abs(v,rfh_drop_elems p b)
  | _ -> t;;

(* The equations of a term with the left side lhs get the right side rhs'    *)

let rec rfh_set (lhs:term) (rhs':term) (t:term) : term =
  if is_eq t && lhand t = lhs then mk_eq(lhs,rhs') else
  match t with
    Comb(l,r) -> mk_comb(rfh_set lhs rhs' l,rfh_set lhs rhs' r)
  | Abs(v,b) -> mk_abs(v,rfh_set lhs rhs' b)
  | _ -> t;;

let rfh_at s tm = vsubst [s,`s:armstate`] tm;;

(* The owned regions of the allocator at the end of a frame (a right-nested  *)
(* chain of components)                                                      *)

let rfh_regions_tm = `MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

let rec rfh_add_regions (seq:term) (f:term) : term =
  match f with
    Comb(Comb(Const(",,",_),a),b) ->
      mk_comb(mk_comb(seq,a),rfh_add_regions seq b)
  | _ -> mk_comb(mk_comb(seq,f),rfh_regions_tm);;

(* the sequential composition of frames *)

let seq_const = rator(rator `MAYCHANGE [X18] ,, MAYCHANGE [X19]`);;

(* The equation of a term with the left side lhs is dropped from the        *)
(* conjunctions that contain it (a conjunct that is such an equation)       *)

let rec rfh_drop_conj (lhs:term) (t:term) : term =
  match t with
    Comb(Comb(Const("/\\",_),a),b) ->
      if is_eq a && lhand a = lhs then rfh_drop_conj lhs b
      else if is_eq b && lhand b = lhs then rfh_drop_conj lhs a
      else mk_conj(rfh_drop_conj lhs a,rfh_drop_conj lhs b)
  | Comb(l,r) -> mk_comb(rfh_drop_conj lhs l,rfh_drop_conj lhs r)
  | Abs(v,b) -> mk_abs(v,rfh_drop_conj lhs b)
  | _ -> t;;

(* The 3 bytes at s2n_connection__buffer_in + 37 (cr4) are padding of the    *)
(* 40 bytes of the stuffer buffer_in, which the frames of the callees (the   *)
(* heap theorems) may write: they are not kept                               *)

let rfh_cr4_lhs s =
  rfh_at s `read (memory :> bytes(word_add conn (word 1709),3)) s`;;

(* The rest of the connection, which the outcomes that return after a       *)
(* receive keep (the frames of the callees are precise there): the client   *)
(* and server pointers and the bytes of the connection outside the fields   *)
(* that the function writes (cr3 is the 4 bytes before the blob of          *)
(* buffer_in)                                                               *)

let rfh_kept_tm =
  `read (memory :> bytes64(word_add conn (word s2n_connection__client))) s =
    cp /\
    read (memory :> bytes64(word_add conn (word s2n_connection__server))) s =
    spp /\
    read (memory :> bytes(conn,576)) s = cr0 /\
    read (memory :> bytes(word_add conn (word 592),1032)) s = cr1 /\
    read (memory :> bytes(word_add conn (word 1629),27)) s = cr2 /\
    read (memory :> bytes(word_add conn (word 1668),4)) s = cr3 /\
    read (memory :> bytes(word_add conn (word 1752),40)) s = cr5 /\
    read (memory :> bytes(word_add conn (word 1796),300)) s = cr6 /\
    read (memory :> bytes(word_add conn (word 2104),16)) s = cr7 /\
    read (memory :> bytes(word_add conn (word 2124),1461)) s = cr8 /\
    read (memory :> bytes(word_add conn (word 3587),693)) s = cr9`;;

(* The outcome of the header incomplete keeps more: the stuffer in, the     *)
(* status, the version bytes, the keys and the MAC state (new ghosts cin,   *)
(* cv and macv in the precondition), and says what the callbacks and the    *)
(* stuffers did to the cursors and to the counter of the bytes received     *)

let rfh_c1_tm =
  `read (memory :> bytes(word_add conn (word s2n_connection__in),40)) s =
   cin /\
   read (memory :> bytes32(word_add conn (word s2n_connection__in_status))) s =
   isv /\
   read (memory :> bytes(word_add conn (word 3585),2)) s = cv /\
   read (memory :> bytelist(seqp,8)) s = seq /\
   read (memory :> bytes(mac,432)) s = macv /\
   read (memory :> bytes(ka,kl)) s = am /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__read_cursor))) s = word 0 /\
   (?hh. val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m <= hh /\
         hh <= 5 /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__header_in__high_water_mark))) s =
         word hh) /\
   (?hq. w <= hq /\ hq <= val(bsize1:int32) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__buffer_in__high_water_mark))) s =
         word hq) /\
   w = val(bwc:int32) + m /\
   read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s = bfl /\
   read (memory :> bytes64(word_add conn
          (word s2n_connection__wire_bytes_in))) s = word_add wb (word m)`;;

(* The outcome of the fragment incomplete (the stuffer in is the view of the *)
(* bytes received so far: not kept) keeps the status, the keys and the MAC  *)
(* state, and says the same about the counter and the high water mark       *)

let rfh_c3_tm =
  `read (memory :> bytes32(word_add conn (word s2n_connection__in_status))) s =
   isv /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__read_cursor))) s = word 0 /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__write_cursor))) s = word 5 /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__high_water_mark))) s = word 5 /\
   read (memory :> bytelist(word_add conn
          (word s2n_connection__header_in_data),5)) s =
   CONS (t:byte) (APPEND (tls_u16 (v:int16)) (tls_u16 (len:int16))) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__high_water_mark))) s =
   word((val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m) - 5) /\
   ~bit 0 (read (memory :> bytes8(word_add conn
          (word s2n_connection__in__blob__growable))) s) /\
   read (memory :> bytelist(seqp,8)) s = seq /\
   read (memory :> bytes(mac,432)) s = macv /\
   read (memory :> bytes(ka,kl)) s = am /\
   (?hq. off + ((val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m) - 5)
         <= hq /\
         hq <= val(bsize1:int32) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__buffer_in__high_water_mark))) s =
         word hq) /\
   read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s =
   word_or bfl (word 4) /\
   read (memory :> bytes64(word_add conn
          (word s2n_connection__wire_bytes_in))) s = word_add wb (word m)`;;

(* The outcomes in which the error blinding is applied (the header          *)
(* rejected, the record that does not parse) keep the connection except for *)
(* what the blinding writes: its write timer and delay (8 bytes at 104 and  *)
(* at 120, in cr0 of the other outcomes), the bytes of in from its read     *)
(* cursor, and read_closed with the word after it (2120 to 2127, the first  *)
(* 4 bytes of cr8): the new ghosts cra, crb, crc (cr0 without the 16 bytes  *)
(* of the timer and the delay) and crd (cr8 without its first 4 bytes). The *)
(* pointers cp and spp are kept too (with rfh_kept_hd_tm below, which the   *)
(* record that does not parse also uses)                                    *)

let rfh_kept_bl_tm =
  `read (memory :> bytes(conn,104)) s = cra /\
   read (memory :> bytes(word_add conn (word 112),8)) s = crb /\
   read (memory :> bytes(word_add conn (word 128),448)) s = crc /\
   read (memory :> bytes(word_add conn (word 592),1032)) s = cr1 /\
   read (memory :> bytes(word_add conn (word 1629),27)) s = cr2 /\
   read (memory :> bytes(word_add conn (word 1668),4)) s = cr3 /\
   read (memory :> bytes(word_add conn (word 1752),40)) s = cr5 /\
   read (memory :> bytes(word_add conn (word 1796),300)) s = cr6 /\
   read (memory :> bytes(word_add conn (word 2104),16)) s = cr7 /\
   read (memory :> bytes(word_add conn (word 2128),1457)) s = crd /\
   read (memory :> bytes(word_add conn (word 3587),693)) s = cr9`;;

let rfh_kept_hd_tm =
  `read (memory :> bytes64(word_add conn (word s2n_connection__client))) s =
   cp /\
   read (memory :> bytes64(word_add conn (word s2n_connection__server))) s =
   spp /\
   read (memory :> bytes(conn,104)) s = cra /\
   read (memory :> bytes(word_add conn (word 112),8)) s = crb /\
   read (memory :> bytes(word_add conn (word 128),448)) s = crc /\
   read (memory :> bytes(word_add conn (word 592),1032)) s = cr1 /\
   read (memory :> bytes(word_add conn (word 1629),27)) s = cr2 /\
   read (memory :> bytes(word_add conn (word 1668),4)) s = cr3 /\
   read (memory :> bytes(word_add conn (word 1752),40)) s = cr5 /\
   read (memory :> bytes(word_add conn (word 1796),300)) s = cr6 /\
   read (memory :> bytes(word_add conn (word 2104),16)) s = cr7 /\
   read (memory :> bytes(word_add conn (word 2128),1457)) s = crd /\
   read (memory :> bytes(word_add conn (word 3587),693)) s = cr9`;;

(* The record version byte at s2n_connection__client_hello__legacy_record_  *)
(* version + 1 (the flag record_version_recorded: bit 0) is only changed in *)
(* its bit 0 by a header that is complete in the call (ghost cvb: its       *)
(* value at the start)                                                      *)

let rfh_ver_tm =
  `!i. 1 <= i /\ i < 8
       ==> (bit i (read (memory :> bytes8(word_add conn (word 3586))) s) <=>
            bit i (cvb:byte))`;;

(* The flags of buffer_in and of in, and the region of AWS-LC, after the    *)
(* blinding (the header rejected, the record that does not parse) or the    *)
(* view of the fragment (the fragment incomplete)                           *)

let rfh_dw_bad_tm =
  `read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s = (bfl:byte) /\
   read (memory :> bytes64(word_add conn
          (word s2n_connection__in))) s = (idata:int64) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__size))) s = (isize:int32) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__allocated))) s = (iall:int32) /\
   read (memory :> bytes8(word_add conn
          (word s2n_connection__in__alloced))) s =
   word_and (ifl:byte) (word 0xfb) /\
   (?am'. read (memory :> bytes(ka:int64,kl:num)) s = am' /\
          (rko:num->R) am' = rko (am:num))`;;

let rfh_dw_frag_tm =
  `read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s =
   word_or (bfl:byte) (word 4) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__allocated))) s = word 0 /\
   read (memory :> bytes8(word_add conn
          (word s2n_connection__in__alloced))) s = word 0`;;

let rfh_dw_cfail_tm =
  `read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s =
   word_or (bfl:byte) (word 4) /\
   read (memory :> bytes64(word_add conn
          (word s2n_connection__in))) s =
   word_add (bd:int64) (word(off:num)) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__size))) s = word_zx(len:int16) /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__allocated))) s = word 0 /\
   (read (memory :> bytes8(word_add conn
           (word s2n_connection__in__alloced))) s = word 0 \/
    read (memory :> bytes8(word_add conn
           (word s2n_connection__in__alloced))) s = word 4) /\
   (?am'. read (memory :> bytes(ka:int64,kl:num)) s = am' /\
          ?am1. (c:int64 = word(pc + data_s2n_null_cipher)
                 ==> s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
                      (ko:num->K) (am:num) [(ictx:int64); (octx:int64)] am1) /\
                (~(c = word(pc + data_s2n_null_cipher))
                 ==> aead_frame (aeadv:num->int64->(num#byte list)option)
                      (blkv:num->int64->num option)
                      (cipv:num->int64->C option) ko am {(actx:int64)} {} {}
                      am1) /\
                (rko:num->R) am' = rko am1)`;;

(* While the header is incomplete (hwc < 5, and then brc = hwc), the        *)
(* fragment starts at the offset 5 of the block of buffer_in if the block   *)
(* has room for it after the header (5 + len <= bsize1), and at 0 (after    *)
(* the compaction of the bytes that are there) if it has not. When the      *)
(* header is complete at the start (hwc = 5) it starts at the read cursor   *)
(* after the rewind of the bytes of in, brc - (iw - ir), if the block has   *)
(* room for the fragment after it, and at 0 if it has not                   *)

let rfh_offpos_tm =
  `(val(hwc:int32) < 5
    ==> (5 + val(len:int16) <= val(bsize1:int32) ==> off = 5) /\
        (~(5 + val len <= val bsize1) ==> off = 0)) /\
   (val hwc = 5
    ==> ((val(brc:int32) - (val(iw:int32) - val(ir:int32))) + val len <=
         val bsize1 ==> off = val brc - (val iw - val ir)) /\
        (~((val brc - (val iw - val ir)) + val len <= val bsize1)
         ==> off = 0))`;;

(* The outcome of the failed allocation (the first receive of an empty      *)
(* buffer_in, shape A) keeps all of the connection but the stuffers that    *)
(* the code touches before the call: header_in has its read cursor 0 after  *)
(* the reread, buffer_in is as it was (empty), and the counters are as they *)
(* were                                                                     *)

let rfh_alloc_tm =
  `read (memory :> bytes(word_add conn (word s2n_connection__in),40)) s =
   cin /\
   read (memory :> bytes32(word_add conn (word s2n_connection__in_status))) s =
   isv /\
   read (memory :> bytes(word_add conn (word 3585),2)) s = cv /\
   read (memory :> bytelist(seqp,8)) s = seq /\
   read (memory :> bytes(mac,432)) s = macv /\
   read (memory :> bytes(ka,kl)) s = am /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__read_cursor))) s = word 0 /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__write_cursor))) s = hwc /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__header_in__high_water_mark))) s = hhwm /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s = word 0 /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s = word 0 /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__high_water_mark))) s = word 0 /\
   read (memory :> bytes8(word_add conn
          (word s2n_connection__buffer_in__alloced))) s = bfl /\
   read (memory :> bytes64(word_add conn
          (word s2n_connection__wire_bytes_in))) s = wb /\
   read (memory :> bytes32(word_add conn
          (word s2n_connection__read_closed))) s = rcl`;;

(* the ghosts of the new facts of the precondition *)

let rfh_new_ghost_pre =
 [`read (memory :> bytes(word_add conn (word s2n_connection__in),40)) s =
   cin`;
  `read (memory :> bytes(word_add conn (word 3585),2)) s = cv`;
  `read (memory :> bytes8(word_add conn (word 3586))) s = cvb`;
  `read (memory :> bytes(mac,432)) s = macv`;
  `read (memory :> bytes(conn,104)) s = cra`;
  `read (memory :> bytes(word_add conn (word 112),8)) s = crb`;
  `read (memory :> bytes(word_add conn (word 128),448)) s = crc`;
  `read (memory :> bytes(word_add conn (word 2128),1457)) s = crd`];;

let rfh_pat_bdata = `bdata:int64`;;
let rfh_pat_idata = `idata:int64`;;
let rfh_pat_bsize_pair = `(bdata:int64,val(bsize:int32))`;;
let rfh_pat_ucnt = `val(bwc:int32) - val(brc:int32)`;;
let rfh_pat_off = `(val(brc:int32) + 5) - val(hwc:int32)`;;
let rfh_pat_stack = `(word_sub (stackpointer:int64) (word 4624),4624)`;;
let rfh_new_stack =
  `(word_sub (stackpointer:int64) (word(skh + 4368 + cbw)),skh + 4368 + cbw)`;;
let rfh_cbw = `cbw:num`;;
let rfh_ucnt_tm = `ucnt:num`;;
let rfh_off_tm = `off:num`;;

let S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let stmt = S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
  in
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 then failwith "rfh: not an ensures statement" else
  let s0,preb = dest_abs(el 1 args) and s1,postb = dest_abs(el 2 args) in
  (* ---- the precondition: the in cursors, the unread bytes of buffer_in
     from the rewound cursor, and the facts of the allocator *)
  let in_rc = rfh_at s0
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__in__read_cursor))) s`
  and in_wc = rfh_at s0
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__in__write_cursor))) s`
  and ub_old = rfh_at s0
   `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                             val(bwc:int32) - val brc)) s`
  and ub_new = rfh_at s0
   `read (memory :> bytelist(word_add bdata
            (word(val(brc:int32) - (val(iw:int32) - val(ir:int32)))),
            (val(bwc:int32) - val brc) + (val iw - val ir))) s` in
  let pcs = conjuncts preb in
  let pcs1 = map (fun t ->
    if is_eq t && lhand t = in_rc then mk_eq(in_rc,`ir:int32`)
    else if is_eq t && lhand t = in_wc then mk_eq(in_wc,`iw:int32`)
    else if is_eq t && lhand t = ub_old then mk_eq(ub_new,rand t)
    else t) pcs in
  if length (filter (fun t -> is_eq t && lhand t = ub_new) pcs1) <> 1 ||
     length (filter (fun t -> is_eq t && rand t = `ir:int32`) pcs1) <> 1
  then failwith "rfh: the facts of the precondition were not found" else
  let new_pre = map (rfh_at s0)
   [`read (memory :> bytes32(word_add conn
        (word s2n_connection__buffer_in__blob__allocated))) s = ball`;
    `read (memory :> bytes8(word_add conn
        (word s2n_connection__buffer_in__blob__growable))) s = bg`;
    `read (memory :> bytes32(word_add conn
        (word s2n_connection__in__blob__allocated))) s = iall`;
    `read (memory :> bytes64(word(pc + got_malloc))) s = fm`;
    `read (memory :> bytes64(word(pc + got_free))) s = ff`;
    `read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
     word(pc + s2n_mem_malloc_no_mlock_impl)`;
    `read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
     word(pc + s2n_mem_free_no_mlock_impl)`;
    `read (memory :> bytes8(word(pc + data_initialized))) s = word 1`;
    `(heap_repr:H->armstate->bool) (h:H) (s:armstate)`;
    `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
         (live (h:H))`] in
  let pre' = mk_abs(s0,list_mk_conj(pcs1 @ new_pre @
                                    map (rfh_at s0) rfh_new_ghost_pre)) in
  (* ---- the hypotheses: the room and the regions of buffer_in and in are
     replaced by the shapes, the resumption and the allocator *)
  let hcs = conjuncts hyp in
  let drops = map (fun t -> t)
   [`~(bdata:int64 = word 0)`;
    `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`;
    `(val(brc:int32) + 5) - val(hwc:int32) + val(len:int16) <=
     val(bsize:int32)`;
    `~bit 0 (ifl:byte)`] in
  let hcs1 = filter (fun t -> not(mem t drops)) hcs in
  if length hcs1 <> length hcs - 4 then
    failwith "rfh: the hypotheses on the room were not found" else
  let hcs2 = map (rfh_drop_elems
    (fun e -> e = rfh_pat_bsize_pair)) hcs1 in
  (* the contract of the receive callback is at the window cbw (a parameter) *)
  let hcs3 = map (fun t ->
    if is_imp t && lhand t = `~(recvf:int64 = word 0)` then
      rfc_map (fun u -> u = `256`) (fun _ -> rfh_cbw) t
    else t) hcs2 in
  let new_hyp = [
    `allocator_model regions align (heap_repr:H->armstate->bool) live alloc
       free`;
    `malloc_contract fm ea el ev skh regions (heap_repr:H->armstate->bool)
       live alloc`;
    `free_contract ff ea el ev skh regions (heap_repr:H->armstate->bool)
       live free`;
    `alloc (h:H) 16384 = (pb:int64,h1:H)`;
    `val(pb:int64) + 16384 < 2 EXP 64`;
    `val(ir:int32) <= val(iw:int32) /\ val iw <= val(ihwm:int32)`;
    `val(iw:int32) - val(ir:int32) <= val(brc:int32)`;
    `val(iw:int32) - val(ir:int32) = 0 \/
     val(iw:int32) - val(ir:int32) < val(len:int16)`;
    `val(hwc:int32) < 5 ==> ir:int32 = iw`;
    `val(hwc:int32) < 5 ==> val(brc:int32) = val hwc`;
    `bit 0 (ifl:byte) ==> idata:int64 = word 0 /\ isize:int32 = word 0 /\
                          iall:int32 = word 0`;
    `~(val(isize:int32) = 0)
     ==> contained (idata:int64,val isize) (bdata:int64,val(ball:int32))`;
    `bdata:int64 = word 0
     ==> bsize:int32 = word 0 /\ ball:int32 = word 0 /\ ~bit 2 (bfl:byte) /\
         bit 1 bfl /\ val(hwc:int32) < 5 /\ val(len:int16) <= 16384`;
    `~(bdata:int64 = word 0)
     ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
         val(bsize:int32) <= val ball /\
         val bdata + val bsize < 2 EXP 64 /\ 5 <= val bsize /\
         val(len:int16) <= val bsize`;
    `256 <= cbw`;
    `bd:int64 = (if bdata:int64 = word 0 then pb else bdata)`;
    `bsize1:int32 = (if bdata:int64 = word 0 then word 16384
                     else (bsize:int32))`;
    `ucnt:num = (val(bwc:int32) - val(brc:int32)) +
                (val(iw:int32) - val(ir:int32))`;
    `ALLPAIRS nonoverlapping
      [word 0:int64,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       ea,el; word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; p,s2n_crypto_parameters_size; ka,kl;
       cfg,s2n_config_size; io,iol; eloc,4; rt,1; ssl2,4]
      regions`;
    `ALLPAIRS nonoverlapping
      [cs:int64,s2n_cipher_suite_size; ra:int64,s2n_record_algorithm_size;
       c:int64,s2n_cipher_size]
      regions`] in
  let hyp' = list_mk_conj(hcs3 @ new_hyp) in
  (* ---- the postcondition *)
  let pcs = conjuncts postb in
  let isvc = find is_cond pcs in
  let isvb,(thn,els) = dest_cond isvc in
  let m,elsb = dest_exists els in
  let ecs = conjuncts elsb in
  let sel = find is_cond ecs in
  let c1,(b1,rest1) = dest_cond sel in
  let c2,(b2,rest2) = dest_cond rest1 in
  let c3,(b3,b4) = dest_cond rest2 in
  let rc_f = rfh_at s1
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s`
  and wc_f = rfh_at s1
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s`
  and hwm_f = rfh_at s1
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__buffer_in__high_water_mark))) s` in
  let fin = `(off:num) + ((val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                          + m) - 5)` in
  let fin = vsubst [m,`m:num`] fin in
  let wcf = mk_comb(`word:num->int32`,fin) in
  (* a blocked receive has the errno of the callback EAGAIN (11) *)
  let blocked = rfh_at s1
   `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
    word S2N_ERR_IO_BLOCKED
    ==> read (memory :> bytes32 eloc) s = word 11` in
  (* the outcomes that return after a receive keep the rest of the connection
     (the frames of the callees are precise there) *)
  let kept = rfh_at s1 rfh_kept_tm in
  (* when the header parses badly, the bytes received are those that the
     header needed (more only if the receive is buffered) *)
  let hdrm = vsubst [m,`m:num`]
   `5 <= val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m /\
    (~bit 21 (cfl:int32) /\ ~(m = 0)
     ==> val hwc + (val bwc - val brc) + m = 5)` in
  let c1x = vsubst [m,`m:num`] (rfh_at s1 rfh_c1_tm)
  and c3x = vsubst [m,`m:num`] (rfh_at s1 rfh_c3_tm) in
  let b1' = mk_conj(rfh_set rc_f `word w:int32`
                      (rfh_set wc_f `word w:int32` b1),
                    list_mk_conj [blocked; kept; c1x]) in
  let ver = rfh_at s1 rfh_ver_tm in
  let b2' = mk_conj(b2,list_mk_conj [hdrm; rfh_at s1 rfh_kept_hd_tm; ver;
                                     rfh_at s1 rfh_dw_bad_tm]) in
  let b3' = mk_conj(rfh_set rc_f wcf (rfh_set wc_f wcf b3),
                    list_mk_conj [blocked; kept; c3x; ver; rfh_offpos_tm;
                                  rfh_at s1 rfh_dw_frag_tm]) in
  let b4' = rfh_set hwm_f `word hF:int32` (rfh_set wc_f wcf b4) in
  (* the record that does not parse (the first disjunct of the outcome with
     the decrypted record) keeps what the blinding does not write *)
  let x0m1 = rfh_at s1 `read X0 s = word 0xffffffff` in
  let kbl = rfh_at s1 rfh_kept_hd_tm in
  let dwc = rfh_at s1 rfh_dw_cfail_tm in
  let b4' = rfc_map
   (fun t -> is_disj t && is_conj(lhand t) && lhand(lhand t) = x0m1 &&
             is_exists(rand t))
   (fun t -> mk_disj(mk_conj(lhand t,mk_conj(kbl,dwc)),rand t)) b4' in
  let b4' = mk_conj(b4',mk_conj(ver,rfh_offpos_tm)) in
  let extra34 = vsubst [m,`m:num`]
   `off + ((val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m) - 5) <=
    val(bsize1:int32)` in
  let extra4 = vsubst [m,`m:num`]
   `val(bhwm:int32) <= hF /\
    off + ((val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + m) - 5) <=
    hF /\ hF <= val(bsize1:int32)` in
  let sel' = mk_cond(c1,b1',
              mk_cond(c2,b2',
               mk_cond(c3,mk_conj(extra34,b3'),
                       mk_conj(extra34,mk_conj(extra4,b4'))))) in
  let ecs' = map (fun t -> if t = sel then sel' else t) ecs in
  let els' =
    list_mk_exists([m;`off:num`;`hF:num`;`w:num`],list_mk_conj ecs') in
  (* global replacements in the else part: bdata is bd, the first byte of the
     fragment is at off, and bwc - brc is ucnt *)
  let r1 = vsubst [`bd:int64`,`bdata:int64`] in
  let r23 = rfc_map (fun t -> t = rfh_pat_ucnt) (fun _ -> rfh_ucnt_tm) o
            rfc_map (fun t -> t = rfh_pat_off) (fun _ -> rfh_off_tm) in
  let thn' = r1 thn and els'' = r23 (r1 els') in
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
  let els3 = mk_cond(`bdata:int64 = word 0 /\ pb:int64 = word 0`,
                     alloc_br,mk_conj(heap_ok,els'')) in
  let isvc' = mk_cond(isvb,mk_conj(thn',heap_isv),els3) in
  let post' = mk_abs(s1,list_mk_conj(map (fun t -> if t = isvc then isvc'
                                          else t) pcs)) in
  (* ---- the frame: the owned regions in place of those of buffer_in and in *)
  let frame' = rfc_map
   (fun t -> is_comb t && is_const(rator t) &&
             fst(dest_const(rator t)) = "MAYCHANGE" &&
             can (find_term (fun u -> u = rfh_pat_bdata)) t)
   (fun t ->
      let es = rfh_drop_elems
        (fun e -> can (find_term (fun u -> u = rfh_pat_bdata)) e ||
                  can (find_term (fun u -> u = rfh_pat_idata)) e) t in
      es)
   (el 3 args) in
  let frame' = rfh_add_regions seq_const frame' in
  let body = mk_imp(hyp',list_mk_comb(c,[el 0 args; pre'; post'; frame'])) in
  let body = rfc_map (fun t -> t = rfh_pat_stack) (fun _ -> rfh_new_stack)
   body in
  (* the 28 bytes at 1668 of the statement of the codes file cover the blob
     of buffer_in, which the heap says: only the 4 bytes before it remain *)
  let body = rfc_map
   (fun t -> t = `memory :> bytes(word_add (conn:int64) (word 1668),28)`)
   (fun _ -> `memory :> bytes(word_add (conn:int64) (word 1668),4)`) body in
  let body = rfh_drop_conj (rfh_cr4_lhs s0)
               (rfh_drop_conj (rfh_cr4_lhs s1) body) in
  let fv = frees body in
  let vs' = filter (fun v -> mem v fv) vs in
  let nv = subtract fv vs' in
  list_mk_forall(vs' @ nv,body);;

let () =
  if frees S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_FULL_RECORD_HEAP_..._STMT";;

let S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
