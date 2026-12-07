(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_write(conn, ct, in) in the image writes the bytes data of the  *)
(* struct s2n_blob at in (data pointer bd, 32-bit size LENGTH data) as one   *)
(* record (RFC 8446, 5) of the content type ct into the output stuffer out   *)
(* of the struct s2n_connection at conn. It puts a one-entry struct iovec    *)
(* (base bd, 64-bit length LENGTH data) in its frame and calls               *)
(* s2n_record_writev(conn, ct, iov, 1, 0, LENGTH data). If that fails, the   *)
(* result is -1. If it returns a number of bytes other than LENGTH data (the *)
(* data do not fit in one record), the error                                 *)
(* S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE is reported and the result is -1; the   *)
(* record of the first bytes then stays in out. Otherwise the result is 0.   *)
(*                                                                           *)
(* s2n_record_writev, which protects and frames records, is proved in        *)
(* s2n_record_writev_spec.ml for TLS 1.3 with kernel TLS off. Here it is     *)
(* given by the contract s2n_record_write_writev_contract2_gcc13_O2 below, a *)
(* hypothesis of the statement, which that theorem meets (the lemma of       *)
(* s2n_contracts_discharged_writev.ml). It replaces the abstract contract    *)
(* s2n_record_write_writev_contract_gcc13_O2, still defined below for the    *)
(* users that have not been restated: that one lets s2n_record_writev fail   *)
(* for lack of room, takes the record and the next state of the record layer *)
(* to be uninterpreted functions of the bytes of one region, and leaves out  *)
(* that the AEAD region of AWS-LC changes, so that the theorem of the        *)
(* function does not imply it.                                               *)
(*                                                                           *)
(* The record view of the connection conn (the bytes of the connection from  *)
(* 4 to out, at 1752) has the contents cv1; the record layer outside the     *)
(* connection is the 8-byte sequence number at sa (inside the crypto         *)
(* parameters p of the writing side, which the content type ct selects: the  *)
(* initial parameters for change_cipher_spec, those of the client or of the *)
(* server by the mode otherwise) with contents sv, whose records are rcd sv  *)
(* and whose next state is nxt sv, and the AEAD context of AWS-LC (a region  *)
(* (ka,kl) with contents m). Called with an iovec of the bytes x, an offset  *)
(* offs and a length len, the function either fails (-1), or takes the k =   *)
(* MIN len mx bytes SUB_LIST(offs,k) x, appends the record rcd sv ct of them *)
(* at the write cursor of out (see the statement of the contract for the     *)
(* values, TLS 1.3, no kernel TLS, a null or AEAD cipher) and returns k.     *)
(*                                                                           *)
(* The statement assumes, besides what the contract says, that conn is not   *)
(* NULL, that the buffer of out is allocated and holds a valid stuffer with  *)
(* room for the largest record that the data can make, and that the regions  *)
(* are separate. It uses 48 bytes of stack for its frame and 4096 more for   *)
(* s2n_record_writev.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_write"; "s2n_record_writev"; "s2n_connection_size";
   "s2n_connection__client"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "libs2n_data"; "libs2n_data_size";
   "got_memmove"; "got_memset"; "S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE"];;

(* ------------------------------------------------------------------------- *)
(* The first contract of s2n_record_writev at f for the struct               *)
(* s2n_connection at conn with the record view (cv1,cv2,cv3), the largest    *)
(* payload mx, the record layer (sa,sl) and the functions rcd (the bytes of  *)
(* a record) and nxt (the next state of the record layer): called with conn  *)
(* in x0, the content type ct in the low byte of w1, an array iov of one     *)
(* struct iovec (base idata, length LENGTH x, the bytes x at idata) in x2,   *)
(* the count 1 in w3, the offset offs in x4 and the number len of bytes to   *)
(* write in x5, it returns -1, or MIN len mx with the record written as      *)
(* described above. It uses at most n bytes of stack.                        *)
(*                                                                           *)
(* It is superseded by s2n_record_write_writev_contract2_gcc13_O2 below,     *)
(* which the theorem of s2n_record_writev meets: this one is abstract (rcd   *)
(* and nxt are free, and the AEAD region of AWS-LC is not in its frame), and *)
(* the users that have not been restated yet (the lite contract of           *)
(* s2n_sendv_with_offset_impl_spec.ml) still take it as a hypothesis.        *)
(* ------------------------------------------------------------------------- *)

let s2n_record_write_writev_contract_gcc13_O2 = new_definition
 `s2n_record_write_writev_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64)
    (cv1:num) (cv2:num) (cv3:num) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) <=>
  0 < mx /\ mx < 2 EXP 16 /\
  !ct iov idata x offs len odata osize orc owc sv returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(odata = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          odata,val osize; sa,sl; iov,16; idata,LENGTH x] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     PAIRWISE nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl] /\
     ALLPAIRS nonoverlapping [iov,16; idata,LENGTH x]
         [tlsb,libs2n_tls_size;
          word_add conn (word s2n_connection__client),16;
          word_add conn (word s2n_connection__out__write_cursor),8;
          odata,val osize; sa,sl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = iov /\ read W3 s = word 1 /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes64 iov) s = idata /\
               read (memory :> bytes64(word_add iov (word 8))) s =
               word(LENGTH x) /\
               read (memory :> bytelist(idata,LENGTH x)) s = x /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word(MIN len mx) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc +
                LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) s =
                rcd sv ct (SUB_LIST(offs,MIN len mx) x) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(offs,MIN len mx) x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl)])`;;


(* The names of the fields and of the objects that the new definitions use. *)
let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__mode";
   "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version"; "s2n_connection__initial";
   "s2n_connection__server"; "s2n_connection__handshake__handshake_type";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_config_size"; "s2n_config__send_buffer_size_override";
   "s2n_crypto_parameters_size"; "s2n_crypto_parameters__client_key";
   "s2n_crypto_parameters__server_key";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_session_key__evp_aead_ctx"; "s2n_cipher_suite_size";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm_size";
   "s2n_record_algorithm__hmac_alg"; "s2n_record_algorithm__flags";
   "s2n_cipher_size"; "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "s2n_cipher__io__aead__encrypt"; "s2n_cipher__io__stream__encrypt";
   "data_s2n_null_cipher"; "got_s2n_null_cipher";
   "data_s2n_unknown_protocol_version"; "got_s2n_unknown_protocol_version";
   "got_EVP_AEAD_CTX_seal"; "s2n_stream_cipher_null_endecrypt"];;

(* ------------------------------------------------------------------------- *)
(* The context of a call of s2n_record_writev for the content type ct: what  *)
(* the contract below takes as given about the connection and about the      *)
(* functions of the record layer. It is the first conjunct of the contract   *)
(* (the lemma of s2n_contracts_discharged_writev.ml has it as hypothesis).   *)
(*                                                                           *)
(*  - the largest payload mx of a record is positive and below 2^16, and     *)
(*    the value s2n_record_writev_payload_gcc13_O2 of the 16-bit maximum     *)
(*    fragment length mfl, the override ovr of the configuration and the     *)
(*    handshake type htype (the function reports an error for mfl 0 and for  *)
(*    an override that leaves no room for the overhead);                     *)
(*  - p is the crypto parameters of the writing side for ct                  *)
(*    (s2n_record_writev_params_gcc13_O2: the initial ones ip for            *)
(*    change_cipher_spec, otherwise those of the client cp if the mode is 1  *)
(*    and of the server spp if not); the 8-byte sequence number is at sa     *)
(*    (the length sl is 8), the implicit IV at ivp and the session key at    *)
(*    keyp, all inside p; the pointers cp, spp, p, cs (the cipher suite of   *)
(*    p) and ra (its record algorithm, with the flags flg) are not NULL;     *)
(*  - the cipher c of ra is either the null cipher of the image (bit 2 of    *)
(*    flg clear; change_cipher_spec always has it) or an AEAD cipher: bit 2  *)
(*    of flg set and bit 0 clear, the type cty 2, the sizes fiv 12, riv 0    *)
(*    and tag 16 (fixed_iv_size, record_iv_size and tag_size), the           *)
(*    algorithm a not 0 and the encrypt function encf, which meets           *)
(*    s2n_record_writev_encrypt_contract_gcc13_O2 for the primitive SEAL     *)
(*    and AWS-LC's region (ka,kl);                                           *)
(*  - rcd and nxt are, for the content type ct, the record that the          *)
(*    function writes and the next sequence number: rcd sv ct d is           *)
(*    s2n_record_writev_record_gcc13_O2 of the data d, with the 8 bytes of   *)
(*    sv (in memory order) as the sequence number, the IV ivb and the        *)
(*    version byte spv, and nxt sv ct d is the number of the 8 bytes of the  *)
(*    sequence number plus 1 (in network order, RFC 8446, 5.3).              *)
(* ------------------------------------------------------------------------- *)
let s2n_record_write_writev_ctx2_gcc13_O2 = new_definition
 `s2n_record_write_writev_ctx2_gcc13_O2
    (pc:num) (tga:int64) (slf:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (ct:byte) (ovr:int32) (mfl:int16) (htype:int32) (mode:int32)
    (spv:byte) (ip:int64) (cp:int64) (spp:int64) (p:int64) (cs:int64)
    (ra:int64) (c:int64) (flg:int32) (cty:int32) (fiv:byte) (riv:byte)
    (tag:byte) (ivp:int64) (ivb:byte list) (keyp:int64) (encf:int64) (a:num)
    (k:byte list) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) <=>
    0 < mx /\ mx < 2 EXP 16 /\
    mx = s2n_record_writev_payload_gcc13_O2 mfl ovr htype /\
    s2n_record_writev_params_gcc13_O2 ct mode ip cp spp = p /\
    s2n_record_writev_own_gcc13_O2 mode p
      s2n_crypto_parameters__client_sequence_number
      s2n_crypto_parameters__server_sequence_number = sa /\ sl = 8 /\
    s2n_record_writev_own_gcc13_O2 mode p
      s2n_crypto_parameters__client_implicit_iv
      s2n_crypto_parameters__server_implicit_iv = ivp /\
    s2n_record_writev_own_gcc13_O2 mode p
      s2n_crypto_parameters__client_key
      s2n_crypto_parameters__server_key = keyp /\
    ~(cp = word 0) /\ ~(spp = word 0) /\ ~(p = word 0) /\ ~(cs = word 0) /\
    ~(ra = word 0) /\
    (~(c = word(pc + data_s2n_null_cipher))
     ==> s2n_record_writev_encrypt_contract_gcc13_O2 encf 3568 pc tga slf
           tlsb ea el ev ka kl aeadv blkv cipv ko SEAL /\
         bit 2 flg /\ ~bit 0 flg /\ ~(a = 0) /\ cty = word 2 /\
         fiv = word 12 /\ riv = word 0 /\ tag = word 16) /\
    (c = word(pc + data_s2n_null_cipher) ==> ~bit 2 flg) /\
    (ct = word 20 ==> c = word(pc + data_s2n_null_cipher)) /\
    (!sv d. rcd sv ct d =
            s2n_record_writev_record_gcc13_O2
              (c = word(pc + data_s2n_null_cipher)) SEAL a k ivb
              (bytelist_of_num 8 sv) spv ct d) /\
    (!sv d. nxt sv ct d =
            num_of_bytelist(tls_uint 8 (tls_num(bytelist_of_num 8 sv) + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* The fields of the crypto parameters p that the function uses lie inside p *)
(* and apart from each other: the sequence number (8 bytes at sa), the       *)
(* implicit IV (12 bytes at ivp), the AEAD context pointer of the session    *)
(* key (8 bytes at keyp + 8) and the pointer to the cipher suite (8 bytes at *)
(* p). They follow from the ties of the context, and are a conjunct of the   *)
(* contract so that its users can show the frame regions apart from what     *)
(* they keep.                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_record_write_writev_fields2_gcc13_O2 = new_definition
 `s2n_record_write_writev_fields2_gcc13_O2
    (p:int64) (sa:int64) (ivp:int64) (keyp:int64) <=>
    contained (sa,8) (p,s2n_crypto_parameters_size) /\
    contained (ivp,12) (p,s2n_crypto_parameters_size) /\
    contained (word_add keyp (word s2n_session_key__evp_aead_ctx),8)
              (p,s2n_crypto_parameters_size) /\
    nonoverlapping (sa,8) (ivp,12) /\
    nonoverlapping (sa,8)
      (word_add keyp (word s2n_session_key__evp_aead_ctx),8) /\
    nonoverlapping (ivp,12)
      (word_add keyp (word s2n_session_key__evp_aead_ctx),8) /\
    nonoverlapping (p,8) (sa,8) /\ nonoverlapping (p,8) (ivp,12) /\
    nonoverlapping (p,8)
      (word_add keyp (word s2n_session_key__evp_aead_ctx),8)`;;

(* ------------------------------------------------------------------------- *)
(* The corrected contract of s2n_record_writev at f, which the theorem of    *)
(* s2n_record_writev_spec.ml meets (TLS 1.3, kernel TLS off, the null cipher *)
(* or an AEAD cipher; s2n_contracts_discharged_writev.ml). It keeps the      *)
(* shape of s2n_record_write_writev_contract_gcc13_O2 above (the view cv1,   *)
(* mx, rcd, nxt, sa and sl) and adds what the function needs, which a caller *)
(* must have:                                                                *)
(*                                                                           *)
(*  - the context (the lemma has its conjuncts as hypotheses):               *)
(*    s2n_record_write_writev_ctx2_gcc13_O2 above;                           *)
(*  - for each call, as hypotheses of the contract: TLS 1.3 (the byte        *)
(*    actual_protocol_version is 34, a fact about the state) and kernel TLS  *)
(*    off (bit 17 of the 32-bit flags word cfl is clear), both properties    *)
(*    of the connection; the AEAD context of the key in AWS-LC's state m     *)
(*    (aeadv m actx is SOME(a,k)) for an AEAD cipher; and room, a property   *)
(*    of the output stuffer: the record of the MIN len mx bytes of data      *)
(*    fits in the buffer (val owc + MIN len mx plus 5 bytes of header for    *)
(*    the null cipher, 22 for an AEAD cipher, is at most val osize), with    *)
(*    the cursors of out valid. The function does not reallocate out, nor    *)
(*    test for an iovec that wraps around the end of the address space; the  *)
(*    statement assumes the data are readable and the regions separate, as   *)
(*    the theorem does.                                                      *)
(*                                                                           *)
(* The postcondition says what changes: the result is -1 (the theorem says   *)
(* which error, in terms of the connection; here a caller needs not know),   *)
(* or MIN len mx and then the view cv1 is restored (the pointers client and  *)
(* server, which the function swaps for change_cipher_spec, are put back),   *)
(* the record rcd sv ct of the data is written at the write cursor of out    *)
(* and the cursor advanced past it, the sequence number is nxt sv ct of      *)
(* them, and the AEAD region of AWS-LC has changed (aead_frame: only the     *)
(* context actx, which keeps its algorithm a and key k). The frame is the    *)
(* stack window of 4096 bytes, the thread-local block, the two pointers, the *)
(* write cursor and high water mark of out, the free bytes of its buffer,    *)
(* the sequence number and AWS-LC's region. cv2 and cv3, the other parts of  *)
(* the record view of the old contract, need not be mentioned: the function  *)
(* does not write the bytes of the connection that the frame does not name.  *)
(* ------------------------------------------------------------------------- *)

let s2n_record_write_writev_contract2_gcc13_O2 = new_definition
 `s2n_record_write_writev_contract2_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (mmf:int64) (slf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (conn:int64) (ct:byte) (cfg:int64) (ovr:int32) (mfl:int16)
    (htype:int32) (mode:int32) (spv:byte) (ip:int64) (cp:int64) (spp:int64)
    (p:int64) (cs:int64) (ra:int64) (c:int64) (flg:int32) (cty:int32)
    (fiv:byte) (riv:byte) (tag:byte) (ivp:int64) (ivb:byte list)
    (keyp:int64) (actx:int64) (encf:int64) (a:num) (k:byte list)
    (cv1:num) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) <=>
  s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
    aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
    flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl /\
  s2n_record_write_writev_fields2_gcc13_O2 p sa ivp keyp /\
  !iov idata x offs len cfl odata osize orc owc sv m returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ~(conn = word 0) /\ ~(iov = word 0) /\ ~(odata = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val idata + LENGTH x <= 2 EXP 64 /\
     (offs < LENGTH x ==> ~(idata = word 0)) /\
     val owc + MIN len mx +
     (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <= val osize /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val odata + val owc + 5 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x; odata,val osize] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 4096),4096; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; iov,16; idata,LENGTH x] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; iov,16; idata,LENGTH x]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = iov /\ read W3 s = word 1 /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes64 iov) s = idata /\
               read (memory :> bytes64(word_add iov (word 8))) s =
               word(LENGTH x) /\
               read (memory :> bytelist(idata,LENGTH x)) s = x /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes32(word_add cfg
                      (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word(MIN len mx) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc + LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) s =
                rcd sv ct (SUB_LIST(offs,MIN len mx) x) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(offs,MIN len mx) x) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                      (~(c = word(pc + data_s2n_null_cipher))
                       ==> aeadv m' actx = SOME(a,k)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ct b bd data odata osize orc owc sv cv1 mx rcd nxt sa sl cfl cfg ovr
   mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv tag ivp ivb keyp
   actx encf a k m ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer tga mmf slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp spp
      p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd
      nxt sa sl /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ~(conn = word 0) /\ ~(odata = word 0) /\ LENGTH data < 2 EXP 32 /\
     val bd + LENGTH data <= 2 EXP 64 /\
     (0 < LENGTH data ==> ~(bd = word 0)) /\
     val owc + MIN (LENGTH data) mx +
     (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <= val osize /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val odata + val owc + 5 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4144),4144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; b,24;
          bd,LENGTH data; odata,val osize] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 4144),4144; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; b,24;
          bd,LENGTH data; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; b,24;
          bd,LENGTH data] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; b,24;
          bd,LENGTH data] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; b,24; bd,LENGTH data] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; b,24; bd,LENGTH data]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = b /\
               read (memory :> bytes64 b) s = bd /\
               read (memory :> bytes32(word_add b (word 8))) s =
               word(LENGTH data) /\
               read (memory :> bytelist(bd,LENGTH data)) s = data /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes32(word_add cfg
                      (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc +
                LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH data) mx) data)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct
                             (SUB_LIST(0,MIN (LENGTH data) mx) data))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct
                               (SUB_LIST(0,MIN (LENGTH data) mx) data)))) s =
                rcd sv ct (SUB_LIST(0,MIN (LENGTH data) mx) data) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(0,MIN (LENGTH data) mx) data) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                      (~(c = word(pc + data_s2n_null_cipher))
                       ==> aeadv m' actx = SOME(a,k))) /\
                (if LENGTH data <= mx then read X0 s = word 0
                 else
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                        s = word S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4144),4144);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)])`;;

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
