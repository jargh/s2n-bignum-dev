(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_write_vector_size(reservation) in the image completes a       *)
(* variable-length vector (RFC 8446, 3.4) begun by s2n_stuffer_reserve: in   *)
(* the bytes reserved, it writes the number of bytes written to the stuffer  *)
(* after them. With the struct s2n_stuffer_reservation at reservation as in  *)
(* s2n_stuffer_write_reservation_spec.ml (the stuffer st, the write cursor   *)
(* rwc and the length len of the reserved bytes) and the fields of the       *)
(* stuffer as there: it calls s2n_stuffer_reservation_validate, which        *)
(* reports S2N_ERR_NULL if reservation or st is NULL and S2N_ERR_SAFETY if   *)
(* the reserved bytes are not between the read and write cursors, and        *)
(* returns -1 if that fails; otherwise it calls                              *)
(* s2n_stuffer_write_reservation(reservation, wc - rwc - len), which stores  *)
(* that number n in network byte order in the len reserved bytes, the bytes  *)
(* tls_uint len n of common/tls13.ml, and returns 0 if it succeeds and -1    *)
(* otherwise: it reports S2N_ERR_SIZE_MISMATCH if len is more than 4 or n    *)
(* does not fit in len bytes, and S2N_ERR_NULL if len is not zero and the    *)
(* data pointer of the blob is NULL. The cursors and the high water mark end *)
(* unchanged. It uses 32 bytes of stack for its frame and 224 more for its   *)
(* callees.                                                                  *)
(*                                                                           *)
(* For a vector with a length of 2 bytes, begun by                           *)
(* s2n_stuffer_reserve_uint16 at the write cursor rwc (which reserves 2      *)
(* bytes, so that len is 2) and followed by bytes l written at rwc + 2, so   *)
(* that the write cursor is rwc + 2 + LENGTH l: the result is 0 if LENGTH l  *)
(* < 2 EXP 16, and the bytes of the blob from rwc to the write cursor are    *)
(* then tls_vector 2 l, by S2N_STUFFER_WRITE_VECTOR_SIZE_TLS_VECTOR below.   *)
(*                                                                           *)
(* As for s2n_stuffer_write_reservation, the statement assumes the           *)
(* invariants of a valid stuffer that the code needs.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reservation_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_reservation_spec.ml";;

let S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!reservation st rwc len bdata bsize rc wc hwm pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 256),256))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(reservation = word 0)
      ==> ALL (nonoverlapping (reservation,13))
           [word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size] /\
          (~(st = word 0)
           ==> val wc <= val hwm /\ val hwm <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (st,40))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1;
                 word_sub stackpointer (word 256),256;
                 tlsb,libs2n_tls_size; ea,el; bdata,val bsize;
                 reservation,13] /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word_sub stackpointer (word 256),256;
                 reservation,13]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_vector_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = reservation /\
               read (memory :> bytes64 reservation) s = st /\
               read (memory :> bytes32(word_add reservation (word 8))) s =
               rwc /\
               read (memory :> bytes8(word_add reservation (word 12))) s =
               len /\
               read (memory :> bytes64 st) s = bdata /\
               read (memory :> bytes32(word_add st (word 8))) s = bsize /\
               read (memory :> bytes32(word_add st (word 24))) s = rc /\
               read (memory :> bytes32(word_add st (word 28))) s = wc /\
               read (memory :> bytes32(word_add st (word 32))) s = hwm /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if reservation = word 0 \/ st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rwc + val len \/ val rwc < val rc then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read (memory :> bytes32(word_add st (word 28))) s = wc /\
                  read (memory :> bytes32(word_add st (word 32))) s = hwm /\
                  (if 4 < val len \/
                      2 EXP (8 * val len) <= val wc - val rwc - val len
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SIZE_MISMATCH
                   else if ~(len = word 0) /\ bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytelist
                            (word_add bdata (word(val rwc)),val len)) s =
                     tls_uint (val len) (val wc - val rwc - val len))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 256),256)] ,,
           (if reservation = word 0 \/ st = word 0 \/
               val wc < val rwc + val len \/ val rwc < val rc
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if 4 < val len \/
                    2 EXP (8 * val len) <= val wc - val rwc - val len
            then MAYCHANGE [memory :> bytes(word_add st (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val rwc)),
                                            val len);
                            memory :> bytes(word_add st (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* A vector from its parts: if the len bytes at rwc in the blob (those of    *)
(* the reservation) are the size tls_uint len (val wc - val rwc - val len)   *)
(* that the statement above gives, and the bytes after them up to the write  *)
(* cursor wc are l, then the bytes from rwc to wc are tls_vector len l. A    *)
(* caller gets the second fact from the writers called between              *)
(* s2n_stuffer_reserve and this function, and from the frame of this         *)
(* function, which changes only the reserved bytes of the blob.              *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_VECTOR_SIZE_TLS_VECTOR = prove
 (`!(bdata:int64) (rwc:int32) (len:byte) (wc:int32) l s.
     val wc = val rwc + val len + LENGTH l /\
     read (memory :> bytelist(word_add bdata (word(val rwc)),val len)) s =
     tls_uint (val len) (val wc - val rwc - val len) /\
     read (memory :> bytelist(word_add bdata (word(val rwc + val len)),
                              LENGTH l)) s = l
     ==> read (memory :> bytelist(word_add bdata (word(val rwc)),
                                  val wc - val rwc)) s =
         tls_vector (val len) l`,
  let append = prove
   (`!m (a:int64) n s.
       read (memory :> bytelist(a,m + n)) s =
       APPEND (read (memory :> bytelist(a,m)) s)
              (read (memory :> bytelist(word_add a (word m),n)) s)`,
    INDUCT_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
                APPEND; WORD_ADD_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REWRITE_TAC[ADD1; ADD_SYM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `(r + n + l) - r = n + l`; append] THEN
  REWRITE_TAC[ADD_SUB2] THEN
  ASM_REWRITE_TAC[tls_vector; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;
