(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_parse(stuffer, list) in the image: the decoding of a   *)
(* block of extensions (RFC 8446, 4.2) from the struct s2n_stuffer at        *)
(* stuffer (as in s2n_stuffer_init_spec.ml) into the table of the struct     *)
(* s2n_parsed_extensions_list at list. The bytes l of the stuffer between    *)
(* its read and write cursors are decoded by s2n_get_extension_list_gcc13_O2 *)
(* below: if fewer than 2 bytes are left, there are no extensions and        *)
(* nothing is read; otherwise the block is a vector of extensions with a     *)
(* length of 2 bytes, as tls_get_extensions 0 (2 EXP 16 - 1) of              *)
(* common/tls13.ml decodes it, whose supported types (those of the 21        *)
(* extensions that s2n-tls implements, whose internal ids are their indexes  *)
(* in s2n_supported_extensions_gcc13_O2) must be distinct; the types of      *)
(* other extensions are ignored and may repeat.                              *)
(*                                                                           *)
(* The table (704 bytes) has an entry of 32 bytes for each of the 21 ids:    *)
(* the struct s2n_blob of the data of the extension at 0 (as in              *)
(* s2n_blob_init_spec.ml), its 16-bit type at 24, its 16-bit wire index at   *)
(* 26 (its position among the supported extensions of the block) and the     *)
(* processed flag in bit 0 of the byte at 28; then the blob of the whole     *)
(* block at 672 and the 16-bit number of supported extensions at 696. The    *)
(* function first fills the 21 entries with zeros (by memset through the     *)
(* PLT), reads the length of the block (taking 0 if fewer than 2 bytes are   *)
(* left, after an error report by s2n_stuffer_read_uint16), takes the bytes  *)
(* of the block from the stuffer with s2n_stuffer_raw_read and points the    *)
(* blob of the block at them; then, with a stuffer of its own over the       *)
(* block, it reads each extension (its type, its length and its data) and,   *)
(* for a supported type, fails if the entry of its id has data already and   *)
(* otherwise fills it in, the data pointing into the block. The result is 0  *)
(* if the bytes are decoded, with the read cursor after the block and the    *)
(* tainted flag of the stuffer set (by s2n_stuffer_raw_read), and the table  *)
(* as s2n_parsed_extensions_list_gcc13_O2 below describes it. Otherwise the  *)
(* result is -1 and the error is S2N_ERR_NULL for a NULL stuffer or list,    *)
(* S2N_ERR_DUPLICATE_EXTENSION if the block starts with well-formed          *)
(* extensions in which a supported type repeats (the function stops at the   *)
(* first repetition) and S2N_ERR_BAD_MESSAGE otherwise (a block or an        *)
(* extension that does not fit in the bytes). It uses 128 bytes of stack     *)
(* for its frame and 128 more for its callees.                               *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer that the code     *)
(* needs (the read cursor is at most the write cursor, which is at most the  *)
(* size of the blob), that the data of the blob are not NULL and end below   *)
(* the end of the address space (so that the pointers into them are not      *)
(* NULL), that the table does not wrap around the end of the address space,  *)
(* and that the table data_s2n_extension_ianas_to_ids of the library (in its *)
(* writable data) has the ids of the IANA values below 60, as                *)
(* s2n_extension_type_init makes it.                                         *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/\
       s2n_extension_supported_iana_value_to_id_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The internal id of an extension type t: its index in the list of the IANA *)
(* values of the supported extensions, or 21 (the length of the list) for an *)
(* unsupported type.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_index_gcc13_O2 = define
 `s2n_extension_index_gcc13_O2 (t:int16) [] = 0 /\
  s2n_extension_index_gcc13_O2 t (CONS h l) =
    if t = h then 0 else SUC(s2n_extension_index_gcc13_O2 t l)`;;

let s2n_extension_id_gcc13_O2 = new_definition
 `s2n_extension_id_gcc13_O2 t =
    s2n_extension_index_gcc13_O2 t s2n_supported_extensions_gcc13_O2`;;

(* ------------------------------------------------------------------------- *)
(* The decoder of what the function accepts, in the style of common/tls13.ml *)
(* (which s2n_extension_list_parse_proof.ml relates it to): no extensions if *)
(* fewer than 2 bytes are left, and otherwise a block of extensions with any *)
(* length and with distinct supported types. s2n_extension_list_duplicate    *)
(* is the condition for S2N_ERR_DUPLICATE_EXTENSION.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_extensions_distinct_gcc13_O2 = new_definition
 `s2n_extensions_distinct_gcc13_O2 (es:tls_exts) <=>
    PAIRWISE (\x y. ~(x = y))
     (FILTER (\t. MEM t s2n_supported_extensions_gcc13_O2) (MAP FST es))`;;

let s2n_get_extension_list_gcc13_O2 = new_definition
 `s2n_get_extension_list_gcc13_O2 l =
    if LENGTH l < 2 then SOME([]:tls_exts,l)
    else tls_bind (tls_get_extensions 0 (2 EXP 16 - 1) l)
          (\es r. if s2n_extensions_distinct_gcc13_O2 es then SOME(es,r)
                  else NONE)`;;

let s2n_extension_list_duplicate_gcc13_O2 = new_definition
 `s2n_extension_list_duplicate_gcc13_O2 l <=>
    ?b r es t. tls_get_vector 2 0 (2 EXP 16 - 1) l = SOME(b,r) /\
               b = APPEND (tls_list tls_extension es) t /\
               ALL tls_extension_wf es /\
               ~s2n_extensions_distinct_gcc13_O2 es`;;

(* ------------------------------------------------------------------------- *)
(* The table. s2n_parsed_extension_gcc13_O2 p data (t,d) w s: the entry at p *)
(* is for the extension (t,d), whose data are at data, with the wire index   *)
(* w: its blob has the data pointer data, the size LENGTH d, the allocated   *)
(* size 0 and the growable flag false, and the processed flag is false.      *)
(* s2n_parsed_extensions_list_gcc13_O2 list base es s: the table at list is  *)
(* for the extensions es of the block at base, the supported extension at    *)
(* position j being in the entry of its id with its data 4 bytes after the   *)
(* encodings of the extensions before it, and the entries of the ids of no   *)
(* extension being zeros.                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_parsed_extension_gcc13_O2 = define
 `s2n_parsed_extension_gcc13_O2 (p:int64) (data:int64) (t:int16,d:byte list)
                                w s <=>
    read (memory :> bytes64 p) s = data /\
    read (memory :> bytes32(word_add p (word 8))) s = word(LENGTH d) /\
    read (memory :> bytes32(word_add p (word 12))) s = word 0 /\
    ~bit 0 (read (memory :> bytes8(word_add p (word 16))) s) /\
    read (memory :> bytes16(word_add p (word 24))) s = t /\
    read (memory :> bytes16(word_add p (word 26))) s = word w /\
    read (memory :> bytes8(word_add p (word 28))) s = word 0`;;

let s2n_parsed_extensions_list_gcc13_O2 = new_definition
 `s2n_parsed_extensions_list_gcc13_O2 (list:int64) (base:int64) (es:tls_exts)
                                      s <=>
    (!j. j < LENGTH es /\ MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
         ==> s2n_parsed_extension_gcc13_O2
              (word_add list
                (word(32 * s2n_extension_id_gcc13_O2(FST(EL j es)))))
              (word_add base
                (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) +
                      4)))
              (EL j es)
              (LENGTH(FILTER
                (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                (SUB_LIST(0,j) es)))
              s) /\
    (!k. k < 21 /\
         (!j. j < LENGTH es
              ==> ~(s2n_extension_id_gcc13_O2(FST(EL j es)) = k))
         ==> read (memory :> bytes(word_add list (word(32 * k)),32)) s = 0) /\
    read (memory :> bytes64(word_add list (word 672))) s = base /\
    read (memory :> bytes32(word_add list (word 680))) s =
    word(LENGTH(tls_list tls_extension es)) /\
    read (memory :> bytes32(word_add list (word 684))) s = word 0 /\
    ~bit 0 (read (memory :> bytes8(word_add list (word 688))) s) /\
    read (memory :> bytes16(word_add list (word 696))) s =
    word(LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                       es))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer list bdata bsize rc wc fl l pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 256),256))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     (~(stuffer = word 0) /\ ~(list = word 0)
      ==> ~(bdata = word 0) /\ val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\ val list + 704 <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; list,704] /\
          ALL (nonoverlapping (list,704))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_parse) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = list /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
               (if stuffer = word 0 \/ list = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_extension_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if s2n_extension_list_duplicate_gcc13_O2 l
                       then S2N_ERR_DUPLICATE_EXTENSION
                       else S2N_ERR_BAD_MESSAGE)
                else
                  read X0 s = word 0 /\
                  !es r. s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
                         ==> read (memory :> bytes32
                                    (word_add stuffer (word 24))) s =
                             word(val wc - LENGTH r) /\
                             read (memory :> bytes8
                                    (word_add stuffer (word 36))) s =
                             word_or fl (word 4) /\
                             s2n_parsed_extensions_list_gcc13_O2 list
                              (word_add bdata
                                (word(val rc +
                                      (if LENGTH l < 2 then 0 else 2))))
                              es s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE
            [memory :> bytes(list,704);
             memory :> bytes(word_add stuffer (word 24),4);
             memory :> bytes(word_add stuffer (word 36),1);
             memory :> bytes(tlsb,libs2n_tls_size);
             memory :> bytes(word_sub stackpointer (word 256),256)])`;;

let S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
