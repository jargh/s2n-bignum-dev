(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_hashes_new(hashes) in the image, for the pointer v0 to a    *)
(* struct s2n_handshake_hashes at hp: if hp is NULL the error S2N_ERR_NULL   *)
(* is reported, and if v0 is not NULL the error S2N_ERR_SAFETY; the result   *)
(* is then -1. Otherwise a blob in the frame gets a block of 496 bytes (the  *)
(* size of struct s2n_handshake_hashes) from s2n_realloc, which              *)
(* s2n_blob_zero zeroes; if the allocation fails the error is S2N_ERR_ALLOC  *)
(* (from s2n_realloc) and the result -1. Otherwise the block p becomes the   *)
(* pointer at hp, the blob in the frame is cleared (so that the final        *)
(* s2n_free of the blob frees nothing), s2n_hash_new sets up the eight hash  *)
(* states of the block (see s2n_hash_new_spec.ml), each with a new AWS-LC    *)
(* digest context, and s2n_hash_init then gives the seven transcript states  *)
(* their algorithms 1 to 7 and the workspace the algorithm 0 (see            *)
(* s2n_hash_init_spec.ml). If one of these calls fails the result is -1      *)
(* (with S2N_ERR_NULL for a NULL context, S2N_ERR_HASH_INVALID_ALGORITHM if  *)
(* AWS-LC has no object for an algorithm, or S2N_ERR_HASH_INIT_FAILED), and  *)
(* the block stays at hp. Otherwise the result is 0 and the block holds the  *)
(* handshake hashes with no bytes absorbed (s2n_handshake_hashes_gcc13_O2    *)
(* below, with the workspace at the algorithm 0 and ready), with eight new   *)
(* contexts (no relation held at them before), and a zero                    *)
(* transcript_hash_digest; the other contexts keep all their relations and   *)
(* the other objects of AWS-LC are unchanged.                                *)
(*                                                                           *)
(* The allocator is abstract, as in s2n_realloc_spec.ml (whose preconditions *)
(* about the allocation callbacks and the byte initialized this statement    *)
(* has): with alloc h 496 = (p,h1), the allocator is in state h after the    *)
(* error reports of the function and h1 after the allocation, whose live     *)
(* blocks are those of h, and in front of them (p,496) if p is not NULL; the *)
(* live blocks of h keep their contents cont. AWS-LC's region (ka,kl) is     *)
(* apart from the owned regions (a modelling assumption). The function uses  *)
(* 80 bytes of stack for its frame and, below it, the stack of s2n_realloc   *)
(* (sk + 160 bytes, the most of its callees), with sk bytes for the          *)
(* allocator and AWS-LC.                                                     *)
(*                                                                           *)
(* This file also has the layout of struct s2n_handshake_hashes (496 bytes,  *)
(* which offsets.ml does not have; from gen_offsets.py with the structure    *)
(* added): the hash states md5, sha1, sha224, sha256, sha384, sha512 and     *)
(* md5_sha1 (struct s2n_hash_state, 56 bytes each) at 0, 56, ..., 336, so    *)
(* that the state of the algorithm a from 1 to 7 is at 56 * (a - 1), the 48  *)
(* bytes of transcript_hash_digest at 392 and the hash state hash_workspace  *)
(* at 440; and the representation of the handshake hashes, for the AWS-LC    *)
(* region with contents m and its relation of digest contexts mdr            *)
(* (crypto_contracts.ml), in a state s:                                      *)
(*                                                                           *)
(*  - s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s: the     *)
(*    hash state of the algorithm a from 1 to 7 is ready and consistent      *)
(*    with (a, bss a), with the context ctx a, and the workspace is          *)
(*    consistent with (wa, bss 0, wr), with the context ctx 0                *)
(*    (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml), the eight contexts  *)
(*    being different. The bytes bss a are those that the state of a has     *)
(*    absorbed: for the algorithms that the connection requires, the         *)
(*    transcript of the handshake so far (see                                *)
(*    s2n_conn_update_handshake_hashes_spec.ml and                           *)
(*    s2n_calculate_transcript_digest_spec.ml);                              *)
(*  - s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s: the eight hash   *)
(*    states have the implementation s2n_evp_hash and the eight different    *)
(*    contexts ctx 0 to ctx 7 (not NULL), each with the initial relation:    *)
(*    what s2n_handshake_hashes_free needs (the representation implies it,   *)
(*    S2N_HANDSHAKE_HASHES_LIVE below).                                      *)
(*                                                                           *)
(* s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m' says that every        *)
(* context not in the list ps keeps all its relations from m to m', and that *)
(* the other objects of AWS-LC are unchanged (as evp_md_ctx_frame of         *)
(* crypto_contracts.ml, for several contexts), and                           *)
(* s2n_handshake_hashes_ctxs_gcc13_O2 ctx is the list of the eight contexts. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_handshake_hashes.                                *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_handshake_hashes_size",496;
  "s2n_handshake_hashes__md5",0;
  "s2n_handshake_hashes__md5_size",56;
  "s2n_handshake_hashes__sha1",56;
  "s2n_handshake_hashes__sha1_size",56;
  "s2n_handshake_hashes__sha224",112;
  "s2n_handshake_hashes__sha224_size",56;
  "s2n_handshake_hashes__sha256",168;
  "s2n_handshake_hashes__sha256_size",56;
  "s2n_handshake_hashes__sha384",224;
  "s2n_handshake_hashes__sha384_size",56;
  "s2n_handshake_hashes__sha512",280;
  "s2n_handshake_hashes__sha512_size",56;
  "s2n_handshake_hashes__md5_sha1",336;
  "s2n_handshake_hashes__md5_sha1_size",56;
  "s2n_handshake_hashes__transcript_hash_digest",392;
  "s2n_handshake_hashes__transcript_hash_digest_size",48;
  "s2n_handshake_hashes__hash_workspace",440;
  "s2n_handshake_hashes__hash_workspace_size",56];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_hashes_new"; "s2n_realloc"; "s2n_blob_zero"; "s2n_free";
   "s2n_hash_new"; "s2n_hash_init"; "s2n_evp_hash_init";
   "data_s2n_evp_hash"; "s2n_hash__init"; "data_s2n_evp_mds";
   "got_EVP_MD_CTX_new"; "got_EVP_DigestInit_ex"; "got_malloc"; "got_free";
   "got_memset"; "got_memmove"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "s2n_hash_state_size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_ALLOC";
   "S2N_ERR_HASH_INVALID_ALGORITHM"; "S2N_ERR_HASH_INIT_FAILED"];;

let () =
  if map layout
      ["s2n_handshake_hashes__md5"; "s2n_handshake_hashes__sha1";
       "s2n_handshake_hashes__sha224"; "s2n_handshake_hashes__sha256";
       "s2n_handshake_hashes__sha384"; "s2n_handshake_hashes__sha512";
       "s2n_handshake_hashes__md5_sha1"] <>
     map (fun a -> layout "s2n_hash_state_size" * (a - 1)) (1--7)
  then failwith "s2n_handshake_hashes_new_spec: the layout of the states";;

(* ------------------------------------------------------------------------- *)
(* Frames of several digest contexts.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_handshake_hashes_frame_gcc13_O2 = new_definition
 `s2n_handshake_hashes_frame_gcc13_O2
     (mdr:num->int64->num->byte list->bool) (ko:num->K) (m:num)
     (ps:int64 list) (m':num) <=>
    (!q a bs. ~(MEM q ps) /\ mdr m q a bs ==> mdr m' q a bs) /\
    ko m' = ko m`;;

let S2N_HANDSHAKE_HASHES_FRAME_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m ps.
        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HANDSHAKE_HASHES_FRAME_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 m2 m3 ps.
        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 ps m2 /\
        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m2 ps m3
        ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 ps m3`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HANDSHAKE_HASHES_FRAME_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p ps m'.
        evp_md_ctx_frame mdr ko m p m' /\ MEM p ps
        ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m'`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let s2n_handshake_hashes_ctxs_gcc13_O2 = new_definition
 `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64) =
    [ctx 0; ctx 1; ctx 2; ctx 3; ctx 4; ctx 5; ctx 6; ctx 7]`;;

(* ------------------------------------------------------------------------- *)
(* The representation of the handshake hashes at hs.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_handshake_hashes_gcc13_O2 = new_definition
 `s2n_handshake_hashes_gcc13_O2 (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (m:num) (hs:int64)
     (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
     (s:armstate) <=>
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__md5)) (ctx 1) 1 T (bss 1) s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__sha1)) (ctx 2) 2 T (bss 2) s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__sha224)) (ctx 3) 3 T (bss 3)
      s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__sha256)) (ctx 4) 4 T (bss 4)
      s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__sha384)) (ctx 5) 5 T (bss 5)
      s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__sha512)) (ctx 6) 6 T (bss 6)
      s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__md5_sha1)) (ctx 7) 7 T
      (bss 7) s /\
    s2n_hash_state_gcc13_O2 pc mds mdr m
      (word_add hs (word s2n_handshake_hashes__hash_workspace)) (ctx 0) wa wr
      (bss 0) s /\
    PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`;;

let s2n_handshake_hash_live_gcc13_O2 = new_definition
 `s2n_handshake_hash_live_gcc13_O2 (pc:num)
     (mdr:num->int64->num->byte list->bool) (m:num) (st:int64)
     (c:int64) (s:armstate) <=>
    read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes64(word_add st (word 32))) s = c /\
    ~(c = word 0) /\ mdr m c 0 []`;;

let s2n_handshake_hashes_live_gcc13_O2 = new_definition
 `s2n_handshake_hashes_live_gcc13_O2 (pc:num)
     (mdr:num->int64->num->byte list->bool) (m:num) (hs:int64)
     (ctx:num->int64) (s:armstate) <=>
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__md5)) (ctx 1) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__sha1)) (ctx 2) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__sha224)) (ctx 3) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__sha256)) (ctx 4) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__sha384)) (ctx 5) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__sha512)) (ctx 6) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__md5_sha1)) (ctx 7) s /\
    s2n_handshake_hash_live_gcc13_O2 pc mdr m
      (word_add hs (word s2n_handshake_hashes__hash_workspace)) (ctx 0) s /\
    PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`;;

let S2N_HANDSHAKE_HASH_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st c alg ready bs s.
        s2n_hash_state_gcc13_O2 pc mds mdr m st c alg ready bs s
        ==> s2n_handshake_hash_live_gcc13_O2 pc mdr m st c s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2; s2n_handshake_hash_live_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HANDSHAKE_HASHES_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s.
        s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
        ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s`,
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_live_gcc13_O2] THEN
  MESON_TAC[S2N_HANDSHAKE_HASH_LIVE]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!hp v0 h cont p h1 mds m pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
   tga msf mmf nwf dif ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     alloc h s2n_handshake_hashes_size = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 240)),sk + 240]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(hp = word 0)
      ==> ALL (nonoverlapping (hp,8)) regions /\
          ALL (nonoverlapping (hp,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 240)),sk + 240;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_hashes_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = hp /\
               (~(hp = word 0) ==> read (memory :> bytes64 hp) s = v0) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if hp = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if ~(v0 = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  heap_repr h s
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 hp) s = word 0
                else
                  read (memory :> bytes64 hp) s = p /\
                  heap_repr h1 s /\ live h1 = CONS (p,496) (live h) /\
                  ((read X0 s = word 0 /\
                    ?ctx m'.
                      read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_handshake_hashes_gcc13_O2 pc mds mdr m' p ctx
                        (\a. []) 0 T s /\
                      read (memory :> bytes(word_add p
                        (word s2n_handshake_hashes__transcript_hash_digest),
                        48)) s = 0 /\
                      (!i a bs. i <= 7 ==> ~mdr m (ctx i) a bs) /\
                      s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                        (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m') \/
                   (read X0 s = word 0xffffffff /\
                    (read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL \/
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_HASH_INVALID_ALGORITHM \/
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_HASH_INIT_FAILED)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(hp,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
