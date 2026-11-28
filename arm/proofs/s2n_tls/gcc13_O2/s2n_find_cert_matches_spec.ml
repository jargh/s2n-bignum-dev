(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_find_cert_matches(map, dns_name, matches, match_exists) in the image: *)
(* the certificates of a configuration for a domain name. It looks up the    *)
(* name (the bytes kb of the struct s2n_blob at dns_name: kd its data and ks *)
(* its 32-bit size) in the struct s2n_map at map with s2n_map_lookup, which *)
(* gives the value stored for it in a blob in the frame and a flag (a byte  *)
(* in the frame, cleared first). If the lookup fails, the result is -1. If   *)
(* the name is not in the map, the result is 0 and nothing else is written. *)
(* Otherwise the first 32 bytes of the value (in the configuration's map of  *)
(* domain names, a struct certs_by_type: 4 pointers to certificate chains,   *)
(* one per type of key) are copied to the 32 bytes at matches, 1 is stored  *)
(* in the byte at match_exists, and the result is 0. It uses 64 bytes of     *)
(* stack for its frame.                                                      *)
(*                                                                           *)
(* s2n_map_lookup computes a hash of the key (SHA-256, through s2n_hash and  *)
(* the libcrypto, which allocates and frees a digest context) and probes the *)
(* table of the map, so it is not proved here: its behaviour is the contract *)
(* s2n_fcm_map_lookup_contract_gcc13_O2 below, a hypothesis of the theorem,  *)
(* in the style of the contracts of contracts.ml, for an abstract view of    *)
(* the map: in every state in which the region (ma,ml) of the map (its       *)
(* structure, table, keys and values) has the contents mv, the key k is in   *)
(* the map when mfound k holds, and its value is then the bytes mval k at    *)
(* mdata k. The lookup may change the region (ha,hl) (the memory of the      *)
(* allocator and of the libcrypto), and it may fail (an allocation of the    *)
(* hash), with the result -1. The statement assumes that the values of the   *)
(* map have 32 bytes, apart from matches.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_find_cert_matches"; "s2n_map_lookup"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_map_lookup(map, key, value, key_found) at f, for the  *)
(* map at m with the abstract view (mfound, mdata, mval), using n bytes of   *)
(* stack: called with the struct s2n_blob key (data kd, 32-bit size ks, the  *)
(* bytes kb), it returns 0 and stores in the byte at key_found 1 if mfound   *)
(* kb (and then makes the blob at value the blob of the value: the data      *)
(* pointer mdata kb and the size of mval kb, whose bytes are there), and 0   *)
(* otherwise; or it returns -1. It changes only the blob at value, the byte  *)
(* at key_found, s2n-tls's thread-local variables, its stack and the region  *)
(* (ha,hl).                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_fcm_map_lookup_contract_gcc13_O2 = new_definition
 `s2n_fcm_map_lookup_contract_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (n:num) (ha:int64) (hl:num) (m:int64) (ma:int64) (ml:num)
    (mv:num) (mfound:byte list->bool) (mdata:byte list->int64)
    (mval:byte list->byte list) <=>
  !key kd ks kb value found returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; ma,ml; ha,hl; key,24;
          kd,val ks] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          ha,hl] /\
     ALL (nonoverlapping (ha,hl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          key,24; kd,val ks] /\
     ALL (nonoverlapping (value,24))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word n),n; tlsb,libs2n_tls_size; ea,el;
          ma,ml; ha,hl; key,24; kd,val ks; found,1] /\
     ALL (nonoverlapping (found,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word n),n; tlsb,libs2n_tls_size; ea,el;
          ma,ml; ha,hl; key,24; kd,val ks]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [m; key; value; found] s /\
               read (memory :> bytes64 key) s = kd /\
               read (memory :> bytes32(word_add key (word 8))) s = ks /\
               read (memory :> bytelist(kd,val ks)) s = kb /\
               read (memory :> bytes(ma,ml)) s = mv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (if mfound kb then
                   read (memory :> bytes8 found) s = word 1 /\
                   read (memory :> bytes64 value) s = mdata kb /\
                   read (memory :> bytes32(word_add value (word 8))) s =
                   word(LENGTH(mval kb)) /\
                   read (memory :> bytelist(mdata kb,LENGTH(mval kb))) s =
                   mval kb
                 else read (memory :> bytes8 found) s = word 0) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(value,24); memory :> bytes(found,1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(ha,hl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement, for a lookup that uses at most 4096 bytes of stack.        *)
(* ------------------------------------------------------------------------- *)

let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map dnsname matches mexists kd ks kb pc returnaddress stackpointer
   tga tlsb ea el ev ha hl ma ml mv mfound mdata mval.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_fcm_map_lookup_contract_gcc13_O2 (word(pc + s2n_map_lookup))
       pc tga tlsb ea el ev 4096 ha hl map ma ml mv mfound mdata mval /\
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32) (matches,32)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4160),4160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; ma,ml; ha,hl; dnsname,24;
          kd,val ks] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          ha,hl] /\
     ALL (nonoverlapping (ha,hl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          dnsname,24; kd,val ks] /\
     ALLPAIRS nonoverlapping [matches,32; mexists,1]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 4160),4160; tlsb,libs2n_tls_size; ea,el;
       ma,ml; ha,hl] /\
     nonoverlapping (matches,32) (mexists,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_find_cert_matches) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [map; dnsname; matches; mexists] s /\
               read (memory :> bytes64 dnsname) s = kd /\
               read (memory :> bytes32(word_add dnsname (word 8))) s = ks /\
               read (memory :> bytelist(kd,val ks)) s = kb /\
               read (memory :> bytes(ma,ml)) s = mv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (mfound kb
                 ==> read (memory :> bytelist(matches,32)) s = mval kb /\
                     read (memory :> bytes8 mexists) s = word 1) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4160),4160);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ha,hl)] ,,
           (if mfound kb
            then MAYCHANGE [memory :> bytes(matches,32);
                            memory :> bytes(mexists,1)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word 4160),4160)]))`;;

let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
