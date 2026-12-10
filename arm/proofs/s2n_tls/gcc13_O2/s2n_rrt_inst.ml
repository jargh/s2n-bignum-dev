(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The instance of the heap-aware statements of s2n_read_full_record at the  *)
(* entry state s of its call in s2n_handshake_read_io (T2:                   *)
(* s2n_read_full_record_heap_spec.ml, T2P: s2n_read_full_record_prefix_      *)
(* spec.ml): each variable of the statement that is a ghost is a term in     *)
(* the reads of s, the variables of the statement of the driver and the      *)
(* other variables of the statement. rrt_table lists (name, text) of those   *)
(* variables; the texts are parsed with the types of the variables           *)
(* (rrt_annotate), so that the instance of a hypothesis is the same text     *)
(* in every statement that has the variables. A few variables of the         *)
(* statements have the names of variables of the statement of the driver     *)
(* with another meaning and are renamed: stackpointer sp2 (the stack         *)
(* pointer of the call, stackpointer - 112), returnaddress ra2, cfg cfgp     *)
(* (the configuration pointer), regions regions2, live live2, heap_repr      *)
(* heap_repr2: the model of the allocator of the call is the one of the      *)
(* driver with the connection, the configuration and the crypto parameters   *)
(* of the read carved out (s2n_hsee_carve.ml), since the statements ask      *)
(* them apart from the owned regions and in the driver they are live         *)
(* blocks. The decoder of AWS-LC of the statements, ko, is one variable for  *)
(* the digest group and the AEAD group, which have different decoders mo     *)
(* and ao in the environment: the instance is the sum of the two, chosen     *)
(* by the cipher (the null cipher uses the digest group). The window sk of   *)
(* the digest and AEAD contracts of the statements is renamed sk3 and is     *)
(* the window of the small class of the environment, 3072 (the stack window  *)
(* sk of the driver is the generic one: skh).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

(* identifiers that are variables of the list env get their type; text in   *)
(* string literals and identifiers already followed by a type are kept      *)

let rrt_annotate (env:(string*hol_type)list) (str:string) : string =
  let n = String.length str in
  let buf = Buffer.create (2*n) in
  let is_idc c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                 (c >= '0' && c <= '9') || c = '_' || c = '\'' in
  let rec go i in_str =
    if i >= n then () else
    let c = str.[i] in
    if c = '"' then (Buffer.add_char buf c; go (i+1) (not in_str))
    else if in_str then (Buffer.add_char buf c; go (i+1) in_str)
    else if is_idc c && not (c >= '0' && c <= '9') then begin
      let j = ref i in
      while !j < n && is_idc str.[!j] do incr j done;
      let tok = String.sub str i (!j - i) in
      let followed =
        (!j < n && str.[!j] = ':' &&
         (!j + 1 >= n || (str.[!j+1] <> '>' && str.[!j+1] <> ':'))) in
      let preceded_dot = (i > 0 && str.[i-1] = '.') in
      (if List.mem_assoc tok env && not followed && not preceded_dot
       then Buffer.add_string buf
              ("(" ^ tok ^ ":" ^ string_of_type (List.assoc tok env) ^ ")")
       else Buffer.add_string buf tok);
      go !j in_str
    end else (Buffer.add_char buf c; go (i+1) in_str)
  in go 0 false; Buffer.contents buf;;

(* ------------------------------------------------------------------------- *)
(* The table: the name of a variable of the statement (renamed) and the text *)
(* of its value at the state s.                                              *)
(* ------------------------------------------------------------------------- *)

let rrt_rd sz off =
  "read (memory :> bytes" ^ sz ^ " (word_add conn (word " ^
  string_of_int off ^ "))) s";;
let rrt_rd32 = rrt_rd "32" and rrt_rd64 = rrt_rd "64"
and rrt_rd8 = rrt_rd "8";;
let rrt_cr off n =
  "read (memory :> bytes (word_add conn (word " ^ string_of_int off ^ ")," ^
  string_of_int n ^ ")) s";;
let rrt_stream = "(APPEND hb (APPEND ub (inp st)))";;
let rrt_bl =
  "[conn,s2n_connection_size; cfgp,s2n_config_size; \
   p,s2n_crypto_parameters_size]";;
let rrt_u16 a b =
  "if 5 <= LENGTH " ^ rrt_stream ^ " then (word(tls_num [EL " ^ a ^ " " ^
  rrt_stream ^ "; EL " ^ b ^ " " ^ rrt_stream ^ "]):int16) else word 0";;
let rrt_peer a b =
  "s2n_record_parse_peer_gcc13_O2 mode p " ^ a ^ " " ^ b;;
let rrt_imp n = "imp \"" ^ n ^ "\"";;

let rrt_table = [
 "rt","word_sub stackpointer (word 37)";
 "ssl2","word_sub stackpointer (word 36)";
 "cfl","read (memory :> bytes32 conn) s"; "isv",rrt_rd32 1792;
 "hwc",rrt_rd32 1660; "hhwm",rrt_rd32 1664;
 "hb","read (memory :> bytelist (word_add conn (word 1624),val hwc)) s";
 "bdata",rrt_rd64 1672; "bsize",rrt_rd32 1680; "brc",rrt_rd32 1696;
 "bwc",rrt_rd32 1700; "bhwm",rrt_rd32 1704; "bfl",rrt_rd8 1708;
 "ub","read (memory :> bytelist (word_add bdata \
       (word (val brc - (val iw - val ir))), \
       (val bwc - val brc) + (val iw - val ir))) s";
 "idata",rrt_rd64 1712; "isize",rrt_rd32 1720; "ifl",rrt_rd8 1748;
 "recvf",rrt_rd64 56; "ctx",rrt_rd64 72; "wb",rrt_rd64 2096;
 "rcl",rrt_rd32 2120; "est",rrt_rd8 165; "apv",rrt_rd8 163;
 "eds",rrt_rd32 4120; "mode",rrt_rd32 92; "sm",rrt_rd32 2060;
 "htype",rrt_rd32 2028; "mn",rrt_rd32 2032;
 "hc","s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) \
       (val mn) \\/ bit 20 cfl";
 "ip",rrt_rd64 168; "cp",rrt_rd64 576; "spp",rrt_rd64 584;
 "p","s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp";
 "cs","read (memory :> bytes64 p) s";
 "ra","read (memory :> bytes64 (word_add cs (word 48))) s";
 "c","read (memory :> bytes64 ra) s";
 "flg","read (memory :> bytes32 (word_add ra (word 12))) s";
 "ivp",rrt_peer "904" "920"; "mac",rrt_peer "40" "472";
 "seqp",rrt_peer "936" "944"; "key",rrt_peer "8" "24";
 "ivb","read (memory :> bytelist (ivp,12)) s";
 "seq","read (memory :> bytelist (seqp,8)) s";
 "actx","read (memory :> bytes64 (word_add key (word 8))) s";
 "decf","read (memory :> bytes64 (word_add c (word 16))) s";
 "ko","(\\m:num. if c = word(pc + data_s2n_null_cipher) \
       then (INL (mo m):K+L) else INR (ao m))";
 "t","if 5 <= LENGTH " ^ rrt_stream ^ " then EL 0 " ^ rrt_stream ^
     " else word 0";
 "v",rrt_u16 "1" "2"; "len",rrt_u16 "3" "4";
 "st","read (memory :> bytes(io,iol)) s";
 "cr0","read (memory :> bytes (conn,576)) s";
 "cr1",rrt_cr 592 1032; "cr2",rrt_cr 1629 27; "cr3",rrt_cr 1668 4;
 "cin",rrt_cr 1712 40; "cv",rrt_cr 3585 2;
 "macv","read (memory :> bytes(mac,432)) s";
 "cr4",rrt_cr 1709 3; "cr5",rrt_cr 1752 40; "cr6",rrt_cr 1796 300;
 "cr7",rrt_cr 2104 16; "cr8",rrt_cr 2124 1461; "cr9",rrt_cr 3587 693;
 "cvb","read (memory :> bytes8 (word_add conn (word 3586))) s";
 "cra","read (memory :> bytes (conn,104)) s";
 "crb",rrt_cr 112 8; "crc",rrt_cr 128 448; "crd",rrt_cr 2128 1457;
 "sp2","word_sub stackpointer (word 112)";
 "ra2","(word(pc + s2n_handshake_read_io + 524):int64)";
 "tga",rrt_imp "__tls_get_addr"; "errf",rrt_imp "__errno_location";
 "mmf",rrt_imp "memmove"; "msf",rrt_imp "memset";
 "mdf",rrt_imp "EVP_MD_CTX_md"; "szf",rrt_imp "EVP_MD_CTX_size";
 "fnf",rrt_imp "EVP_DigestFinal_ex"; "xff",rrt_imp "EVP_DigestFinalXOF";
 "cpf",rrt_imp "EVP_MD_CTX_copy_ex"; "duf",rrt_imp "EVP_DigestUpdate";
 "opf",rrt_imp "EVP_AEAD_CTX_open";
 "skh","sk"; "sk3","3072";
 "nsf",rrt_imp "nanosleep"; "rpf",rrt_imp "RAND_public_bytes";
 "cgf",rrt_imp "clock_gettime";
 "cfgp",rrt_rd64 8;
 "clk","read (memory :> bytes64 (word_add cfgp (word 88))) s";
 "cctx","read (memory :> bytes64 (word_add cfgp (word 112))) s";
 "ihwm",rrt_rd32 1744;
 "am","read (memory :> bytes(ka,kl)) s";
 "inp","inpf"; "outp","outpf"; "fair","fair_r";
 "sid0",rrt_rd8 160; "ir",rrt_rd32 1736; "iw",rrt_rd32 1740;
 "iall",rrt_rd32 1724;
 "fm",rrt_imp "malloc"; "ff",rrt_imp "free";
 "h1","SND((alloc:H->num->int64#H) h 16384)";
 "pb","FST((alloc:H->num->int64#H) h 16384)";
 "bg",rrt_rd8 1688; "ball",rrt_rd32 1684;
 "cont","\\blk:int64#num. read (memory :> bytes blk) s";
 "bsize1","if bdata = word 0 then word 16384 else bsize";
 "ucnt","(val bwc - val brc) + (val iw - val ir)";
 "bd","if bdata = word 0 then pb else bdata";
 "regions2","s2n_hsee_carves " ^ rrt_bl ^ " regions";
 "heap_repr2","s2n_hsee_carves_repr heap_repr live " ^ rrt_bl;
 "live2","s2n_hsee_carves_live live " ^ rrt_bl];;

(* ------------------------------------------------------------------------- *)
(* The variables of a statement, renamed, and the definitions (name, term)   *)
(* of those that the table has, parsed with the types of the variables vars  *)
(* of the statement and of the variables rio_vars of the driver.             *)
(* ------------------------------------------------------------------------- *)

let rrt_renames =
 ["stackpointer","sp2"; "returnaddress","ra2"; "cfg","cfgp";
  "regions","regions2"; "live","live2"; "heap_repr","heap_repr2";
  "sk","sk3"];;

let rrt_rename_var v =
  let (n,ty) = dest_var v in
  try mk_var(List.assoc n rrt_renames,ty) with Not_found -> v;;

let rrt_table_terms (vars:term list) (rio_vars:term list) =
  let env = map dest_var vars @
    (filter (fun (n,_) -> not(List.mem_assoc n (map dest_var vars)))
            (map dest_var rio_vars)) @
    ["s",`:armstate`; "imp",`:string->int64`] in
  let env = filter (fun (n,_) -> n <> "H") env in
  let names = map (fun v -> fst(dest_var v)) vars in
  let rio_names = map (fun v -> fst(dest_var v)) rio_vars in
  (* a variable of the statement that is a variable of the driver (the same *)
  (* name and type: recvf) is that variable: it has no definition           *)
  map (fun (n,str) -> (n,parse_term(rrt_annotate env str)))
      (filter (fun (n,_) -> List.mem n names && not(List.mem n rio_names))
              rrt_table);;
