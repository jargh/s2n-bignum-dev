(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The Finished checks of the examples inside HOL. The theorems of           *)
(* tls13_server_policy_kats.ml and tls13_server_machine_kats.ml about the    *)
(* handshakes of RFC 8448 hold for every hash function H, with the two       *)
(* Finished messages (the server's and the client's) legal as antecedents    *)
(* (fs_tm, fc_tm; hfs_tm, hfc_tm for the handshake with a                    *)
(* HelloRetryRequest): a Finished message is legal when its verify_data is   *)
(* the HMAC under the finished key of the traffic secret that the key        *)
(* schedule gives from the shared secret, of the hash of the transcript.     *)
(* Here the hash is the SHA-256 of common/tls13_sha256.ml for every          *)
(* algorithm number (all three handshakes use suite 0x1301): the four checks *)
(* are proved by evaluation (the first stage evaluates the message structure *)
(* with the evaluator of the examples, ex_cs, which leaves the equation of   *)
(* the verify_data with the key schedule functions; the second stage         *)
(* evaluates the HMAC and the key schedule with the evaluator of             *)
(* common/tls13_sha256.ml, about 7 s for the 1-RTT handshake and 14 s for    *)
(* the one with a HelloRetryRequest), and the statements that had them as    *)
(* antecedents are closed: the runs of RFC 8448 as runs of the abstract      *)
(* machine (EX_RUN_1RTT_SHA256, HRR_RUN_SHA256) and the steps and views they *)
(* consist of, with no hypotheses. The AEAD of the witnesses stays the toy   *)
(* one (a tag of 16 zero bytes): the encrypted bytes of RFC 8448 are not     *)
(* checked here, the key schedule and the Finished messages are. Load this   *)
(* file after the other examples and checks: it adds rules to ex_cs.         *)
(* ========================================================================= *)

needs "common/tls13_server_machine_kats.ml";;
needs "common/tls13_sha256_kats.ml";;

(* ------------------------------------------------------------------------- *)
(* The rules of the first stage: the unfolding of the Finished legality, the *)
(* suite functions, the decoders of the bodies of the Finished messages (the *)
(* KATs of common/tls13_kats.ml) and the bodies of the client Finished.      *)
(* ------------------------------------------------------------------------- *)

Compute.add_thms
 [tls_srv_fin_ok; LET_DEF; LET_END_DEF; tls_suite_prf; tls_suite_hl;
  CONJUNCT2 RFC8448_1RTT_SERVER_FINISHED;
  CONJUNCT2 RFC8448_1RTT_CLIENT_FINISHED;
  rfc8448_1rtt_client_finished_body; rfc8448_hrr_client_finished_body] ex_cs;;

(* ------------------------------------------------------------------------- *)
(* The rules of the second stage, added to the evaluator of                  *)
(* common/tls13_sha256.ml (which has the message constants and the facts     *)
(* that the second message of the 1-RTT handshake is not a HelloRetryRequest *)
(* and that of the other one is, from tls13_sha256_kats.ml): the key         *)
(* schedule and the verify_data functions of tls13_ks.ml.                    *)
(* ------------------------------------------------------------------------- *)

Compute.add_thms
 [tls_verify_data; tls_finished_key; tls_c_hs_secret; tls_s_hs_secret;
  tls_ds; tls_handshake_secret; tls_derived; tls_early_secret; tls_zeros;
  tls_suite_prf; tls_suite_hl; tls_suite_block; tls_sh_prefix; tls_has_hrr]
  tls_hkdf_sha256_cs;;
Compute.add_conv (`(=):int16->int16->bool`,2,WORD_RED_CONV)
  tls_hkdf_sha256_cs;;
Compute.add_conv (`SUB_LIST:num#num->(byte list)list->(byte list)list`,2,
                  tls_sub_list_conv) tls_hkdf_sha256_cs;;

(* The hash of the examples: SHA-256 for every algorithm number.             *)

let ex_sha = `\a:num. tls_sha256`;;
let ex_sha_tm tm = vsubst [ex_sha,`H:tls_hashf`] tm;;

(* The server's Finished (or any legality statement that comes out of the    *)
(* first stage as an equation of a verify_data): the two stages.             *)

let ex_fin_prove tm =
  let tma = ex_ev tm in
  let thb = Compute.CBV_CONV tls_hkdf_sha256_cs (rand(concl tma)) in
  if rand(concl thb) <> `T` then failwith "ex_fin_prove: the check is false"
  else EQ_MP (SYM (TRANS tma thb)) TRUTH;;

(* The client's Finished is accepted when its body (a message length mod     *)
(* 256 equal to the hash length, and the verify_data followed by anything)   *)
(* is the verify_data with nothing after it: the lemma gives the check on    *)
(* the body of the example.                                                  *)

let CFIN_EXACT = prove
 (`!P ss ms body.
     tls_srv_fin_ok P ss T ms body /\
     LENGTH body MOD 256 = tls_suite_hl (tls_ms_suite ms)
     ==> tls_srv_cfin_ok P ss ms body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_cfin_ok] THEN
  MAP_EVERY EXISTS_TAC [`body:byte list`; `[]:byte list`] THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let ex_cfin_prove tm =
  let tma = ex_ev tm in
  let (_,args) = strip_comb(rand(concl tma)) in
  let lem = SPECL [el 0 args; el 1 args; el 2 args; el 3 args] CFIN_EXACT in
  let ante = lhand(concl lem) in
  let tmb = ex_ev ante in
  let thb = Compute.CBV_CONV tls_hkdf_sha256_cs (rand(concl tmb)) in
  if rand(concl thb) <> `T` then failwith "ex_cfin_prove: the check is false"
  else
    let ante_th = EQ_MP (SYM (TRANS tmb thb)) TRUTH in
    EQ_MP (SYM tma) (MP lem ante_th);;

(* The four checks: the Finished messages of the 1-RTT handshake and of the  *)
(* handshake with a HelloRetryRequest, for H = SHA-256.                      *)

let FS_SHA256 = ex_fin_prove (ex_sha_tm fs_tm);;
let FC_SHA256 = ex_cfin_prove (ex_sha_tm fc_tm);;
let HFS_SHA256 = ex_fin_prove (ex_sha_tm hfs_tm);;
let HFC_SHA256 = ex_cfin_prove (ex_sha_tm hfc_tm);;

(* The statements of the witnesses without the antecedents.                  *)

let ex_closed th ants = MP (INST [ex_sha,`H:tls_hashf`] th) ants;;
let FSC_SHA256 = CONJ FS_SHA256 FC_SHA256;;
let HFSC_SHA256 = CONJ HFS_SHA256 HFC_SHA256;;

let EX_TRACE1_SHA256 = ex_closed EX_TRACE1 FS_SHA256;;
let EX_VIEW1_SHA256 = ex_closed EX_VIEW1 FS_SHA256;;
let EX_VIEW2_SHA256 = ex_closed EX_VIEW2 FSC_SHA256;;
let EX_STEP1_SHA256 = ex_closed EX_STEP1 FS_SHA256;;
let EX_STEP2_SHA256 = ex_closed EX_STEP2 FSC_SHA256;;
let EX_RUN_1RTT_SHA256 = ex_closed EX_RUN_1RTT FSC_SHA256;;
let HRR_VIEW_B_SHA256 = ex_closed HRR_VIEW_B HFS_SHA256;;
let HRR_VIEW_C_SHA256 = ex_closed HRR_VIEW_C HFSC_SHA256;;
let HRR_STEP2_SHA256 = ex_closed HRR_STEP2 HFS_SHA256;;
let HRR_STEP3_SHA256 = ex_closed HRR_STEP3 HFSC_SHA256;;
let HRR_RUN_SHA256 = ex_closed HRR_RUN HFSC_SHA256;;

let () =
  List.iter (fun (n,th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("tls13_server_finished_kats.ml: " ^ n ^ " has hypotheses"))
   ["FS_SHA256",FS_SHA256; "FC_SHA256",FC_SHA256;
    "HFS_SHA256",HFS_SHA256; "HFC_SHA256",HFC_SHA256;
    "EX_TRACE1_SHA256",EX_TRACE1_SHA256; "EX_VIEW1_SHA256",EX_VIEW1_SHA256;
    "EX_VIEW2_SHA256",EX_VIEW2_SHA256; "EX_STEP1_SHA256",EX_STEP1_SHA256;
    "EX_STEP2_SHA256",EX_STEP2_SHA256;
    "EX_RUN_1RTT_SHA256",EX_RUN_1RTT_SHA256;
    "HRR_VIEW_B_SHA256",HRR_VIEW_B_SHA256;
    "HRR_VIEW_C_SHA256",HRR_VIEW_C_SHA256;
    "HRR_STEP2_SHA256",HRR_STEP2_SHA256; "HRR_STEP3_SHA256",HRR_STEP3_SHA256;
    "HRR_RUN_SHA256",HRR_RUN_SHA256];;
