#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Generate the HOL Light definitions of the tables that drive the TLS 1.3
# handshakes of libs2n.so, from their initial contents in the ELF file
# (the bytes in the file and, for the pointers in them, the dynamic
# relocations), for the proofs in ../proofs/s2n_tls (see README.md):
#
#  - tls13_handshakes (0x8000 bytes): for each handshake type t (a set of
#    flag bits, 0 <= t < 256), the sequence of the message types of the
#    handshakes of that type, 32 entries of 4 bytes (little-endian) from
#    the address tls13_handshakes + 128 * t;
#
#  - tls13_state_machine (0x1f8 bytes): for each message type i (0 <= i <
#    21), 24 bytes at tls13_state_machine + 24 * i: the record type (byte
#    0), the type of the handshake message (byte 1), the writer (byte 2,
#    'S' for the server, 'C' for the client and 'B' for APPLICATION_DATA),
#    five bytes 0 and two pointers to handler functions (bytes 8 and 16),
#    the first for the server and the second for the client.
#
# These layouts are those of the code: s2n_conn_get_current_message_type
# loads the 4 bytes at tls13_handshakes + 128 * t + 4 * k for the message
# number k of a handshake of type t, s2n_advance_message reads bytes 0 and
# 2 of the entry at tls13_state_machine + 24 * i for a message type i, and
# s2n_handshake_message_process calls the pointer at byte 8 + 8 * mode of
# the entry, mode being 0 for a server and 1 for a client.
#
# The bytes used are checked to be in the file part of a loadable segment
# and not to be written by any dynamic relocation; the pointers are those
# slots of tls13_state_machine that R_AARCH64_RELATIVE relocations write
# (the address of a function plus the base pc) and slots that no relocation
# writes and that are 0 in the file (NULL). The names of the message types
# and of the flags are read from offsets.ml.
#
# The output defines both forms of each table: the bytes (a byte list for
# tls13_handshakes, a list of 64-bit words, depending on pc, for
# tls13_state_machine), whose num_of_wordlist is the contents of the
# object in memory, and the entries; and it proves the theorems that
# connect the two forms. The parts of the output that are the same for
# every library (TEMPLATE_* below) assume these sizes, which are checked.
# The needs lines and the suffix of the names come from BUILD, the name
# of the directory of the build in ../proofs/s2n_tls.
#
# Usage: gen_tls13_tables.py [--readelf READELF] LIBRARY OFFSETS BUILD \
#          > tls13_tables.ml
#
# e.g. gen_tls13_tables.py libs2n.so ../proofs/s2n_tls/gcc13_O2/offsets.ml \
#        gcc13_O2

import argparse, hashlib, os, re, subprocess, sys, textwrap

HANDSHAKES = 'tls13_handshakes'
STATE_MACHINE = 'tls13_state_machine'
ROW_ENTRIES = 32                # message numbers per handshake type
ENTRY_BYTES = 4                 # bytes per message type in a row
STATE_BYTES = 24                # bytes per message type in the state machine

# The message types (0, 1, ...) and the flags of the TLS 1.3 handshake
# types (1, 2, 4, ...), whose values are read from offsets.ml.
MESSAGE_TYPES = [
    'CLIENT_HELLO', 'SERVER_HELLO', 'SERVER_CERT',
    'SERVER_NEW_SESSION_TICKET', 'SERVER_CERT_STATUS', 'SERVER_KEY',
    'SERVER_CERT_REQ', 'SERVER_HELLO_DONE', 'CLIENT_CERT', 'CLIENT_KEY',
    'CLIENT_CERT_VERIFY', 'CLIENT_CHANGE_CIPHER_SPEC', 'CLIENT_NPN',
    'CLIENT_FINISHED', 'SERVER_CHANGE_CIPHER_SPEC', 'SERVER_FINISHED',
    'ENCRYPTED_EXTENSIONS', 'SERVER_CERT_VERIFY', 'HELLO_RETRY_MSG',
    'END_OF_EARLY_DATA', 'APPLICATION_DATA']
INITIAL = 'INITIAL'
FLAGS = ['NEGOTIATED', 'FULL_HANDSHAKE', 'CLIENT_AUTH', 'NO_CLIENT_CERT',
         'HELLO_RETRY_REQUEST', 'MIDDLEBOX_COMPAT', 'WITH_EARLY_DATA',
         'EARLY_CLIENT_CCS']
RECORD_TYPES = ['TLS_CHANGE_CIPHER_SPEC', 'TLS_ALERT', 'TLS_HANDSHAKE',
                'TLS_APPLICATION_DATA']
WRITERS = 'ABCS'

# Relocations that write 8 bytes at their offset.
WRITES8 = ('R_AARCH64_RELATIVE', 'R_AARCH64_ABS64', 'R_AARCH64_GLOB_DAT',
           'R_AARCH64_JUMP_SLOT', 'R_AARCH64_TLS_DTPREL64',
           'R_AARCH64_TLS_DTPMOD64', 'R_AARCH64_TLS_TPREL64',
           'R_AARCH64_IRELATIVE', 'R_AARCH64_TLSDESC')

def fail(msg):
    sys.exit('gen_tls13_tables.py: ' + msg)

def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True,
                          check=True).stdout

def read_offsets(path):
    vals = {}
    for m in re.finditer(r'"([A-Za-z_0-9]+)",(\d+)', open(path).read()):
        vals.setdefault(m.group(1), int(m.group(2)))
    return vals

def symbols(readelf, lib):
    objs, funcs = {}, {}
    for line in run([readelf, '-sW', lib]).split('\n'):
        f = line.split()
        if len(f) < 8 or not f[0][:-1].isdigit() or f[6] == 'UND':
            continue
        a, size, typ, name = int(f[1], 16), int(f[2], 0), f[3], f[7]
        if typ == 'OBJECT':
            objs.setdefault(name, []).append((a, size))
        elif typ == 'FUNC' and size > 0:
            funcs.setdefault(a, set()).add(name.split('@')[0])
    return objs, funcs

def segments(readelf, lib):
    segs = []
    for line in run([readelf, '-lW', lib]).split('\n'):
        f = line.split()
        if len(f) >= 6 and f[0] == 'LOAD':
            segs.append((int(f[1], 16), int(f[2], 16), int(f[4], 16)))
    return segs

def relocations(readelf, lib):
    out = []
    for line in run([readelf, '-rW', lib]).split('\n'):
        f = line.split()
        if len(f) < 3 or not f[2].startswith('R_AARCH64_'):
            continue
        off, typ = int(f[0], 16), f[2]
        m = re.search(r' \+ ([0-9a-f]+)$', line.strip())
        add = int(m.group(1), 16) if m else int(f[-1], 16)
        out.append((off, typ, add))
    return out

def file_bytes(data, segs, a, n):
    for off, va, fsz in segs:
        if va <= a and a + n <= va + fsz:
            return data[off + a - va: off + a - va + n]
    fail('0x%x..0x%x is not in the file part of a loadable segment'
         % (a, a + n))

def file_offset(segs, a):
    for off, va, fsz in segs:
        if va <= a < va + fsz:
            return off + a - va
    fail('0x%x is not in the file' % a)

def box(text):
    out = []
    for para in text.split('\n\n'):
        lines = textwrap.wrap(para, 73, break_on_hyphens=False)
        out += ['(* %-73s *)' % l for l in lines] + ['(* %-73s *)' % '']
    return '\n'.join(out[:-1])

def rule(title):
    return '(* %s *)\n%s\n(* %s *)' % ('-' * 73, box(title), '-' * 73)

def flag_sum(t, flag_names):
    names = [n for n, v in flag_names if t & v]
    return ' + '.join(names) if names else INITIAL

def wrap_list(items, indent, width=79, sep=';'):
    """The items separated by sep and a space, in lines of at most width
    characters."""
    lines, cur = [], ''
    for k, it in enumerate(items):
        piece = it + (sep if k + 1 < len(items) else '')
        if cur and len(indent) + len(cur) + 1 + len(piece) > width:
            lines.append(indent + cur); cur = piece
        else:
            cur = cur + ' ' + piece if cur else piece
    if cur:
        lines.append(indent + cur)
    return lines

def main():
    ap = argparse.ArgumentParser(description='Generate tls13_tables.ml')
    ap.add_argument('library')
    ap.add_argument('offsets')
    ap.add_argument('build')
    ap.add_argument('--readelf', default=os.environ.get(
        'READELF', 'aarch64-linux-gnu-readelf'))
    args = ap.parse_args()
    lib, build = args.library, args.build
    data = open(lib, 'rb').read()
    digest = hashlib.sha256(data).hexdigest()
    offs = read_offsets(args.offsets)

    # The names and their values, as in offsets.ml
    for k, n in enumerate(MESSAGE_TYPES):
        if offs.get(n) != k:
            fail('%s is not %d in %s' % (n, k, args.offsets))
    if offs.get(INITIAL) != 0:
        fail('%s is not 0 in %s' % (INITIAL, args.offsets))
    flag_names = []
    for k, n in enumerate(FLAGS):
        if offs.get(n) != 1 << k:
            fail('%s is not %d in %s' % (n, 1 << k, args.offsets))
        flag_names.append((n, 1 << k))
    rtname = {}
    for n in RECORD_TYPES:
        if n not in offs:
            fail('%s is not in %s' % (n, args.offsets))
        rtname[offs[n]] = n
    nmsg = len(MESSAGE_TYPES)

    objs, funcs = symbols(args.readelf, lib)
    segs = segments(args.readelf, lib)
    relocs = relocations(args.readelf, lib)
    def obj(name, size):
        if len(objs.get(name, [])) != 1:
            fail('no unique object symbol %s' % name)
        a, n = objs[name][0]
        if n != size:
            fail('%s has size 0x%x, not 0x%x' % (name, n, size))
        return a
    hs_size = (1 << len(FLAGS)) * ROW_ENTRIES * ENTRY_BYTES
    sm_size = nmsg * STATE_BYTES
    hs_addr, sm_addr = obj(HANDSHAKES, hs_size), obj(STATE_MACHINE, sm_size)
    hs = file_bytes(data, segs, hs_addr, hs_size)
    sm = file_bytes(data, segs, sm_addr, sm_size)

    # Relocations: none in tls13_handshakes; in tls13_state_machine only
    # R_AARCH64_RELATIVE at the pointers, at most one for each
    def inside(a, n):
        return [r for r in relocs
                if r[1] != 'R_AARCH64_NONE' and r[0] < a + n and
                a < r[0] + (8 if r[1] in WRITES8 else 4)]
    for r in relocs:
        if r[1] not in WRITES8 and r[1] != 'R_AARCH64_NONE':
            fail('relocation %s at 0x%x not supported' % (r[1], r[0]))
    if inside(hs_addr, hs_size):
        fail('relocations in %s: %s' % (HANDSHAKES, inside(hs_addr, hs_size)))
    handler = {}
    for off, typ, add in inside(sm_addr, sm_size):
        k = off - sm_addr
        if typ != 'R_AARCH64_RELATIVE' or k % STATE_BYTES not in (8, 16):
            fail('relocation %s at 0x%x in %s is not that of a handler'
                 % (typ, off, STATE_MACHINE))
        if k in handler:
            fail('two relocations at 0x%x' % off)
        if add == 0 or add not in funcs:
            fail('the handler at 0x%x, 0x%x, is not a function' % (off, add))
        handler[k] = add

    # tls13_handshakes: rows of 4-byte entries, each a message type
    rows = []
    for t in range(1 << len(FLAGS)):
        row = []
        for k in range(ROW_ENTRIES):
            p = (t * ROW_ENTRIES + k) * ENTRY_BYTES
            v = int.from_bytes(hs[p:p + ENTRY_BYTES], 'little')
            if v >= nmsg:
                fail('entry %d of handshake type %d is %d' % (k, t, v))
            row.append(v)
        while row and row[-1] == 0:
            row.pop()
        rows.append(row)

    # tls13_state_machine: the bytes 0-7 of each entry and the handlers
    states = []
    for i in range(nmsg):
        e = sm[i * STATE_BYTES:(i + 1) * STATE_BYTES]
        rt, mt, w = e[0], e[1], e[2]
        if any(e[3:8]):
            fail('bytes 3-7 of the state of %s are not 0' % MESSAGE_TYPES[i])
        hs_ = []
        for j in (8, 16):
            if i * STATE_BYTES + j in handler:
                hs_.append(handler[i * STATE_BYTES + j])
            elif any(e[j:j + 8]):
                fail('handler %d of %s is not relocated but not NULL'
                     % (j // 8 - 1, MESSAGE_TYPES[i]))
            else:
                hs_.append(0)
        if (rt, mt, w) == (0, 0, 0):
            if any(hs_):
                fail('the unused state %s has handlers' % MESSAGE_TYPES[i])
        elif rt not in rtname or chr(w) not in WRITERS or not all(hs_):
            fail('unexpected state of %s: %s' % (MESSAGE_TYPES[i], e.hex()))
        states.append((rt, mt, w, hs_[0], hs_[1],
                       int.from_bytes(e[0:8], 'little')))
    for t, row in enumerate(rows):
        for v in row:
            if states[v][0] == 0 and v != 0:
                fail('handshake type %d uses the unused state %s'
                     % (t, MESSAGE_TYPES[v]))

    def fname(a):
        ns = sorted(n for n in funcs[a] if re.match(r'^[A-Za-z_]\w*$', n))
        if not ns:
            fail('no name for the function at 0x%x' % a)
        return ns[0]

    o = sys.stdout
    sfx = '_' + build
    o.write('(*\n * Copyright Amazon.com, Inc. or its affiliates. All Rights '
            'Reserved.\n * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0'
            '\n *)\n\n')
    used = [t for t in range(len(rows)) if rows[t]]
    intro = (
        'The tables that drive the TLS 1.3 handshakes of libs2n.so (%s), as '
        'they are in memory once the library is loaded at the base pc: %s at '
        'pc + data_%s (0x%x bytes) and %s at pc + data_%s (0x%x bytes), in '
        'the writable data.\n\n'
        '%s gives, for each handshake type t < 256 (a set of the flags '
        'NEGOTIATED, ..., EARLY_CLIENT_CCS of offsets.ml), the sequence of '
        'the message types of the handshakes of that type: 32 entries of 4 '
        'bytes (little-endian) at the offset 128 * t, each a message type '
        '(CLIENT_HELLO 0, ..., APPLICATION_DATA 20); %d of the types have '
        'entries that are not all 0. No relocation applies to it. %s gives, '
        'for each message type i, 24 bytes at the offset 24 * i: the record '
        'type, the type of the handshake message, the writer (83 for \'S\', '
        'the server; 67 for \'C\', the client; 66 for \'B\'), five bytes 0, '
        'and two pointers to handler functions, the first for the server and '
        'the second for the client, which R_AARCH64_RELATIVE relocations set '
        '(to pc plus the offset of the function); %d message types have no '
        'entry (all bytes 0, NULL pointers).\n\n'
        'The bytes are %s%s (a byte list; its definition is the OCaml value '
        '%s%s(), a function so that the bytes are not printed) and '
        '%s%s pc (64-bit words); their num_of_wordlist is the contents of '
        'the object, for preconditions read (memory :> bytes(word(pc + '
        'data_%s),32768)) s = num_of_wordlist %s%s and read (memory :> '
        'bytes(word(pc + data_%s),504)) s = num_of_wordlist(%s%s pc). The '
        'entries are tls13_handshake%s t (those of t up to the last that is '
        'not 0) and tls13_handshake_row%s t (all 32), and the fields '
        'tls13_sm_record_type%s i, tls13_sm_message_type%s i, '
        'tls13_sm_writer%s i and tls13_sm_handler%s pc i j. The theorems '
        'that connect the two are TLS13_HANDSHAKES_ROWS%s (the bytes of the '
        'rows), TLS13_HANDSHAKES_ENTRY%s and TLS13_HANDSHAKES_READ%s (an '
        'entry from the contents, and in memory), and '
        'TLS13_STATE_MACHINE_ENTRIES%s, TLS13_STATE_MACHINE_FIELDS%s and '
        'TLS13_STATE_MACHINE_READ%s.\n\n'
        'Generated by s2n_tls/gen_tls13_tables.py from the library with '
        'SHA-256 %s. Do not edit it by hand.' %
        (build, HANDSHAKES, HANDSHAKES, hs_size, STATE_MACHINE, STATE_MACHINE,
         sm_size, HANDSHAKES, len(used), STATE_MACHINE,
         sum(1 for s in states if s[0] == 0),
         HANDSHAKES, sfx, HANDSHAKES, sfx, STATE_MACHINE, sfx,
         HANDSHAKES, HANDSHAKES, sfx, STATE_MACHINE, STATE_MACHINE, sfx,
         sfx, sfx, sfx, sfx, sfx, sfx,
         sfx.upper(), sfx.upper(), sfx.upper(), sfx.upper(), sfx.upper(),
         sfx.upper(), digest))
    o.write('(* %s *)\n%s\n(* %s *)\n\n' % ('=' * 73, box(intro), '=' * 73))
    o.write('needs "arm/proofs/base.ml";;\n'
            'needs "common/tls13.ml";;\n'
            'needs "arm/proofs/s2n_tls/%s/layout.ml";;\n'
            'needs "arm/proofs/s2n_tls/%s/offsets.ml";;\n\n'
            % (build, build))
    names = (['data_' + HANDSHAKES, 'data_' + STATE_MACHINE, INITIAL] +
             MESSAGE_TYPES + FLAGS + RECORD_TYPES +
             sorted(set(fname(s[k]) for s in states for k in (3, 4) if s[k])))
    o.write('let () = List.iter (fun n -> ignore(layout n))\n')
    o.write('\n'.join(wrap_list(['"%s"' % n for n in names], '  ['))
            .replace('\n  [', '\n   ') + '];;\n\n')
    o.write('let () =\n  if layout "data_%s_size" <> 0x%x ||\n'
            '     layout "data_%s_size" <> 0x%x\n'
            '  then failwith "tls13_tables: the sizes of the tables";;\n\n'
            % (HANDSHAKES, hs_size, STATE_MACHINE, sm_size))
    o.write(TEMPLATE_HELPERS)

    # The bytes of tls13_handshakes
    o.write('%s\n\n' % rule(
        'The bytes of %s, at 0x%x in the file (the address 0x%x): the lines '
        'of 16 bytes that are not all 0, as (offset, bytes in hexadecimal); '
        'all the other bytes are 0.'
        % (HANDSHAKES, file_offset(segs, hs_addr), hs_addr)))
    lines = ['0x%04x,"%s"' % (p, hs[p:p + 16].hex())
             for p in range(0, hs_size, 16) if any(hs[p:p + 16])]
    o.write('let %s_hex%s =\n [%s];;\n\n'
            % (HANDSHAKES, sfx, ';\n  '.join(lines)))
    o.write('(* %-73s *)\n\n' % 'The definition, as a function so that '
            'it is not printed.')
    o.write('let %s%s =\n'
            '  let th = new_definition\n'
            '   (mk_eq(mk_var("%s%s",`:byte list`),\n'
            '          tls13_tables_bytelist 0x%x %s_hex%s)) in\n'
            '  fun () -> th;;\n\n'
            % (HANDSHAKES, sfx, HANDSHAKES, sfx, hs_size, HANDSHAKES, sfx))

    # The words of tls13_state_machine
    o.write('%s\n\n' % rule(
        'The 64-bit words of %s, at 0x%x in the file (the address 0x%x), '
        'for the base pc: for each message type, the bytes 0-7 of its entry '
        '(as a little-endian number) and the two handler pointers, '
        'word(pc + a) for a relocation R_AARCH64_RELATIVE with the addend '
        'a, word 0 for a NULL pointer.'
        % (STATE_MACHINE, file_offset(segs, sm_addr), sm_addr)))
    o.write('let %s%s = new_definition\n `%s%s pc =\n   ['
            % (STATE_MACHINE, sfx, STATE_MACHINE, sfx))
    ents = []
    for i, (rt, mt, w, h0, h1, lo) in enumerate(states):
        ws = [('word 0x%x' % lo if lo else 'word 0') +
              (':int64' if i == 0 else '')] + \
             ['word(pc + 0x%x)' % h if h else 'word 0' for h in (h0, h1)]
        ents.append('; '.join(ws))
    o.write(';\n    '.join(ents) + ']`;;\n\n')

    # The entries of tls13_handshakes
    o.write('%s\n\n' % rule(
        'The handshake types whose entries in %s are not all 0, each with its '
        'entries up to the last that is not 0 (CLIENT_HELLO).' % HANDSHAKES))
    o.write('let %s_types%s = new_definition\n `%s_types%s =\n   ['
            % ('tls13_handshake', sfx, 'tls13_handshake', sfx))
    items = []
    for t in used:
        key = wrap_list(flag_sum(t, flag_names).split(' + '), '     ',
                        sep=' +')
        key[0] = '(' + key[0].lstrip()
        body = wrap_list([MESSAGE_TYPES[v] for v in rows[t]], '      ',
                         width=76)
        body[0] = '     [' + body[0].lstrip()
        items.append('%s,\n%s])' % ('\n'.join(key), '\n'.join(body)))
    o.write(';\n    '.join(items) + ']`;;\n\n')
    o.write(TEMPLATE_HANDSHAKE_DEFS % {'s': sfx})

    # The entries of tls13_state_machine
    o.write('%s\n\n' % rule(
        'The message types whose entries in %s are not all 0, each with its '
        'record type, the type of its handshake message, its writer and its '
        'handlers for the server and the client (offsets in the image).'
        % STATE_MACHINE))
    o.write('let tls13_sm_types%s = new_definition\n `tls13_sm_types%s =\n   ['
            % (sfx, sfx))
    items = []
    for i, (rt, mt, w, h0, h1, lo) in enumerate(states):
        if rt == 0:
            continue
        hs_ = '%s,%s)' % (fname(h0), fname(h1))
        if len(hs_) + 5 > 79:
            hs_ = '%s,\n     %s)' % (fname(h0), fname(h1))
        items.append('(%s,\n     %s,%d,%d,\n     %s' % (
            MESSAGE_TYPES[i], rtname[rt], mt, w, hs_))
    o.write(';\n    '.join(items) + ']`;;\n\n')
    o.write(TEMPLATE_STATE_DEFS % {'s': sfx})
    o.write(TEMPLATE_THEOREMS % {'s': sfx, 'S': sfx.upper()})

# ---------------------------------------------------------------------------
# The parts of the output that do not depend on the library: conversions and
# lemmas (TEMPLATE_HELPERS), the accessors of the entries, and the theorems
# that connect the two forms of each table, proved by evaluation. %(s)s is
# the suffix of the names (e.g. _gcc13_O2) and %(S)s the same in upper case.
# ---------------------------------------------------------------------------

TEMPLATE_HELPERS = r'''
(* ------------------------------------------------------------------------- *)
(* Explicit lists of bytes, and conversions for long explicit lists that     *)
(* take linear time (the call-by-value evaluation of compute.ml takes        *)
(* quadratic time on them): each element of a list, APPEND of an explicit    *)
(* list, ITLIST APPEND of a list of explicit lists, and MAP. They keep the   *)
(* tails of the lists shared, so that TRANS compares them in constant time.  *)
(* ------------------------------------------------------------------------- *)

(* The list of the n bytes 0 except for the given lines (offset, bytes in    *)
(* hexadecimal).                                                             *)

let tls13_tables_bytelist =
  let tbl = Array.init 256
    (fun b -> mk_comb(`word:num->byte`,mk_small_numeral b)) in
  fun n (lines:(int*string)list) ->
    let a = Array.make n 0 in
    List.iter (fun (k,h) ->
        let m = String.length h / 2 in
        if String.length h <> 2 * m || k < 0 || k + m > n
        then failwith "tls13_tables_bytelist" else
        for i = 0 to m - 1 do
          a.(k + i) <- int_of_string ("0x" ^ String.sub h (2 * i) 2)
        done)
      lines;
    mk_list(map (fun b -> tbl.(b)) (Array.to_list a),`:byte`);;

let TLS13_TABLES_ELEMS_CONV (c:conv) =
  let rec conv tm =
    match tm with
      Comb(Comb(Const("CONS",_) as k,h),t) -> MK_COMB(AP_TERM k (c h),conv t)
    | _ -> REFL tm in
  conv;;

let TLS13_TABLES_SUFFIXES =
  let rec suffixes l acc =
    match l with
      Comb(Comb(Const("CONS",_),_),t) -> suffixes t (l::acc)
    | _ -> acc in
  fun l -> suffixes l [];;

let TLS13_TABLES_APPEND_CONV =
  let pth0,pth1 = (SPEC_ALL F_F SPEC_ALL) (CONJ_PAIR APPEND) in
  fun tm ->
    match tm with
      Comb(Comb(Const("APPEND",_),l),r) ->
        let ty = hd(snd(dest_type(type_of r))) in
        let pth0 = INST_TYPE [ty,aty] pth0
        and pth1 = INST_TYPE [ty,aty] pth1 in
        let lv = rand(lhand(concl pth0))
        and hv,tv = dest_cons(lhand(lhs(concl pth1)))
        and rv = rand(lhs(concl pth1)) in
        let rec conv l =
          match l with
            Comb(Comb(Const("CONS",_) as k,h),t) ->
              TRANS (INST [h,hv; t,tv; r,rv] pth1)
                    (AP_TERM (mk_comb(k,h)) (conv t))
          | _ -> INST [r,lv] pth0 in
        conv l
    | _ -> failwith "TLS13_TABLES_APPEND_CONV";;

let TLS13_TABLES_FLAT_CONV =
  let pth = prove
   (`ITLIST APPEND ([]:(A list)list) [] = [] /\
     ITLIST APPEND (CONS (h:A list) t) [] = APPEND h (ITLIST APPEND t [])`,
    REWRITE_TAC[ITLIST]) in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("ITLIST",_),Const("APPEND",_)),ls),_) ->
        let ty = hd(snd(dest_type(hd(snd(dest_type(type_of ls)))))) in
        let pth0,pth1 = CONJ_PAIR(INST_TYPE [ty,aty] pth) in
        let hv,tv = dest_cons(rand(rator(lhs(concl pth1)))) in
        List.fold_left (fun th l ->
            let h,t = dest_cons l in
            let th1 = INST [h,hv; t,tv] pth1 in
            let th2 = AP_TERM (rator(rand(concl th1))) th in
            TRANS th1 (TRANS th2 (TLS13_TABLES_APPEND_CONV(rand(concl th2)))))
          pth0 (TLS13_TABLES_SUFFIXES ls)
    | _ -> failwith "TLS13_TABLES_FLAT_CONV";;

let TLS13_TABLES_MAP_CONV (c:conv) =
  let pth0,pth1 = (SPEC_ALL F_F SPEC_ALL) (CONJ_PAIR MAP) in
  fun tm ->
    match tm with
      Comb(Comb(Const("MAP",_),f),l) ->
        let a,b = dest_fun_ty(type_of f) in
        let pth0 = INST_TYPE [a,aty; b,bty] pth0
        and pth1 = INST_TYPE [a,aty; b,bty] pth1 in
        let fv = rand(rator(lhs(concl pth0)))
        and hv,tv = dest_cons(rand(lhs(concl pth1))) in
        let pth0 = INST [f,fv] pth0 and pth1 = INST [f,fv] pth1 in
        List.fold_left (fun th l ->
            let h,t = dest_cons l in
            let th1 = INST [h,hv; t,tv] pth1 in
            let ctm = rand(concl th1) in
            TRANS th1 (MK_COMB(AP_TERM (rator(rator ctm))
                                       (c(rand(rator ctm))),th)))
          pth0 (TLS13_TABLES_SUFFIXES l)
    | _ -> failwith "TLS13_TABLES_MAP_CONV";;

(* A conversion that remembers its results.                                  *)

let TLS13_TABLES_MEMO_CONV (c:conv) =
  let cache = Hashtbl.create 64 in
  fun tm ->
    try Hashtbl.find cache tm
    with Not_found -> let th = c tm in Hashtbl.add cache tm th; th;;

(* REPLICATE n x for a numeral n.                                            *)

let TLS13_TABLES_REPLICATE_CONV tm =
  match tm with
    Comb(Comb(Const("REPLICATE",_),n),_) when is_numeral n ->
      if dest_numeral n =/ num_0 then REWR_CONV (CONJUNCT1 REPLICATE) tm
      else (LAND_CONV num_CONV THENC REWR_CONV (CONJUNCT2 REPLICATE)) tm
  | _ -> failwith "TLS13_TABLES_REPLICATE_CONV";;

(* ------------------------------------------------------------------------- *)
(* Lemmas: lookups in lists of pairs (the first entry with the key, or a     *)
(* default), concatenations of lists of the same length, the bytes of 32-bit *)
(* words, and reads of parts of a region of memory with known contents.      *)
(* ------------------------------------------------------------------------- *)

let TLS13_TABLES_LOOKUP = prove
 (`!(P:A->bool) (l:(num#A)list) d t.
        ALL (\p. P(SND p)) l /\ P d
        ==> P(ITLIST (\p r. if FST p = t then SND p else r) l d)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let TLS13_TABLES_LOOKUP_DEFAULT = prove
 (`!(l:(num#A)list) d t.
        ~MEM t (MAP FST l)
        ==> ITLIST (\p r. if FST p = t then SND p else r) l d = d`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MAP; MEM; DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let TLS13_TABLES_ITLIST_APPEND = prove
 (`!(l:(A list)list) b. ITLIST APPEND l b = APPEND (ITLIST APPEND l []) b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; APPEND] THEN GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[APPEND_ASSOC]);;

let TLS13_TABLES_FLAT_SEQ_SUC = prove
 (`!(f:num->A list) n.
        ITLIST APPEND (list_of_seq f (SUC n)) [] =
        APPEND (ITLIST APPEND (list_of_seq f n) []) (f n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[list_of_seq; ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
  GEN_REWRITE_TAC LAND_CONV [TLS13_TABLES_ITLIST_APPEND] THEN
  REWRITE_TAC[]);;

let TLS13_TABLES_FLAT_SEQ = prove
 (`!(f:num->A list) c n.
        (!i. i < n ==> LENGTH(f i) = c)
        ==> LENGTH(ITLIST APPEND (list_of_seq f n) []) = c * n /\
            !i j. i < n /\ j < c
                  ==> EL (c * i + j) (ITLIST APPEND (list_of_seq f n) []) =
                      EL j (f i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; ITLIST; LENGTH; MULT_CLAUSES; CONJUNCT1 LT];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `i < n ==> i < SUC n`]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH((f:num->A list) n) = c` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TLS13_TABLES_FLAT_SEQ_SUC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i:num = n` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `~(c * n + j < c * n)`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `i < n /\ c * i + j < c * n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC LTE_TRANS `c * (i + 1)` THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[]]]);;

let TLS13_TABLES_ALL_FLAT_SEQ = prove
 (`!(P:A->bool) f n.
        (!i. i < n ==> ALL P (f i))
        ==> ALL P (ITLIST APPEND (list_of_seq f n) [])`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; ITLIST; ALL; TLS13_TABLES_FLAT_SEQ_SUC] THEN
  REWRITE_TAC[ALL_APPEND] THEN DISCH_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let TLS13_TABLES_ALL_REPLICATE = prove
 (`!(P:A->bool) n x. ALL P (REPLICATE n x) <=> n = 0 \/ P x`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; ALL; NOT_SUC] THEN
  MESON_TAC[]);;

let TLS13_TABLES_NUM_OF_BYTELIST = prove
 (`!l:byte list. num_of_wordlist l = num_of_bytelist l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[num_of_wordlist; num_of_bytelist] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let TLS13_TABLES_BYTES32 = prove
 (`!l. ALL (\x. x < 2 EXP 32) l
       ==> num_of_wordlist
            (ITLIST APPEND (MAP (bytelist_of_num 4) l) []:byte list) =
           num_of_wordlist(MAP (word:num->int32) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ITLIST; ALL; num_of_wordlist] THEN
  STRIP_TAC THEN
  REWRITE_TAC[NUM_OF_WORDLIST_APPEND; LENGTH_BYTELIST_OF_NUM] THEN
  ASM_SIMP_TAC[TLS13_TABLES_NUM_OF_BYTELIST; NUM_OF_BYTELIST_OF_NUM] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let TLS13_TABLES_WORD64_BYTE = prove
 (`!(l:int64 list) n f.
        n < LENGTH l /\ f < 8
        ==> (num_of_wordlist l DIV 2 EXP (8 * (8 * n + f))) MOD 2 EXP 8 =
            (val(EL n l) DIV 2 EXP (8 * f)) MOD 2 EXP 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:int64 list`; `n:num`] NUM_OF_WORDLIST_EL) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * (8 * n + f) = 64 * n + 8 * f`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  ABBREV_TAC `x = num_of_wordlist (l:int64 list) DIV 2 EXP (64 * n)` THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN 64 (8 * f + 8) = 8 * f + 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let TLS13_TABLES_READ_WBYTES = prove
 (`!(m:(S,int64->byte)component) b n d k s.
        read (m :> bytes(b,n)) s = d /\ k + dimindex(:N) DIV 8 <= n
        ==> read (m :> wbytes(word_add b (word k))) s:N word =
            word((d DIV 2 EXP (8 * k)) MOD 2 EXP (8 * dimindex(:N) DIV 8))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `8 * x DIV 8 = 8 * (x DIV 8)`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let TLS13_TABLES_DIMINDEX_DIV8 = prove
 (`8 * dimindex(:8) DIV 8 = 8 /\ dimindex(:8) DIV 8 = 1 /\
   8 * dimindex(:32) DIV 8 = 32 /\ dimindex(:32) DIV 8 = 4 /\
   8 * dimindex(:64) DIV 8 = 64 /\ dimindex(:64) DIV 8 = 8`,
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

'''[1:]

TEMPLATE_HANDSHAKE_DEFS = r'''
(* The entries of a handshake type t, as in the table (none if t is not      *)
(* there), and its row of 32 entries in tls13_handshakes, those entries      *)
(* followed by 0 (CLIENT_HELLO).                                             *)

let tls13_handshake%(s)s = new_definition
 `tls13_handshake%(s)s t =
    ITLIST (\p l. if FST p = t then SND p else l)
           tls13_handshake_types%(s)s []`;;

let tls13_handshake_row%(s)s = new_definition
 `tls13_handshake_row%(s)s t =
    APPEND (tls13_handshake%(s)s t)
     (REPLICATE (32 - LENGTH(tls13_handshake%(s)s t)) CLIENT_HELLO)`;;

'''[1:]

TEMPLATE_STATE_DEFS = r'''
(* The entry of a message type i, as in the table ((0,0,0,0,0) if i is not   *)
(* there), and its fields: the record type, the type of the handshake        *)
(* message, the writer, and the handler for j = 0 (the server) and j = 1     *)
(* (the client), word 0 for none and word(pc + a) for the function at a.     *)

let tls13_sm_entry%(s)s = new_definition
 `tls13_sm_entry%(s)s i =
    ITLIST (\p r. if FST p = i then SND p else r)
           tls13_sm_types%(s)s (0,0,0,0,0)`;;

let tls13_sm_record_type%(s)s = new_definition
 `tls13_sm_record_type%(s)s i = FST(tls13_sm_entry%(s)s i)`;;

let tls13_sm_message_type%(s)s = new_definition
 `tls13_sm_message_type%(s)s i = FST(SND(tls13_sm_entry%(s)s i))`;;

let tls13_sm_writer%(s)s = new_definition
 `tls13_sm_writer%(s)s i = FST(SND(SND(tls13_sm_entry%(s)s i)))`;;

let tls13_sm_handler_offset%(s)s = new_definition
 `tls13_sm_handler_offset%(s)s i j =
    if j = 0 then FST(SND(SND(SND(tls13_sm_entry%(s)s i))))
    else SND(SND(SND(SND(tls13_sm_entry%(s)s i))))`;;

let tls13_sm_handler%(s)s = new_definition
 `tls13_sm_handler%(s)s pc i j =
    if tls13_sm_handler_offset%(s)s i j = 0 then word 0:int64
    else word(pc + tls13_sm_handler_offset%(s)s i j)`;;

'''[1:]

TEMPLATE_THEOREMS = r'''
(* ------------------------------------------------------------------------- *)
(* Evaluation of the entries (call by value).                                *)
(* ------------------------------------------------------------------------- *)

let TLS13_TABLES_CONV%(S)s =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   [ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL;
    tls13_handshake%(s)s; tls13_handshake_row%(s)s;
    tls13_handshake_types%(s)s; tls13_sm_entry%(s)s;
    tls13_sm_types%(s)s; tls13_sm_record_type%(s)s;
    tls13_sm_message_type%(s)s; tls13_sm_writer%(s)s;
    tls13_sm_handler_offset%(s)s; tls13_sm_handler%(s)s] cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`list_of_seq:(num->A)->num->A list`,2,LIST_OF_SEQ_CONV)
    cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* The handshake types: the keys of the table, the entries of the others,    *)
(* the lengths of the rows and the bounds of their entries.                  *)
(* ------------------------------------------------------------------------- *)

let TLS13_HANDSHAKE_KEYS%(S)s =
  TLS13_TABLES_CONV%(S)s `MAP FST tls13_handshake_types%(s)s`;;

let TLS13_HANDSHAKE_DEFAULT%(S)s = prove
 (`!t. ~MEM t (MAP FST tls13_handshake_types%(s)s)
       ==> tls13_handshake%(s)s t = [] /\
           tls13_handshake_row%(s)s t = REPLICATE 32 CLIENT_HELLO`,
  SIMP_TAC[tls13_handshake_row%(s)s; tls13_handshake%(s)s;
           TLS13_TABLES_LOOKUP_DEFAULT] THEN
  REWRITE_TAC[APPEND; LENGTH; SUB_0]);;

let TLS13_HANDSHAKE_ROW_LENGTH%(S)s = prove
 (`!t. LENGTH(tls13_handshake_row%(s)s t) = 32`,
  GEN_TAC THEN REWRITE_TAC[tls13_handshake_row%(s)s] THEN
  MP_TAC(ISPECL [`\l:num list. LENGTH l <= 32`;
                 `tls13_handshake_types%(s)s`; `[]:num list`; `t:num`]
          TLS13_TABLES_LOOKUP) THEN
  REWRITE_TAC[GSYM tls13_handshake%(s)s] THEN ANTS_TAC THENL
   [CONV_TAC(RAND_CONV(TLS13_TABLES_CONV%(S)s)) THEN
    CONV_TAC TLS13_TABLES_CONV%(S)s;
    REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC]);;

let TLS13_HANDSHAKE_ROW_BOUND%(S)s = prove
 (`!t. ALL (\x. x <= APPLICATION_DATA) (tls13_handshake_row%(s)s t)`,
  GEN_TAC THEN REWRITE_TAC[tls13_handshake_row%(s)s] THEN
  MP_TAC(ISPECL [`\l:num list. ALL (\x. x <= APPLICATION_DATA) l`;
                 `tls13_handshake_types%(s)s`; `[]:num list`; `t:num`]
          TLS13_TABLES_LOOKUP) THEN
  REWRITE_TAC[GSYM tls13_handshake%(s)s] THEN ANTS_TAC THENL
   [CONV_TAC TLS13_TABLES_CONV%(S)s;
    SIMP_TAC[ALL_APPEND; TLS13_TABLES_ALL_REPLICATE; LE_0]]);;

(* The row of a numeral t as an explicit list.                               *)

let TLS13_HANDSHAKE_ROW_CONV%(S)s =
  let keys = dest_list(rhs(concl TLS13_HANDSHAKE_KEYS%(S)s)) in
  let zth = TLS13_TABLES_CONV%(S)s `REPLICATE 32 CLIENT_HELLO` in
  let dth = GEN_ALL(TRANS (CONJUNCT2(UNDISCH_ALL(SPEC_ALL
              (REWRITE_RULE[TLS13_HANDSHAKE_KEYS%(S)s]
                 TLS13_HANDSHAKE_DEFAULT%(S)s)))) zth) in
  let dth = DISCH_ALL dth in
  let rows = map (fun k ->
    let tm = mk_comb(`tls13_handshake_row%(s)s`,k) in
    k,TLS13_TABLES_CONV%(S)s tm) keys in
  fun tm ->
    match tm with
      Comb(Const("tls13_handshake_row%(s)s",_),k) when is_numeral k ->
       (try assoc k rows with Failure _ ->
        let th = SPEC k (GEN `t:num` dth) in
        MP th (EQT_ELIM(TLS13_TABLES_CONV%(S)s (lhand(concl th)))))
    | _ -> failwith "TLS13_HANDSHAKE_ROW_CONV%(S)s";;

(* ------------------------------------------------------------------------- *)
(* tls13_handshakes: its bytes are those of the rows of the handshake types  *)
(* 0, ..., 255, each entry as 4 bytes (little-endian).                       *)
(* ------------------------------------------------------------------------- *)

let TLS13_HANDSHAKES_ROWS%(S)s =
  let tm =
   `ITLIST APPEND
     (MAP (bytelist_of_num 4)
       (ITLIST APPEND
         (list_of_seq tls13_handshake_row%(s)s 256) [])) []` in
  let conv =
    RATOR_CONV(RAND_CONV(RAND_CONV
     (RATOR_CONV(RAND_CONV
       (LIST_OF_SEQ_CONV THENC
        TLS13_TABLES_ELEMS_CONV TLS13_HANDSHAKE_ROW_CONV%(S)s)) THENC
      TLS13_TABLES_FLAT_CONV))) THENC
    RATOR_CONV(RAND_CONV(TLS13_TABLES_MAP_CONV
     (TLS13_TABLES_MEMO_CONV BYTELIST_OF_NUM_CONV))) THENC
    TLS13_TABLES_FLAT_CONV in
  TRANS (tls13_handshakes%(s)s()) (SYM(conv tm));;

let TLS13_HANDSHAKES_LENGTH%(S)s =
  (RAND_CONV(REWR_CONV(tls13_handshakes%(s)s())) THENC LENGTH_CONV)
   `LENGTH tls13_handshakes%(s)s`;;

let TLS13_HANDSHAKES_WORDS%(S)s = prove
 (`num_of_wordlist tls13_handshakes%(s)s =
   num_of_wordlist
    (MAP (word:num->int32)
      (ITLIST APPEND (list_of_seq tls13_handshake_row%(s)s 256) []))`,
  REWRITE_TAC[TLS13_HANDSHAKES_ROWS%(S)s] THEN
  MATCH_MP_TAC TLS13_TABLES_BYTES32 THEN
  MATCH_MP_TAC TLS13_TABLES_ALL_FLAT_SEQ THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `i:num` TLS13_HANDSHAKE_ROW_BOUND%(S)s) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let TLS13_HANDSHAKES_ENTRY%(S)s = prove
 (`!t k. t < 256 /\ k < 32
         ==> (num_of_wordlist tls13_handshakes%(s)s DIV
              2 EXP (8 * (128 * t + 4 * k))) MOD 2 EXP 32 =
             EL k (tls13_handshake_row%(s)s t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TLS13_HANDSHAKES_WORDS%(S)s] THEN
  MP_TAC(ISPECL [`tls13_handshake_row%(s)s`; `32`; `256`]
     TLS13_TABLES_FLAT_SEQ) THEN
  REWRITE_TAC[TLS13_HANDSHAKE_ROW_LENGTH%(S)s] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`t:num`; `k:num`]))
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * (128 * t + 4 * k) = 32 * (32 * t + k)`] THEN
  MP_TAC(ISPECL [`MAP (word:num->int32)
                   (ITLIST APPEND
                     (list_of_seq tls13_handshake_row%(s)s 256) [])`;
                 `32 * t + k`] NUM_OF_WORDLIST_EL) THEN
  REWRITE_TAC[DIMINDEX_32; LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `32 * t + k < 32 * 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_MAP; VAL_WORD; DIMINDEX_32]] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`tls13_handshake_row%(s)s`; `32`; `256`]
     TLS13_TABLES_FLAT_SEQ) THEN
  REWRITE_TAC[TLS13_HANDSHAKE_ROW_LENGTH%(S)s] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:num`; `k:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND%(S)s) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH%(S)s] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* In memory: the entry k of the handshake type t, from the contents of the  *)
(* table at b, e.g. b = word(pc + data_tls13_handshakes).                    *)

let TLS13_HANDSHAKES_READ%(S)s = prove
 (`!(m:(S,int64->byte)component) s b t k.
        read (m :> bytes(b,32768)) s =
        num_of_wordlist tls13_handshakes%(s)s /\
        t < 256 /\ k < 32
        ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
            word(EL k (tls13_handshake_row%(s)s t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BYTES32_WBYTES] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`;
                 `num_of_wordlist tls13_handshakes%(s)s`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TLS13_HANDSHAKES_ENTRY%(S)s THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The message types of the state machine: the keys of the table, the        *)
(* entries of the others, and the bounds of the fields.                      *)
(* ------------------------------------------------------------------------- *)

let TLS13_SM_KEYS%(S)s =
  TLS13_TABLES_CONV%(S)s `MAP FST tls13_sm_types%(s)s`;;

let TLS13_SM_DEFAULT%(S)s = prove
 (`!i. ~MEM i (MAP FST tls13_sm_types%(s)s)
       ==> tls13_sm_entry%(s)s i = (0,0,0,0,0)`,
  SIMP_TAC[tls13_sm_entry%(s)s; TLS13_TABLES_LOOKUP_DEFAULT]);;

let TLS13_SM_BOUNDS%(S)s = prove
 (`!i. tls13_sm_record_type%(s)s i < 256 /\
       tls13_sm_message_type%(s)s i < 256 /\
       tls13_sm_writer%(s)s i < 256`,
  GEN_TAC THEN REWRITE_TAC[tls13_sm_record_type%(s)s;
    tls13_sm_message_type%(s)s; tls13_sm_writer%(s)s;
    tls13_sm_entry%(s)s] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\x:num#num#num#num#num.
      FST x < 256 /\ FST(SND x) < 256 /\ FST(SND(SND x)) < 256`
   TLS13_TABLES_LOOKUP)) THEN
  CONV_TAC TLS13_TABLES_CONV%(S)s);;

(* ------------------------------------------------------------------------- *)
(* tls13_state_machine: for each message type, the word of its record type,  *)
(* message type and writer (bytes 0, 1 and 2), and its two handlers.         *)
(* ------------------------------------------------------------------------- *)

let TLS13_STATE_MACHINE_ENTRIES%(S)s = prove
 (`!pc. tls13_state_machine%(s)s pc =
        ITLIST APPEND
         (list_of_seq
           (\i. [word(tls13_sm_record_type%(s)s i +
                      256 * tls13_sm_message_type%(s)s i +
                      65536 * tls13_sm_writer%(s)s i):int64;
                 tls13_sm_handler%(s)s pc i 0;
                 tls13_sm_handler%(s)s pc i 1]) 21) []`,
  GEN_TAC THEN REWRITE_TAC[tls13_state_machine%(s)s] THEN
  CONV_TAC(RAND_CONV TLS13_TABLES_CONV%(S)s) THEN REWRITE_TAC[]);;

let TLS13_STATE_MACHINE_LENGTH%(S)s = prove
 (`!pc. LENGTH(tls13_state_machine%(s)s pc) = 63`,
  GEN_TAC THEN REWRITE_TAC[tls13_state_machine%(s)s] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let TLS13_STATE_MACHINE_FIELDS%(S)s = prove
 (`!pc i.
     i < 21
     ==> (num_of_wordlist(tls13_state_machine%(s)s pc) DIV
          2 EXP (8 * (24 * i))) MOD 2 EXP 8 =
         tls13_sm_record_type%(s)s i /\
         (num_of_wordlist(tls13_state_machine%(s)s pc) DIV
          2 EXP (8 * (24 * i + 1))) MOD 2 EXP 8 =
         tls13_sm_message_type%(s)s i /\
         (num_of_wordlist(tls13_state_machine%(s)s pc) DIV
          2 EXP (8 * (24 * i + 2))) MOD 2 EXP 8 =
         tls13_sm_writer%(s)s i /\
         (num_of_wordlist(tls13_state_machine%(s)s pc) DIV
          2 EXP (8 * (24 * i + 8))) MOD 2 EXP 64 =
         val(tls13_sm_handler%(s)s pc i 0) /\
         (num_of_wordlist(tls13_state_machine%(s)s pc) DIV
          2 EXP (8 * (24 * i + 16))) MOD 2 EXP 64 =
         val(tls13_sm_handler%(s)s pc i 1)`,
  let lth = prove
   (`!i. i < 21
         ==> ((tls13_sm_record_type%(s)s i +
               256 * tls13_sm_message_type%(s)s i +
               65536 * tls13_sm_writer%(s)s i) MOD 2 EXP 64 DIV
              2 EXP (8 * 0)) MOD 2 EXP 8 = tls13_sm_record_type%(s)s i /\
             ((tls13_sm_record_type%(s)s i +
               256 * tls13_sm_message_type%(s)s i +
               65536 * tls13_sm_writer%(s)s i) MOD 2 EXP 64 DIV
              2 EXP (8 * 1)) MOD 2 EXP 8 = tls13_sm_message_type%(s)s i /\
             ((tls13_sm_record_type%(s)s i +
               256 * tls13_sm_message_type%(s)s i +
               65536 * tls13_sm_writer%(s)s i) MOD 2 EXP 64 DIV
              2 EXP (8 * 2)) MOD 2 EXP 8 = tls13_sm_writer%(s)s i`,
    CONV_TAC(EXPAND_CASES_CONV THENC TLS13_TABLES_CONV%(S)s)) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\i. [word(tls13_sm_record_type%(s)s i +
               256 * tls13_sm_message_type%(s)s i +
               65536 * tls13_sm_writer%(s)s i):int64;
          tls13_sm_handler%(s)s pc i 0;
          tls13_sm_handler%(s)s pc i 1]`; `3`; `21`]
   TLS13_TABLES_FLAT_SEQ) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[GSYM TLS13_STATE_MACHINE_ENTRIES%(S)s]] THEN
  DISCH_THEN(fun th -> let th' = CONJUNCT2 th in
    MP_TAC(SPECL [`i:num`; `0`] th') THEN
    MP_TAC(SPECL [`i:num`; `1`] th') THEN
    MP_TAC(SPECL [`i:num`; `2`] th')) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3 /\ 1 < 3 /\ 2 < 3`; ADD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `24 * i = 8 * (3 * i)`;
              ARITH_RULE `24 * i + f = 8 * (3 * i) + f`] THEN
  SUBGOAL_THEN `3 * i < 63 /\ 3 * i + 1 < 63 /\ 3 * i + 2 < 63`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM(ARITH_RULE `8 * (8 * n + 0) = 8 * (8 * n)`)] THEN
  ASM_SIMP_TAC[TLS13_TABLES_WORD64_BYTE; ARITH_RULE `0 < 8 /\ 1 < 8 /\ 2 < 8`;
               TLS13_STATE_MACHINE_LENGTH%(S)s] THEN
  ASM_SIMP_TAC[lth; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `8 * (8 * (3 * i) + 8) = 64 * (3 * i + 1) /\
                          8 * (8 * (3 * i) + 16) = 64 * (3 * i + 2)`] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; NUM_OF_WORDLIST_EL] THEN
  ASM_REWRITE_TAC[TLS13_STATE_MACHINE_LENGTH%(S)s]);;

(* In memory: the fields of the message type i, from the contents of the     *)
(* table at b, e.g. b = word(pc + data_tls13_state_machine).                 *)

let TLS13_STATE_MACHINE_READ%(S)s = prove
 (`!(m:(S,int64->byte)component) s b pc i.
        read (m :> bytes(b,504)) s =
        num_of_wordlist(tls13_state_machine%(s)s pc) /\
        i < 21
        ==> read (m :> bytes8(word_add b (word(24 * i)))) s =
            word(tls13_sm_record_type%(s)s i) /\
            read (m :> bytes8(word_add b (word(24 * i + 1)))) s =
            word(tls13_sm_message_type%(s)s i) /\
            read (m :> bytes8(word_add b (word(24 * i + 2)))) s =
            word(tls13_sm_writer%(s)s i) /\
            read (m :> bytes64(word_add b (word(24 * i + 8)))) s =
            tls13_sm_handler%(s)s pc i 0 /\
            read (m :> bytes64(word_add b (word(24 * i + 16)))) s =
            tls13_sm_handler%(s)s pc i 1`,
  let tac ty k =
    MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `504`;
                   `num_of_wordlist(tls13_state_machine%(s)s pc)`;
                   k; `s:S`]
           (INST_TYPE [ty,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
    ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[WORD_VAL] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `i:num`] TLS13_STATE_MACHINE_FIELDS%(S)s) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BYTES8_WBYTES; BYTES64_WBYTES] THEN
  REPEAT CONJ_TAC THENL
   [tac `:8` `24 * i`; tac `:8` `24 * i + 1`; tac `:8` `24 * i + 2`;
    tac `:64` `24 * i + 8`; tac `:64` `24 * i + 16`]);;
'''[1:]

if __name__ == '__main__':
    main()
