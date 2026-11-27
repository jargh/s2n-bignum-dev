#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Generate the offsets of the fields of s2n-tls's structures, as compiled
# into the library built by build.sh, and the values of its error codes, as
# a HOL Light file for common/layout.ml.
#
# Usage: gen_offsets.py OUTDIR S2N_TLS_SRC > offsets.ml
#
# A probe that only declares one variable of each structure below is
# compiled with the flags of one of the library's own objects (taken from
# the CMake build in OUTDIR/s2n) and -g, and the layout of the structures is
# read from its debug information with llvm-dwarfdump. For a field f of
# struct s the names are s__f (its offset) and s__f_size (its size); for a
# bit-field, s__f is the offset of the byte that holds its lowest bit and
# s__f_bit the position of that bit in the byte; s_size is the size of s.
# Nested structures are flattened: s__f__g is field g of field f.

import os, re, subprocess, sys, tempfile

# The header for each structure, relative to the s2n-tls tree. A name
# written as 'typedef NAME' is a typedef of an (anonymous) structure.
STRUCTS = [
    ('s2n_blob', 'utils/s2n_blob.h'),
    ('s2n_stuffer', 'stuffer/s2n_stuffer.h'),
    ('s2n_stuffer_reservation', 'stuffer/s2n_stuffer.h'),
    ('s2n_client_hello', 'tls/s2n_client_hello.h'),
    ('typedef s2n_parsed_extension', 'tls/extensions/s2n_extension_list.h'),
    ('typedef s2n_parsed_extensions_list', 'tls/extensions/s2n_extension_list.h'),
    ('s2n_connection', 'tls/s2n_connection.h'),
    ('s2n_crypto_parameters', 'tls/s2n_crypto.h'),
    ('s2n_kex_parameters', 'tls/s2n_crypto.h'),
    ('s2n_handshake_parameters', 'tls/s2n_handshake.h'),
    ('s2n_handshake', 'tls/s2n_handshake.h'),
    ('s2n_security_policy', 'tls/s2n_security_policies.h'),
    ('s2n_cipher_preferences', 'tls/s2n_cipher_preferences.h'),
    ('s2n_ecc_preferences', 'tls/s2n_ecc_preferences.h'),
    ('s2n_kem_preferences', 'tls/s2n_kem_preferences.h'),
    ('s2n_signature_preferences', 'tls/s2n_signature_scheme.h'),
    ('s2n_cipher_suite', 'tls/s2n_cipher_suites.h'),
    ('s2n_ecc_evp_params', 'crypto/s2n_ecc_evp.h'),
    ('s2n_psk_parameters', 'tls/s2n_psk.h'),
    ('s2n_early_data_config', 'tls/s2n_early_data.h'),
    ('s2n_config', 'tls/s2n_config.h'),
    ('typedef s2n_extension_type', 'tls/extensions/s2n_extension_type.h'),
    ('typedef s2n_extension_type_list',
     'tls/extensions/s2n_extension_type_lists.h'),
    ('s2n_kex', 'tls/s2n_kex.h'),
    ('s2n_kem', 'tls/s2n_kem.h'),
    ('s2n_kem_group', 'tls/s2n_kem.h'),
]

# Enumerations whose values are wanted, as (enumerator prefix, a header in
# which an enumerator with that prefix is declared, the name of the type,
# for a variable of it in the probe so that the type is in the debug
# information). All enumerators of the enumeration types that have one
# with the prefix are listed.
ENUMS = [
    ('S2N_ERR_', 'error/s2n_errno.h', 's2n_error'),
    ('CLIENT_HELLO', 'tls/s2n_handshake.h', None),
    ('NEGOTIATED', 'tls/s2n_handshake_type.h', 's2n_handshake_type_flag'),
    ('TLS12_PERFECT_FORWARD_SECRECY', 'tls/s2n_handshake_type.h',
     's2n_tls12_handshake_type_flag'),
    ('HELLO_RETRY_REQUEST', 'tls/s2n_handshake_type.h',
     's2n_tls13_handshake_type_flag'),
    ('S2N_EXTENSION_', 'api/s2n.h', 's2n_tls_extension_type'),
    ('S2N_SERVER', 'api/s2n.h', 's2n_mode'),
    ('S2N_TLS_ALERT_CLOSE_NOTIFY', 'tls/s2n_alerts.h', 's2n_tls_alert_code'),
    ('S2N_EXTENSION_LIST_IDS_COUNT', 'tls/extensions/s2n_extension_list.h',
     's2n_extension_list_id'),
]

# Macros whose values are wanted: the probe gives each its value as an
# enumerator MACRO_PREFIX + name of an enumeration of its own, whose names
# are then listed without the prefix.
MACROS = [
    ('api/s2n.h', ['S2N_SSLv2', 'S2N_SSLv3', 'S2N_TLS10', 'S2N_TLS11',
                   'S2N_TLS12', 'S2N_TLS13']),
    ('tls/s2n_alerts.h', ['S2N_TLS_ALERT_LEVEL_WARNING',
                          'S2N_TLS_ALERT_LEVEL_FATAL']),
    ('tls/s2n_tls_parameters.h',
     ['TLS_CHANGE_CIPHER_SPEC', 'TLS_ALERT', 'TLS_HANDSHAKE',
      'TLS_APPLICATION_DATA', 'TLS_HANDSHAKE_HEADER_LENGTH',
      'TLS_PSK_KE_MODE', 'TLS_PSK_DHE_KE_MODE',
      'TLS_EXTENSION_SERVER_NAME', 'TLS_EXTENSION_MAX_FRAG_LEN',
      'TLS_EXTENSION_STATUS_REQUEST', 'TLS_EXTENSION_SUPPORTED_GROUPS',
      'TLS_EXTENSION_EC_POINT_FORMATS', 'TLS_EXTENSION_SIGNATURE_ALGORITHMS',
      'TLS_EXTENSION_ALPN', 'TLS_EXTENSION_SCT_LIST', 'TLS_EXTENSION_EMS',
      'TLS_EXTENSION_SESSION_TICKET', 'TLS_EXTENSION_PRE_SHARED_KEY',
      'TLS_EXTENSION_CERT_AUTHORITIES', 'TLS_EXTENSION_RENEGOTIATION_INFO',
      'TLS_EXTENSION_NPN', 'TLS_EXTENSION_EARLY_DATA',
      'TLS_EXTENSION_SUPPORTED_VERSIONS', 'TLS_EXTENSION_COOKIE',
      'TLS_EXTENSION_PSK_KEY_EXCHANGE_MODES', 'TLS_EXTENSION_KEY_SHARE',
      'TLS_EXTENSION_QUIC_TRANSPORT_PARAMETERS',
      'TLS_EXTENSION_PQ_KEM_PARAMETERS']),
    ('tls/extensions/s2n_extension_type.h',
     ['S2N_SUPPORTED_EXTENSIONS_COUNT']),
]
MACRO_PREFIX = 's2n_offsets_probe_macro_'

def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode:
        errs = [l for l in r.stderr.splitlines() if 'error' in l][:5]
        sys.exit('gen_offsets.py: %s failed:\n%s' % (cmd[0], '\n'.join(errs)))
    return r.stdout

def compile_flags(outdir, srcdir):
    """The compiler and flags of s2n-tls's stuffer object in the build."""
    cmds = run(['ninja', '-C', os.path.join(outdir, 's2n'), '-t', 'commands',
                'lib/libs2n.so.1.0.0'])
    line = next(l for l in cmds.splitlines()
                if l.rstrip().endswith('stuffer/s2n_stuffer.c'))
    words = line.split()
    cc, flags, skip = words[0], [], False
    for w in words[1:]:
        if skip:
            skip = False; continue
        if w in ('-o', '-MT', '-MF', '-c'):
            skip = w != '-c'; continue
        if w in ('-MD',) or w.endswith('.c'):
            continue
        flags.append(w)
    return cc, flags

def dies(text):
    """(depth, tag, {attribute: value}) for each DIE of llvm-dwarfdump."""
    out = []; cur = None
    for l in text.splitlines():
        m = re.match(r'^0x[0-9a-f]+:(\s+)(DW_TAG_\w+)', l)
        if m:
            cur = [len(m.group(1)), m.group(2), {}, int(l.split(':')[0], 16)]
            out.append(cur); continue
        m = re.match(r'^\s+(DW_AT_\w+)\s+\((.*)\)\s*$', l)
        if m and cur is not None:
            cur[2][m.group(1)] = m.group(2)
    return out

def num(v):
    v = v.split()[0]
    return int(v, 16) if v.startswith('0x') else int(v)

def main():
    outdir, srcdir = sys.argv[1:3]
    cc, flags = compile_flags(outdir, srcdir)
    work = tempfile.mkdtemp(dir=os.environ.get('TMPDIR'))
    probe = os.path.join(work, 'probe.c'); obj = os.path.join(work, 'probe.o')
    with open(probe, 'w') as f:
        for h in sorted(set(h for s, h in STRUCTS)):
            f.write('#include "%s"\n' % h)
        for h in sorted(set(h for p_, h, t_ in ENUMS) |
                        set(h for h, ms in MACROS)):
            f.write('#include "%s"\n' % h)
        # Use each enumeration type so that its enumerators are in the
        # debug information
        for p_, h, t_ in ENUMS:
            if t_ is not None:
                f.write('%s s2n_offsets_probe_%s;\n' % (t_, t_))
        f.write('enum s2n_offsets_probe_macros {\n%s\n};\n' % ',\n'.join(
            '  %s%s = %s' % (MACRO_PREFIX, m, m) for h, ms in MACROS for m in ms))
        f.write('enum s2n_offsets_probe_macros s2n_offsets_probe_macros_var;\n')
        f.write('int s2n_offsets_probe_enum = S2N_ERR_T_OK;\n')
        for s, h in STRUCTS:
            if s.startswith('typedef '):
                f.write('%s s2n_offsets_probe_%s;\n' % (s[8:], s[8:]))
            else:
                f.write('struct %s s2n_offsets_probe_%s;\n' % (s, s))
    run([cc] + flags + ['-g', '-fno-diagnostics-show-caret', '-c', probe,
                        '-o', obj])
    dw = dies(run(['llvm-dwarfdump', '--debug-info', obj]))
    # Index the DIEs by offset, and find each structure type's members
    byoff = {d[3]: i for i, d in enumerate(dw)}
    def ref(v):
        m = re.match(r'0x([0-9a-f]+)', v)
        return int(m.group(1), 16) if m else None
    def strip_type(o):
        """Follow typedefs and qualifiers to a structure, if any."""
        while o is not None and o in byoff:
            d = dw[byoff[o]]
            if d[1] == 'DW_TAG_structure_type':
                return byoff[o]
            if d[1] in ('DW_TAG_typedef', 'DW_TAG_const_type',
                        'DW_TAG_volatile_type'):
                o = ref(d[2].get('DW_AT_type', '')); continue
            return None
        return None
    def size_of(o):
        while o is not None and o in byoff:
            d = dw[byoff[o]]
            if 'DW_AT_byte_size' in d[2]:
                return num(d[2]['DW_AT_byte_size'])
            if d[1] == 'DW_TAG_array_type':
                n = 1
                for j in range(byoff[o] + 1, len(dw)):
                    if dw[j][0] <= d[0]:
                        break
                    if dw[j][1] == 'DW_TAG_subrange_type':
                        a = dw[j][2]
                        n *= num(a['DW_AT_count']) if 'DW_AT_count' in a else \
                             num(a['DW_AT_upper_bound']) + 1
                return n * size_of(ref(d[2].get('DW_AT_type', '')))
            o = ref(d[2].get('DW_AT_type', ''))
        return 0
    def members(i):
        d = dw[i]; out = []
        for j in range(i + 1, len(dw)):
            if dw[j][0] <= d[0]:
                break
            if dw[j][0] == d[0] + 2 and dw[j][1] == 'DW_TAG_member':
                out.append(dw[j][2])
        return out
    rows = []
    def walk(i, prefix, base):
        for a in members(i):
            name = a.get('DW_AT_name', '"?"').strip('"')
            t = ref(a.get('DW_AT_type', ''))
            if 'DW_AT_data_bit_offset' in a:
                bit = num(a['DW_AT_data_bit_offset'])
                rows.append((prefix + name, base + bit // 8))
                rows.append((prefix + name + '_bit', bit % 8))
                rows.append((prefix + name + '_bits', num(a['DW_AT_bit_size'])))
                continue
            off = base + num(a.get('DW_AT_data_member_location', '0'))
            rows.append((prefix + name, off))
            rows.append((prefix + name + '_size', size_of(t), 'size'))
            k = strip_type(t)
            if k is not None:
                walk(k, prefix + name + '__', off)
    for s, h in STRUCTS:
        if s.startswith('typedef '):
            s = s[8:]
            t = next(d for d in dw if d[1] == 'DW_TAG_typedef' and
                     d[2].get('DW_AT_name', '').strip('"') == s)
            i = strip_type(ref(t[2]['DW_AT_type']))
        else:
            i = next(k for k, d in enumerate(dw) if d[1] == 'DW_TAG_structure_type'
                     and d[2].get('DW_AT_name', '').strip('"') == s and
                     'DW_AT_byte_size' in d[2])
        rows.append((s + '_size', num(dw[i][2]['DW_AT_byte_size']), 'size'))
        walk(i, s + '__', 0)
    # The size of a field f is f_size, unless another field has that name;
    # then it is f_sizeof.
    names = set(r[0] for r in rows if len(r) == 2)
    rows = [(r[0] + 'of', r[1]) if len(r) == 3 and r[0] in names
            else (r[0], r[1]) for r in rows]
    # Each enumeration is listed once, even if several prefixes match it.
    listed = set()
    for prefix, h, t_ in ENUMS + [(MACRO_PREFIX, None, None)]:
        for k, d in enumerate(dw):
            if d[1] != 'DW_TAG_enumeration_type' or k in listed:
                continue
            es = [e for e in dw[k + 1:] if e[0] <= d[0]][:0] or []
            items = []
            for j in range(k + 1, len(dw)):
                if dw[j][0] <= d[0]:
                    break
                if dw[j][1] == 'DW_TAG_enumerator':
                    items.append((dw[j][2].get('DW_AT_name', '"?"').strip('"'),
                                  num(dw[j][2].get('DW_AT_const_value', '0'))))
            if any(n.startswith(prefix) for n, v in items):
                listed.add(k)
                rows.extend((n[len(MACRO_PREFIX):] if n.startswith(MACRO_PREFIX)
                             else n, v) for n, v in items)
    print('(*\n * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.\n'
          ' * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0\n *)\n')
    print('(* The offsets and sizes of the fields of s2n-tls structures, and the   *)')
    print('(* error codes, in this build, generated by s2n_tls/gen_offsets.py. Do  *)')
    print('(* not edit by hand.                                                    *)\n')
    print('needs "common/layout.ml";;\n')
    print('install_layout [')
    print(';\n'.join('  "%s",%d' % r for r in rows))
    print('];;')

if __name__ == '__main__':
    main()
