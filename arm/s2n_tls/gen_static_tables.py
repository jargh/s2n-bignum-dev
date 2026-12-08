#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Generate proofs/s2n_tls/gcc13_O2/s2n_static_tables.ml: the static objects
# that the chain of the ClientHello reaches through the security policies of
# the image: the cipher suites, the key exchange structs, the signature
# schemes, the ECC curves and the record algorithms, with the fields that
# the invariant states (the lists s2n_static_*_gcc13_O2, whose tuples start
# with the offset of the object in the image). The objects are found from the
# table of the policies that the setters of the security policy take the
# names of (security_policy_selection, 24 bytes per entry, ended by an entry
# with a NULL name) and from the table of all the cipher suites; a slot that
# the dynamic loader relocates has the value of its RELATIVE relocation.
#
# Usage: gen_static_tables.py LIBRARY > s2n_static_tables.ml

import struct
import subprocess
import sys
import textwrap

READELF = 'aarch64-linux-gnu-readelf'
NM = 'aarch64-linux-gnu-nm'


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True,
                          check=True).stdout.split('\n')


class Image:
    """The loaded segments, the RELATIVE relocations and the data symbols."""

    def __init__(self, path):
        self.data = open(path, 'rb').read()
        d = self.data
        phoff, = struct.unpack_from('<Q', d, 32)
        phentsize, phnum = struct.unpack_from('<HH', d, 54)
        self.loads = []
        for i in range(phnum):
            t, fl, off, va, pa, fsz, msz, al = struct.unpack_from(
                '<IIQQQQQQ', d, phoff + i * phentsize)
            if t == 1:
                self.loads.append((va, off, fsz, msz))
        self.rel = {}
        for line in run([READELF, '-rW', path]):
            f = line.split()
            if len(f) >= 4 and f[2] == 'R_AARCH64_RELATIVE':
                self.rel[int(f[0], 16)] = int(f[3], 16)
        self.syms = {}
        for line in run([NM, '-S', '--defined-only', path]):
            f = line.split()
            if len(f) == 4 and f[2] in ('d', 'D', 'r', 'R'):
                self.syms[int(f[0], 16)] = (f[3], int(f[1], 16))

    def byte(self, a):
        for (va, off, fsz, msz) in self.loads:
            if va <= a < va + msz:
                return self.data[off + a - va] if a - va < fsz else 0
        raise Exception('address 0x%x is not in the image' % a)

    def u(self, a, n):
        return int.from_bytes(bytes(self.byte(a + i) for i in range(n)),
                              'little')

    def u8(self, a):
        return self.u(a, 1)

    def u16(self, a):
        return self.u(a, 2)

    def u32(self, a):
        return self.u(a, 4)

    def ptr(self, a):
        if a in self.rel:
            return self.rel[a]
        assert self.u(a, 8) == 0, \
            'the slot at 0x%x is not relocated and not NULL' % a
        return 0

    def name(self, a):
        if a not in self.syms:
            sys.exit('no data symbol at 0x%x' % a)
        return 'data_' + self.syms[a][0]

    def symbol(self, n):
        return [a for a, (m, sz) in self.syms.items() if m == n][0]


def walk(im):
    """The static policies and the objects that they lead to."""
    sel = im.symbol('security_policy_selection')
    tab = im.symbol('s2n_all_cipher_suites')
    nul = im.symbol('s2n_null_sig_scheme')
    pols = []
    n = 0
    while im.ptr(sel + 24 * n) != 0:
        pols.append(im.ptr(sel + 24 * n + 8))
        n += 1
    assert im.u(sel + 24 * n, 8) == 0 and im.ptr(sel + 24 * n) == 0
    nsel = n
    pols = sorted(set(pols))
    suites = [im.ptr(tab + 8 * i) for i in range(36)]
    schemes, curves = [], []
    for p in pols:
        cp = im.ptr(p + 8)
        arr = im.ptr(cp + 8)
        for i in range(im.u16(cp)):
            cs = im.ptr(arr + 8 * i)
            if cs not in suites:
                suites.append(cs)
        sp = im.ptr(p + 24)
        if sp:
            a = im.ptr(sp + 8)
            for i in range(im.u8(sp)):
                sc = im.ptr(a + 8 * i)
                if sc and sc not in schemes:
                    schemes.append(sc)
        ep = im.ptr(p + 40)
        if ep:
            a = im.ptr(ep + 8)
            for i in range(im.u8(ep)):
                cu = im.ptr(a + 8 * i)
                if cu not in curves:
                    curves.append(cu)
    if nul not in schemes:
        schemes.append(nul)
    for sc in schemes:
        cu = im.ptr(sc + 32)
        if cu and cu not in curves:
            curves.append(cu)
    kexs, ras = [], []
    for cs in suites:
        kx = im.ptr(cs + 32)
        if kx and kx not in kexs:
            kexs.append(kx)
        for k in range(im.u8(cs + 72)):
            ra = im.ptr(cs + 56 + 8 * k)
            if ra and ra not in ras:
                ras.append(ra)
    # the null cipher suite has no all_record_algs: s2n_init sets its
    # record_alg to the null record algorithm
    nra = im.symbol('s2n_record_alg_null')
    if nra not in ras:
        ras.append(nra)
    return nsel, pols, suites, kexs, schemes, curves, ras


def header(suites, kexs, schemes, curves, ras, pols, nsel):
    para = (
        'THE STATIC TABLES of the image that the chain of the ClientHello '
        'reaches through the security policies: the %d cipher suites (the 36 '
        'of the table s2n_all_cipher_suites and the others that the policies '
        'list), the %d key exchange structs, the %d signature schemes (the '
        'null scheme included), the %d ECC curves and the %d record '
        'algorithms (those of all_record_algs of the suites and the null '
        'one: the field record_alg of a suite is set by s2n_init to one of '
        'them) that they lead to. Each tuple starts with the offset of the '
        'object in the image; the other numbers are the fields that the '
        'invariant states about it (s2n_lib_static_tab in toplevel_mem.ml): '
        'for a suite its IANA value, authentication method, hash of the PRF '
        'and minimum protocol version; for a key exchange struct its '
        'ephemeral flag; for a scheme its IANA value, hash and signature '
        'algorithms, minimum and maximum protocol versions and libcrypto '
        'nid; for a curve its IANA value and nid; for a record algorithm its '
        'encryption limit. Found from the %d policies of the image (the '
        'table security_policy_selection has %d entries and %d different '
        'policies). Generated by s2n_tls/gen_static_tables.py from '
        'libs2n.so. Do not edit it by hand.'
        % (len(suites), len(kexs), len(schemes), len(curves), len(ras),
           len(pols), nsel, len(pols)))
    words = para.split(' ')
    lines, cur = [], ''
    for w in words:
        if len(cur) + len(w) + 1 > 71:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + ' ' + w).strip()
    lines.append(cur)
    out = ['(* ' + '=' * 73 + ' *)']
    out += ['(* ' + l.ljust(73) + ' *)' for l in lines]
    out += ['(* ' + '=' * 73 + ' *)\n']
    return out


def block(im, name, objs, fields, ty, doc):
    els = []
    for o in objs:
        els.append('(' + ','.join([im.name(o)] + [str(f(o)) for f in fields])
                   + ')')
    lines, cur = [], ''
    for e in els:
        if cur and len(cur) + len(e) + 2 > 64:
            lines.append(cur + ';')
            cur = e
        else:
            cur = e if not cur else cur + '; ' + e
    lines.append(cur)
    res = ''.join('(* ' + l.ljust(73) + ' *)\n' for l in doc)
    res += '\nlet %s = new_definition\n `%s : %s =\n    [%s]`;;\n' % (
        name, name, ty, '\n     '.join(lines))
    return res


def main():
    im = Image(sys.argv[1])
    nsel, pols, suites, kexs, schemes, curves, ras = walk(im)
    out = ['(*\n * Copyright Amazon.com, Inc. or its affiliates. '
           'All Rights Reserved.\n'
           ' * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0\n *)\n']
    out += header(suites, kexs, schemes, curves, ras, pols, nsel)
    out.append('needs "arm/proofs/s2n_tls/gcc13_O2/layout.ml";;\n')
    out.append(block(
        im, 's2n_static_suites_gcc13_O2', suites,
        [lambda o: im.u16(o + 24), lambda o: im.u32(o + 40),
         lambda o: im.u32(o + 96), lambda o: im.u8(o + 100)],
        '(num#num#num#num#num)list',
        ['The cipher suites: (offset, IANA value, authentication method, '
         'hash of',
         'the PRF, minimum protocol version).']))
    out.append(block(
        im, 's2n_static_kexs_gcc13_O2', kexs, [lambda o: im.u8(o)],
        '(num#num)list',
        ['The key exchange structs: (offset, is_ephemeral).']))
    out.append(block(
        im, 's2n_static_schemes_gcc13_O2', schemes,
        [lambda o: im.u16(o), lambda o: im.u32(o + 16),
         lambda o: im.u32(o + 20), lambda o: im.u8(o + 24),
         lambda o: im.u8(o + 25), lambda o: im.u16(o + 26)],
        '(num#num#num#num#num#num#num)list',
        ['The signature schemes: (offset, IANA value, hash, signature '
         'algorithm,',
         'minimum version, maximum version, libcrypto nid).']))
    out.append(block(
        im, 's2n_static_curves_gcc13_O2', curves,
        [lambda o: im.u16(o), lambda o: im.u32(o + 4)],
        '(num#num#num)list',
        ['The ECC curves: (offset, IANA value, libcrypto nid).']))
    out.append(block(
        im, 's2n_static_ras_gcc13_O2', ras, [lambda o: im.u(o + 16, 8)],
        '(num#num)list',
        ['The record algorithms: (offset, encryption limit).']))
    sys.stdout.write('\n'.join(out))


main()
