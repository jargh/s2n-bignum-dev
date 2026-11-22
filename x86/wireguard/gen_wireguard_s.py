#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Generate the transcription of the image of the WireGuard handshake built
# by build.sh (wireguard.elf), from its first loaded address to the end of
# its read-only data (.rodata). The x86-64 version of arm/wireguard/gen_wireguard_s.py,
# with the layout of the transcription of the mlkem-x86 branch's
# x86/mlkem_native/gcc12_O2/libmlkem.S.
#
# Usage: gen_wireguard_s.py BINARY SYMBOL TITLE INCLUDE_DIR > wireguard.S
#
# For example, in s2n-bignum's x86 directory:
#
#   python3 wireguard/gen_wireguard_s.py <out>/wireguard.elf \
#     wireguard_gcc13_O2 "gcc 13, -O2" $PWD/../include \
#     > wireguard/gcc13_O2/wireguard.S
#
#   SYMBOL   the symbol at the start, e.g. wireguard_gcc13_O2
#   TITLE    e.g. "gcc 13, -O2"
#   INCLUDE_DIR  s2n-bignum's include directory, for assembling the result
#
# The tools are those of the toolchain with the prefix in the environment
# variable CROSS_COMPILE (default none).
#
# Every instruction is first written as objdump shows it in Intel syntax,
# with branch targets in the code replaced by labels (and relative branches
# of 32 bits marked {disp32}, as the assembler would otherwise shorten some
# of them), then the file is assembled with a label at each instruction,
# and any instruction that does not assemble to the same number of bytes
# is written as .byte with the disassembly as a comment, until all have
# the same lengths; then likewise for those that do not assemble to the
# same bytes. Branches to addresses outside the code are always
# written as .byte.

import collections, os, re, struct, subprocess, sys, tempfile, textwrap

CROSS = os.environ.get('CROSS_COMPILE', '')

def run(cmd, **kw):
    return subprocess.run(cmd, check=True, capture_output=True, text=True,
                          **kw).stdout

def sections(path):
    sec = collections.OrderedDict()
    for l in run([CROSS + 'readelf', '-SW', path]).splitlines():
        m = re.match(r'\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)'
                     r'\s+([0-9a-f]+)', l)
        if m:
            sec[m.group(1)] = (int(m.group(2), 16), int(m.group(4), 16))
    return sec

def segment0(data):
    """The base address and the contents of the first two loaded segments
    and the start of the third, with the padding between them."""
    phoff, = struct.unpack_from('<Q', data, 0x20)
    phentsize, phnum = struct.unpack_from('<HH', data, 0x36)
    loads = []
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz = \
            struct.unpack_from('<IIQQQQ', data, phoff + i * phentsize)
        if p_type == 1:
            loads.append((p_offset, p_vaddr, p_filesz))
    base = loads[0][1]
    assert loads[0][0] == 0 and base % 4096 == 0
    image = bytearray()
    for off, va, sz in loads[:3]:
        assert va - base == off
        image += bytes(off - len(image)) + data[off:off + sz]
    return base, bytes(image)

def disassemble(path):
    """[(address, bytes, mnemonic and operands)] of the code"""
    ins = []
    for l in run([CROSS + 'objdump', '-d', '-M', 'intel', '--insn-width=15',
                  '-j', '.plt', '-j', '.text', '-j', '.init.text',
                  '-j', '.exit.text', path]).splitlines():
        m = re.match(r'^\s+([0-9a-f]+):\t([0-9a-f ]+)\t(.*)$', l)
        if m:
            b = bytes(int(x, 16) for x in m.group(2).split())
            ins.append((int(m.group(1), 16), b, m.group(3).strip()))
        elif re.match(r'^\s+([0-9a-f]+):\t([0-9a-f ]+)$', l):
            sys.exit('instruction without disassembly: ' + l)
    return ins

BRANCH = re.compile(r'^(call|jmp|j[a-z]+|loop[a-z]*)\s+([0-9a-f]+) <([^>]*)>$')
COMMENT = re.compile(r'\s+#\s+(.*)$')

# Instructions that are always given as bytes: the multi-byte NOPs with
# prefixes, which the assembler does not accept in the form shown.
PREFIXED = re.compile(r'^(cs|ds|es|ss|data16|addr32|rex[.\w]*)\s')

def quads(data, base, lo, hi, out):
    assert lo % 8 == 0 and hi % 8 == 0
    for a in range(lo, hi, 8):
        out.append('        .quad   0x%016x' %
                   struct.unpack_from('<Q', data, a - base))

def bytelist(b):
    return '        .byte   ' + ','.join('0x%02x' % x for x in b)

def generate(path, symbol, title, force, check):
    data = open(path, 'rb').read()
    base, image = segment0(data)
    sec = sections(path)
    plt_lo = sec['.plt'][0]
    # The code: .plt, .text, .init.text and .exit.text, in that order
    text_lo = sec['.text'][0]
    text_hi = plt_lo
    gaps = []
    for name in ('.plt', '.text', '.init.text', '.exit.text'):
        lo, sz = sec[name]
        assert lo >= text_hi, name
        if lo > text_hi:
            gaps.append((text_hi, lo))
        text_hi = lo + sz
    ro_lo, ro_sz = sec['.rodata']; ro_hi = ro_lo + ro_sz
    end = ro_hi
    assert end % 8 == 0
    ins = disassemble(path)
    ins = [i for i in ins if plt_lo <= i[0] < text_hi]
    # The instructions cover the code apart from the gaps between sections
    a = plt_lo
    for i, (ia, b, t) in enumerate(ins):
        while gaps and a == gaps[0][0]:
            a = gaps.pop(0)[1]
        assert ia == a, hex(ia)
        assert image[a - base:a - base + len(b)] == b, hex(a)
        a += len(b)
    assert a == text_hi
    gaps = []
    a = plt_lo
    for ia, b, t in ins:
        if ia > a:
            gaps.append((a, ia))
        a = ia + len(b)
    # Labels: branch targets in the code and the start of each function
    targets = set()
    for a, b, t in ins:
        m = BRANCH.match(t)
        if m:
            x = int(m.group(2), 16)
            if plt_lo <= x < text_hi:
                targets.add(x)
    fsyms = {}
    dsyms = {}
    for l in run([CROSS + 'nm', '-S', '--defined-only', path]).splitlines():
        p = l.split()
        if len(p) == 4 and p[2] in 'tT':
            fsyms.setdefault(int(p[0], 16), []).append((p[3], int(p[1], 16)))
        elif len(p) == 4 and p[2] in 'rR':
            dsyms[int(p[0], 16)] = (p[3], int(p[1], 16))
    labels = targets | set(a for a in fsyms if a >= text_lo)
    lab = lambda x: 'L%x' % x

    out = []
    out.append('// Compiled from Linux 6.18.64: copyright Jason A. Donenfeld and the')
    out.append('// other authors of its files (see README.md), whose licences are')
    out.append('// GPL-2.0, GPL-2.0 OR MIT and GPL-2.0-or-later.')
    out.append('// SPDX-License-Identifier: GPL-2.0')
    out.append('')
    out.append('// ' + '-' * 76)
    out.append("// The code and read-only data of the WireGuard handshake (%s)" % title)
    out.append('//')
    hdr = ('This is a transcription of the binary wireguard.elf for x86-64 '
           'built by build.sh (see README.md), as it is loaded at the address '
           '0x%x that it is linked for: its bytes from that address up to the '
           'end of the read-only data, which are its first two loaded segments '
           'and the start of the third, with the padding between them. The ELF '
           'header and dynamic linking information at the start, the padding '
           'and the read-only data are given as data, while the procedure '
           'linkage table and the code are given as instructions. The '
           'instructions that the assembler would encode differently, or not '
           'accept in the form that the disassembler shows, are given as bytes. '
           'The labels are named after the addresses in the binary.' % base)
    for l in textwrap.wrap(hdr, 73, break_on_hyphens=False):
        out.append('// ' + l)
    out.append('// ' + '-' * 76)
    out.append('')
    out.append('#include "_internal_s2n_bignum_x86.h"')
    out.append('')
    out.append('        .intel_syntax noprefix')
    out.append('        S2N_BN_SYM_VISIBILITY_DIRECTIVE(%s)' % symbol)
    out.append('        S2N_BN_SYM_PRIVACY_DIRECTIVE(%s)' % symbol)
    out.append('        .text')
    out.append('')
    out.append('S2N_BN_SYMBOL(%s):' % symbol)
    out.append('')
    out.append('// ELF header and dynamic linking information, and padding')
    out.append('// (0x%x to 0x%x)' % (base, plt_lo))
    out.append('')
    quads(image, base, base, plt_lo, out)
    out.append('')
    out.append('// The procedure linkage table and the code (0x%x to 0x%x)' %
               (plt_lo, text_hi))
    out.append('')
    out.append('// .plt')
    out.append('')
    texts = {}
    where = {}            # line number -> address of its instruction
    gapd = dict(gaps)
    for a, b, t in ins:
        if a >= text_lo and a in fsyms:
            for n, sz in fsyms[a]:
                out.append('')
                out.append('// %s (0x%x bytes)' % (n, sz))
                out.append('')
        if a in labels:
            out.append(lab(a) + ':')
        if check:
            out.append('Q%x:' % a)
        m = COMMENT.search(t)
        note = m.group(1) if m else None
        t0 = COMMENT.sub('', t)
        dis = re.sub(r'\s+', ' ', t0)
        asm = None
        m = BRANCH.match(t0)
        if a not in force:
            if m:
                x = int(m.group(2), 16)
                if x in labels:
                    o = m.group(1)
                    pre = '{disp32} ' if o != 'call' and len(b) >= 5 else ''
                    asm = '        %s%-8s%s' % (pre, o, lab(x))
            elif not PREFIXED.match(t0):
                asm = '        ' + re.sub(r'^(\S+)\s+', lambda m: '%-8s' % m.group(1), t0)
                if note:
                    asm += '  // ' + note
        if asm is None:
            out.append('        // ' + dis + (('  (' + note + ')') if note else ''))
            out.append(bytelist(b))
        else:
            out.append(asm)
        where[len(out)] = a
        texts[a] = (len(b), dis)
        if a + len(b) in gapd:
            lo, hi = a + len(b), gapd[a + len(b)]
            out.append('')
            out.append('// Padding (0x%x to 0x%x)' % (lo, hi))
            out.append('')
            out.append(bytelist(image[lo - base:hi - base]))
            out.append('')
    if check:
        out.append('Q%x:' % text_hi)
    out.append('')
    out.append('// Padding (0x%x to 0x%x)' % (text_hi, ro_lo))
    out.append('')
    a = text_hi
    while a % 8 and a < ro_lo:
        out.append(bytelist(image[a - base:a - base + 1])); a += 1
    quads(image, base, a, ro_lo, out)
    out.append('')
    out.append('// The read-only data (0x%x to 0x%x)' % (ro_lo, end))
    out.append('')
    a = ro_lo
    for d in sorted(dsyms):
        if not ro_lo <= d < end:
            continue
        n, sz = dsyms[d]
        quads(image, base, a, d, out)
        out.append('// %s (0x%x bytes)' % (n, sz))
        a = d
    quads(image, base, a, end, out)
    out.append('')
    out.append('#if defined(__linux__) && defined(__ELF__)')
    out.append('.section .note.GNU-stack, "", %progbits')
    out.append('#endif')
    return out, texts, where, base, image[:end - base]

def assemble(lines, workdir):
    """The contents of .text and the addresses of the Q labels, or None and
    the line numbers of the errors."""
    s = os.path.join(workdir, 'x.S'); o = os.path.join(workdir, 'x.o')
    open(s, 'w').write('\n'.join(lines) + '\n')
    cmd = ('cat %s | %sgcc -E -I%s -DWINDOWS_ABI=0 -xassembler-with-cpp - | '
           'tr ";" "\\n" | %sas -o %s -' % (s, CROSS, INCLUDE, CROSS, o))
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True)
    if r.returncode != 0:
        errs = [int(m.group(1)) for m in
                re.finditer(r':(\d+): Error:', r.stderr)]
        if not errs:
            sys.exit('assembly failed:\n' + r.stderr[:4000])
        return None, errs
    for l in run([CROSS + 'readelf', '-SW', o]).splitlines():
        if re.search(r'\.rela\.text\b', l):
            sys.exit('relocations in the assembled code')
    text = None
    data = open(o, 'rb').read()
    shoff, = struct.unpack_from('<Q', data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', data, 0x3a)
    secs = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shentsize)
            for i in range(shnum)]
    st = secs[shstrndx]
    for sh in secs:
        name = data[st[4] + sh[0]:data.index(b'\0', st[4] + sh[0])]
        if name == b'.text':
            text = data[sh[4]:sh[4] + sh[5]]
    syms = {}
    for l in run([CROSS + 'nm', o]).splitlines():
        p = l.split()
        if len(p) == 3 and re.match(r'^Q[0-9a-f]+$', p[2]):
            syms[int(p[2][1:], 16)] = int(p[0], 16)
    return text, syms

INCLUDE = None

def main():
    global INCLUDE
    path, symbol, title, INCLUDE = sys.argv[1:5]
    force = set()
    work = tempfile.mkdtemp(dir=os.environ.get('TMPDIR'))
    for it in range(20):
        out, texts, where, base, image = generate(path, symbol, title, force, True)
        text, syms = assemble(out, work)
        if text is None:
            bad = set(where[n] for n in syms if n in where)
            if not bad:
                sys.exit('assembly failed outside the instructions')
            sys.stderr.write('iteration %d: %d instructions not accepted\n' %
                             (it, len(bad)))
            for a in sorted(bad):
                sys.stderr.write('  0x%x: %s\n' % (a, texts[a][1]))
            force |= bad
            continue
        # Until the instructions have their lengths in the binary, the others
        # after them are at different addresses, so only those are changed.
        diffs = []; lens = []
        for a, (n, dis) in texts.items():
            nx = min(x for x in syms if x > a)
            lo, hi = syms[a], syms[nx]
            if hi - lo != nx - a:
                lens.append(a)
            elif text[lo:hi] != image[a - base:nx - base]:
                diffs.append(a)
        if lens:
            diffs = lens
        sys.stderr.write('iteration %d: %d instructions with a different %s\n' %
                         (it, len(diffs), 'length' if lens else 'encoding'))
        if not diffs:
            break
        for a in sorted(diffs):
            sys.stderr.write('  0x%x: %s\n' % (a, texts[a][1]))
        force |= set(diffs)
    else:
        sys.exit('no fixed point')
    out, texts, where, base, image = generate(path, symbol, title, force, False)
    text, syms = assemble(out, work)
    if text != image:
        sys.exit('the transcription does not give the image')
    sys.stderr.write('%d instructions as .byte after assembly '
                     '(as well as the prefixed NOPs)\n' % len(force))
    sys.stdout.write('\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
