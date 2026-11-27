#!/usr/bin/env python3

# Generate the layout file of the s2n-tls image libs2n.so built by build.sh
# (adapted from arm/wireguard/gen_layout.py of the wireguard branch, itself
# from arm/mlkem_native/gen_layout.py, for an AArch64 libmlkem.so), the
# HOL Light file that gives names to the addresses and sizes in the binary
# for common/layout.ml (see s2n_tls/README.md).
#
# Usage: gen_layout.py [--objdump OBJDUMP] [--nm NM] [--readelf READELF]
#                      [--dwarf [--dwp DWP]] BINARY > LAYOUT.ml
#
# For example, in s2n-bignum's arm directory, for the image built by
# build.sh in OUT:
#
#   python3 s2n_tls/gen_layout.py --objdump aarch64-linux-gnu-objdump \
#     --nm aarch64-linux-gnu-nm --readelf aarch64-linux-gnu-readelf \
#     OUT/libs2n.so > proofs/s2n_tls/gcc13_O2/layout.ml
#
# Everything comes from the ELF file: the symbol table, the section
# headers, the dynamic relocations and the disassembly of the code (by
# objdump), from which the labels inside the functions are found by an
# analysis of the control flow. No debug information is needed, except
# with --dwarf, which adds labels for the calls that the compiler has
# inlined, from the split debug information (--dwp, default BINARY.dwp)
# read by dwarf_inline.py; this is useful for builds that inline much, such
# as the monolithic ones, where most functions have no symbol. The tools
# default to objdump, nm and readelf, or the environment variables
# OBJDUMP, NM and READELF; on a host that is not AArch64 use those of a
# cross toolchain, e.g. --objdump aarch64-linux-gnu-objdump.

import argparse, collections, hashlib, os, re, subprocess, sys, textwrap

BRANCH = re.compile(r'^(b|b\.\w+|cbz|cbnz|tbz|tbnz)$')

# Functions whose names are constants of HOL Light libraries that the proofs
# load would get other names here (none so far).
RENAME = {}
CLONE = re.compile(r'\.(constprop|isra|part|cold)\.\d+$')

def run(cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout

# ---------------------------------------------------------------------------
# Reading the binary
# ---------------------------------------------------------------------------

def disassemble(objdump, path):
    """The code at each symbol objdump shows, as (symbol, [(address,
    mnemonic, operands), ...]) by the address of the symbol."""
    funcs = collections.OrderedDict(); cur = None
    for l in run([objdump, '-d', '--no-show-raw-insn', path]).splitlines():
        m = re.match(r'^([0-9a-f]+) <(.*)>:', l)
        if m:
            cur = int(m.group(1), 16); funcs[cur] = (m.group(2), []); continue
        m = re.match(r'^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$', l)
        if m and cur is not None:
            funcs[cur][1].append((int(m.group(1), 16), m.group(2), m.group(3)))
    return funcs

def symbols(nm, path):
    out = []
    for l in run([nm, '-S', '--defined-only', path]).splitlines():
        p = l.split()
        if len(p) == 4:
            out.append((int(p[0], 16), int(p[1], 16), p[2], p[3]))
    return out

def sections(readelf, path):
    sec = {}
    for l in run([readelf, '-SW', path]).splitlines():
        m = re.match(r'\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)', l)
        if m:
            sec[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16))
    return sec

def segments(readelf, path):
    """The loadable segments, as (address, size in memory)."""
    seg = []
    for l in run([readelf, '-lW', path]).splitlines():
        p = l.split()
        if len(p) >= 6 and p[0] == 'LOAD':
            seg.append((int(p[2], 16), int(p[5], 16)))
    return seg

def tls_slots(readelf, path):
    """The GOT entries of the general-dynamic TLS accesses, as a list of
    (variable, address of its tls_index pair), and the thread-local
    variables, as {variable: (offset in the module's TLS block, size)}. An
    exported variable has the relocations DTPMOD64 and DTPREL64 with its
    symbol; a local one only has DTPMOD64, and its offset is the second
    word of the pair, written by the linker."""
    data = open(path, 'rb').read()
    segs = []
    for l in run([readelf, '-lW', path]).splitlines():
        p = l.split()
        if len(p) >= 6 and p[0] == 'LOAD':
            segs.append((int(p[1], 16), int(p[2], 16), int(p[4], 16)))
    def word_at(va):
        for off, vaddr, fsz in segs:
            if vaddr <= va < vaddr + fsz:
                return int.from_bytes(data[off + va - vaddr: off + va - vaddr + 8], 'little')
        return None
    tlsyms = {}; tlvars = {}
    for l in run([readelf, '-sW', path]).splitlines():
        p = l.split()
        if len(p) >= 8 and p[3] == 'TLS' and p[6] != 'UND' and \
           not p[7].startswith('$'):
            n = p[7].split('@')[0]
            tlsyms.setdefault(int(p[1], 16), n)
            tlvars[n] = (int(p[1], 16), int(p[2], 0))
    out = []
    for l in run([readelf, '-rW', path]).splitlines():
        p = l.split()
        if len(p) >= 3 and p[2] == 'R_AARCH64_TLS_DTPMOD64':
            a = int(p[0], 16)
            if len(p) >= 5 and p[4] in tlvars:
                out.append((p[4], a))
            else:
                v = word_at(a + 8)
                if v in tlsyms:
                    out.append((tlsyms[v], a))
    return sorted(out, key=lambda x: x[1]), tlvars

def got_slots(readelf, path, syms=None, got_range=None):
    """The GOT slots of the imported symbols (JUMP_SLOT, GLOB_DAT) and, given
    the symbols (address -> name) and the range of .got, those of the
    library's own symbols (RELATIVE relocations in .got whose addend is the
    address of a symbol)."""
    got = {}
    for l in run([readelf, '-rW', path]).splitlines():
        p = l.split()
        if len(p) >= 5 and p[2] in ('R_AARCH64_JUMP_SLOT', 'R_AARCH64_GLOB_DAT'):
            got[p[4].split("@")[0]] = int(p[0], 16)
        elif (syms and got_range and len(p) >= 4 and
              p[2] == 'R_AARCH64_RELATIVE'):
            a, v = int(p[0], 16), int(p[3], 16)
            if got_range[0] <= a < got_range[1] and v in syms:
                got.setdefault(syms[v], a)
    return got

def target(operands):
    m = re.search(r'\b([0-9a-f]+) <', operands)
    return int(m.group(1), 16) if m else None

# ---------------------------------------------------------------------------
# Labels inside a function, from its control flow graph
# ---------------------------------------------------------------------------

def control_flow(code):
    lo = code[0][0]; hi = code[-1][0] + 4
    op = {x: (o, a) for x, o, a in code}
    leaders = {lo}
    for x, o, a in code:
        if BRANCH.match(o) or o in ('ret', 'br'):
            if x + 4 < hi:
                leaders.add(x + 4)
            t = target(a)
            if BRANCH.match(o) and t is not None and lo <= t < hi:
                leaders.add(t)
    leaders = sorted(leaders); blocks = {}
    for i, s in enumerate(leaders):
        e = leaders[i + 1] if i + 1 < len(leaders) else hi
        blocks[s] = [x for x, _, _ in code if s <= x < e]
    succ = {}
    for s, ins in blocks.items():
        last = ins[-1]; o, a = op[last]; t = target(a); out = []
        if o in ('ret', 'br'):
            pass
        elif o == 'b':
            if t is not None and lo <= t < hi:
                out.append(t)
        else:
            if BRANCH.match(o) and t is not None and lo <= t < hi:
                out.append(t)
            if last + 4 < hi:
                out.append(last + 4)
        succ[s] = out
    pred = collections.defaultdict(list)
    for u, vs in succ.items():
        for v in vs:
            pred[v].append(u)
    return blocks, succ, pred, op

def dominators(blocks, pred, entry):
    nodes = sorted(blocks)
    dom = {n: set(nodes) for n in nodes}; dom[entry] = {entry}
    changed = True
    while changed:
        changed = False
        for n in nodes:
            if n == entry:
                continue
            ps = [dom[p] for p in pred[n]]
            new = {n} | (set.intersection(*ps) if ps else set())
            if new != dom[n]:
                dom[n] = new; changed = True
    return dom

def natural_loops(blocks, succ, pred, entry):
    """(header, sorted blocks of the loop) for each header, by address."""
    dom = dominators(blocks, pred, entry)
    loops = collections.defaultdict(set)
    for u, vs in succ.items():
        for h in vs:
            if h in dom[u]:                 # a back edge u -> h
                body = {h}; stack = []
                if u != h:
                    body.add(u); stack.append(u)
                while stack:
                    x = stack.pop()
                    for p in pred[x]:
                        if p not in body:
                            body.add(p); stack.append(p)
                loops[h] |= body
    return [(h, sorted(loops[h])) for h in sorted(loops)]

def labels(code, callee_name):
    """The labels of a function, as offsets from its start (see LABELS)."""
    lo = code[0][0]; hi = code[-1][0] + 4; L = collections.OrderedDict()
    blocks, succ, pred, op = control_flow(code)
    loops = natural_loops(blocks, succ, pred, lo)
    for k, (h, body) in enumerate(loops, 1):
        p = 'loop%d' % k; L[p] = h; inside = set(body)
        exits = []                          # (branch, target or None)
        for b in body:
            last = blocks[b][-1]
            for t in succ[b]:
                if t not in inside:
                    exits.append((last, t))
            o, a = op[last]
            if o == 'ret' or (o == 'b' and target(a) is not None and not lo <= target(a) < hi):
                exits.append((last, None))
        exits.sort()
        targets = sorted(set(t for _, t in exits if t is not None))
        for j, t in enumerate(targets, 1):
            L[p + '_exit' + ('' if len(targets) == 1 else str(j))] = t
        for j, (x, t) in enumerate(exits, 1):
            sfx = '' if len(exits) == 1 else str(j)
            o, a = op[x]
            if BRANCH.match(o) and o != 'b':
                L[p + '_test' + sfx] = x - 4
                if x + 4 in inside:
                    L[p + '_next' + sfx] = x + 4
        latches = [blocks[b][-1] for b in body if h in succ[b]]
        if len(latches) == 1:
            L[p + '_back'] = latches[0]
    headers = set(h for h, _ in loops); j = 0
    npred = collections.Counter(t for b in blocks for t in succ[b])
    for b in sorted(blocks):
        if b != lo and b not in headers and npred[b] >= 2:
            j += 1; L['join%d' % j] = b
    rets = [x for x, o, _ in code if o == 'ret']
    for k, x in enumerate(rets, 1):
        L['ret' if len(rets) == 1 else 'ret%d' % k] = x
    calls = [(x, callee_name(re.search(r'<([^>+]+)', a).group(1), target(a)))
             for x, o, a in code if o == 'bl']
    count = collections.Counter(c for _, c in calls); seen = collections.Counter()
    for x, c in calls:
        seen[c] += 1
        L['after_' + c + ('' if count[c] == 1 else '_%d' % seen[c])] = x + 4
    for k, x in enumerate([x for x, o, _ in code if o == 'adrp'], 1):
        L['adrp%d' % k] = x
    return collections.OrderedDict((n, v - lo) for n, v in L.items())

# ---------------------------------------------------------------------------
# The layout
# ---------------------------------------------------------------------------

class Layout:
    def __init__(self, path, objdump, nm, readelf):
        self.path = path
        code = disassemble(objdump, path)
        syms = symbols(nm, path)
        sec = sections(readelf, path)
        self.image_size = sum(sec['.rodata'])
        self.sec = sec
        self.readelf = readelf
        # The second loadable segment, with the GOT and the writable data
        seg = segments(readelf, path)
        if len(seg) != 2 or seg[0][0] != 0 or seg[1][0] < self.image_size:
            sys.exit('gen_layout.py: expected two loadable segments')
        self.data_segment = seg[1]
        self.rodata = sec['.rodata']
        fsyms = sorted(s for s in syms if s[2] in 'tT')
        # Names: without a clone suffix if that is unambiguous, and numbered
        # by address if several functions have the same name (e.g. static
        # functions of the same name in different source files)
        base = collections.Counter(CLONE.sub('', s[3]) for s in set(fsyms))
        def plain(sym):
            b = CLONE.sub('', sym)
            return (b if base[b] == 1 or b == sym else sym).replace('.', '_')
        count = collections.Counter(plain(n) for a, sz, t, n in fsyms)
        seen = collections.Counter(); self.names = {}
        for a, sz, t, n in fsyms:
            p = plain(n); seen[p] += 1
            p2 = p if count[p] == 1 else '%s_%d' % (p, seen[p])
            self.names[a, n] = RENAME.get(p2, p2)
        # A function whose name is that of the size of another object, e.g.
        # s2n_hash_digest_size beside s2n_hash_digest, gets the suffix _fn
        objnames = set(self.names.values()) | \
            set(CLONE.sub('', n).replace('.', '_') for a, sz, t, n in syms)
        for k, v in list(self.names.items()):
            if v.endswith('_size') and v[:-5] in objnames:
                self.names[k] = v + '_fn'
        by_sym = collections.defaultdict(list)
        for a, sz, t, n in fsyms:
            by_sym[n].append(a)
        def fname(sym, addr=None):
            """The name of a symbol, or of the callee of a call to it."""
            if sym.endswith('@plt'):
                return sym[:-4].lstrip('_')
            if (addr, sym) not in self.names:
                addr = by_sym[sym][0] if len(by_sym[sym]) == 1 else None
            return self.names[addr, sym] if addr is not None else plain(sym)
        self.functions = collections.OrderedDict()
        for a, sz, t, n in fsyms:
            self.functions[self.names[a, n]] = (a, sz)
        # objdump shows the code under only one of several symbols at the
        # same address (e.g. after GCC's identical code folding), so the
        # code of a function is found by its address
        self.labels = {self.names[a, n]: labels(code[a][1], fname) for a, sz, t, n in fsyms}
        self.code = {self.names[a, n]: code[a][1] for a, sz, t, n in fsyms}
        self.fname = fname
        self.data = collections.OrderedDict(
            ('rodata_' + n, (a, sz)) for a, sz, t, n in sorted(syms) if t in 'rR')
        # The writable data and bss, outside the image (static variables
        # that are local to a function get a numeric suffix from the
        # compiler, which is dropped if that is unambiguous)
        wd = [(a, sz, re.sub(r'\.', '_', n)) for a, sz, t, n in sorted(syms)
              if t in 'dDbB' and not n.startswith('__key')]
        wbase = collections.Counter(re.sub(r'_\d+$', '', n) for a, sz, n in wd)
        self.wdata = collections.OrderedDict(
            ('data_' + (re.sub(r'_\d+$', '', n) if wbase[re.sub(r'_\d+$', '', n)] == 1
                        else n), (a, sz)) for a, sz, n in wd)
        self.plt = collections.OrderedDict(
            (m.group(1).lstrip('_'), a) for a, (s, _) in code.items()
            for m in [re.match(r'(.*)@plt$', s)] if m)
        tl, self.tlvars = tls_slots(readelf, path)
        count = collections.Counter(v for v, a in tl); seen = collections.Counter()
        self.tls = collections.OrderedDict()
        for v, a in tl:
            seen[v] += 1
            self.tls[v.lstrip('_') + ('' if count[v] == 1 else '_%d' % seen[v])] = a
        own = {}
        for a, sz, t, n in sorted(syms):
            if t in 'bBdDrRtT':
                own.setdefault(a, CLONE.sub('', n).replace('.', '_'))
        gsec = sec.get('.got', (0, 0))
        self.got = collections.OrderedDict(
            (s.lstrip('_'), a) for s, a in sorted(
                got_slots(readelf, path, own, (gsec[0], gsec[0] + gsec[1])).items(),
                key=lambda x: x[1]))
        # Vectors of constants without symbols, loaded with ADRP and LDR
        # (of a Q, D or S register) by each function
        named = [(a, a + sz) for a, sz in self.data.values()]
        self.consts = collections.OrderedDict()
        width = {'q': 16, 'd': 8, 's': 4}
        for a, sz, t, n in fsyms:
            page = {}; used = {}
            for x, o, args in code[a][1]:
                m = re.match(r'(x\d+), ([0-9a-f]+) <', args)
                if o == 'adrp' and m:
                    page[m.group(1)] = int(m.group(2), 16); continue
                m = re.match(r'([qds])\d+, \[(x\d+), #(\d+)\]', args)
                if o == 'ldr' and m and m.group(2) in page:
                    v = page[m.group(2)] + int(m.group(3))
                    if self.rodata[0] <= v < self.image_size and \
                       not any(lo <= v < hi for lo, hi in named):
                        used[v] = max(used.get(v, 0), width[m.group(1)])
            if used:
                self.consts[self.names[a, n]] = sorted(used.items())

    def chunks(self):
        """The image cut at the start of each PLT stub, function and read-only
        data object, as (name, lo, hi), in address order; the pieces that
        start at no object are named gap_<address>, and the first is the
        header (ELF header and dynamic linking information)."""
        plt_lo, plt_sz = self.sec['.plt']; text_lo, text_sz = self.sec['.text']
        ro_lo, ro_sz = self.sec['.rodata']
        names = {0: 'header', plt_lo: 'plt0'}
        for s_, a in self.plt.items():
            names.setdefault(a, 'plt_' + s_)
        for n, (a, sz) in sorted(self.functions.items(), key=lambda x: (x[1][0], x[0])):
            if text_lo <= a < text_lo + text_sz:
                names.setdefault(a, n)
        for n, (a, sz) in sorted(self.data.items(), key=lambda x: (x[1][0], x[0])):
            if ro_lo <= a < ro_lo + ro_sz:
                names.setdefault(a, n)
        bounds = sorted(set(names) | {text_lo + text_sz, ro_lo, self.image_size})
        bounds = [b for b in bounds if b <= self.image_size]
        out = []
        for lo, hi in zip(bounds, bounds[1:]):
            out.append((names.get(lo, 'gap_%x' % lo), lo, hi))
        # Code chunks must start at multiples of 4 (aligned_bytes_loaded)
        for n, lo, hi in out:
            if lo < ro_lo and lo % 4:
                sys.exit('gen_layout.py: chunk %s at 0x%x is not 4-aligned' % (n, lo))
        return out

    def objects(self):
        rows = [(n, a, sz) for n, (a, sz) in self.functions.items()]
        return sorted(rows, key=lambda r: r[1])

    def data_objects(self):
        rows = [(n, a, sz) for n, (a, sz) in self.data.items()]
        for f, vs in self.consts.items():
            rows.append((f + '_consts', vs[0][0], vs[-1][0] + vs[-1][1] - vs[0][0]))
            if len(vs) > 1:
                for k, (v, w) in enumerate(vs, 1):
                    rows.append((f + '_const%d' % k, v, w))
        return sorted(rows, key=lambda r: (r[1], -r[2], r[0]))

    def check_names(self):
        names = collections.Counter(['libs2n_size', 'libs2n_data',
                                     'libs2n_data_size'])
        for n, a, sz in self.objects() + self.data_objects() + \
                [(n, a, sz) for n, (a, sz) in self.wdata.items()]:
            names[n] += 1; names[n + '_size'] += 1
        for f, ls in self.labels.items():
            for l in ls:
                names[f + '_' + l] += 1
        for s in self.plt:
            names['plt_' + s] += 1; names['plt_' + s + '_size'] += 1
        for s in self.got:
            names['got_' + s] += 1
        dup = [n for n, c in names.items() if c > 1]
        if dup:
            sys.exit('gen_layout.py: names defined twice: ' + ' '.join(sorted(dup)))
        return len(names)

def short(callee):
    """A callee without the namespace of mlkem-native, e.g. polyvec_ntt."""
    return re.sub(r'^mlkem(512|768|1024)?_', '', callee)

def add_inline(lay, binary, dwp):
    """Labels in_<g>[_N] and in_<g>[_N]_end at the start and the end of the
    code of each call of an mlkem-native function g inlined into a function
    (from the first to after the last instruction of the call, which may
    have code of other calls in between), and notes for the listings."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import dwarf_inline
    by_addr = {a: f for f, (a, sz) in lay.functions.items()}
    lay.inline_at = collections.defaultdict(dict)
    for g, ext, calls in dwarf_inline.inline_tree(binary, dwp):
        a0 = ext[0][0]
        f = by_addr.get(a0)
        if f is None or CLONE.sub('', f) != g and not f.startswith(g):
            sys.exit('gen_layout.py: the debug information has %s at 0x%x, '
                     'the symbol table %s' % (g, a0, f))
        mine = [(c, rs) for c, rs in calls if c[-1].startswith('mlkem') and rs]
        count = collections.Counter(c[-1] for c, _ in mine); seen = collections.Counter()
        for c, rs in sorted(mine, key=lambda x: (min(x[1]), len(x[0]))):
            seen[c[-1]] += 1
            l = 'in_' + short(c[-1]) + ('' if count[c[-1]] == 1 else '_%d' % seen[c[-1]])
            lay.labels[f][l] = min(lo for lo, hi in rs) - a0
            lay.labels[f][l + '_end'] = max(hi for lo, hi in rs) - a0
            # The ranges themselves, with adjacent ones joined, if the code
            # of the call is not contiguous
            parts = []
            for lo, hi in sorted(rs):
                if parts and lo <= parts[-1][1]:
                    parts[-1] = (parts[-1][0], max(hi, parts[-1][1]))
                else:
                    parts.append((lo, hi))
            if len(parts) > 1:
                for j, (lo, hi) in enumerate(parts, 1):
                    lay.labels[f]['%s_part%d' % (l, j)] = lo - a0
                    lay.labels[f]['%s_part%d_end' % (l, j)] = hi - a0
        prev = ()
        for x, o, args in lay.code[f]:
            if x >= a0 + lay.functions[f][1]:
                break
            inside = [c for c, rs in mine if any(lo <= x < hi for lo, hi in rs)]
            ch = tuple(short(n) for n in max(inside, key=len) if n.startswith('mlkem')) if inside else ()
            if ch != prev:
                lay.inline_at[f][x - a0] = ' > '.join(ch) if ch else '(not inlined)'
                prev = ch
    lay.inline = True

# ---------------------------------------------------------------------------
# Writing the HOL Light file
# ---------------------------------------------------------------------------

LABELS = '''\
Every value comes from the ELF file, read with nm, readelf and objdump:

  libs2n.so
    |
    +-- symbol table ........ functions f and f_size,
    |                         tables rodata_<symbol>
    +-- section headers ..... libs2n_size
    +-- program headers ..... libs2n_data and libs2n_data_size
    +-- dynamic relocations . got_g
    +-- disassembly ......... plt_g, f_consts and f_constK,
                              labels f_<label> inside the functions

The image is the start of the first loadable segment of the binary, up to
the end of the read-only data. The global offset table (GOT) and the
writable data are in the second loadable segment, which is not part of
the image and starts at libs2n_data, with size libs2n_data_size:

  0                                    libs2n_size  libs2n_data
  | ELF headers | .plt | .text | .rodata |  ...  | .got | .data | .bss |
  +-------------- the image --------------+       got_g   data_d

Functions are named after their symbols, without a suffix such as
".constprop.0" that GCC adds to a specialized copy (unless that would
make two names the same), with any other dots replaced by underscores,
and numbered if several functions have the same name (e.g. static
functions of different source files). A function f has the names f for
its address and f_size for its size, and a label l inside it has the name
f_l for its address.

The labels come from the control flow graph of each function. Its code,
as objdump disassembles it, is cut into basic blocks, which start at the
entry of the function, at the target of each branch inside it, and after
each branch and return. There is an edge from a block to the target of
its last instruction if that is a branch inside the function, and to the
next block unless that instruction is an unconditional branch or a
return. A call (BL) is an ordinary instruction inside a block, and a
branch out of the function (a tail call) ends it like a return.

A block D dominates a block B if every path from the entry to B passes
through D. An edge B -> H to a block H that dominates B is a back edge,
and its natural loop is H, the header, with all the blocks that can reach
B without passing through H. Loops with the same header are one loop. For
example, with the entry E:

        E
        |
        v
   +--> H ----> X       H dominates A and B, so B -> H is a back
   |    |               edge, and the loop is H, A and B; the edge
   |    v               H -> X leaves the loop
   |    A
   |    |
   +--- B

Unlike counting the branches to lower addresses, this also finds the
loops that the compiler enters by a jump into their middle.

The loops of a function are numbered by the address of their headers,
and the labels of the K-th loop are named after its branches:

  loopK:       ...           <-------+     the header
               ...                   |
  loopK_test:  cmp   w6, #0xff       |     before a conditional branch
               b.hi  out  ------+    |     out of the loop
  loopK_next:  ...              |    |     back in the loop
  loopK_back:  b     loopK  ----|----+     the back edge
  loopK_exit:  ...       <------+          the target out of the loop

In a loop that is tested at the bottom, the back edge is also the branch
out of the loop, and the exit is the instruction after it:

  loopK:       ...           <-------+
               ...                   |
  loopK_test:  cmp   x3, #0x20       |
  loopK_back:  b.ne  loopK  ---------+
  loopK_exit:  ...

The test, next and exit labels are numbered (loopK_test1, loopK_test2,
...) if the loop has several branches or targets out of it, and
loopK_back is only defined if the loop has one back edge. The other
labels are these:

               cbz   x0, joinK  ---+
               ...                 |
  joinK:       ...      <----------+   a block with two predecessors
               bl    g
  after_g:     ...                     the return from a call of g
  adrpK:       adrp  x0, <page>
               ldr   q0, [x0, #16]     loads the vector f_constK
  ret:         ret

joinK is the K-th start of a block, other than the entry and the loop
headers, that has more than one predecessor. after_g is numbered if g is
called several times, and ret if there are several returns. adrpK is the
K-th ADRP instruction.

The addresses of the ADRP instructions are needed because an ADRP
computes the 4096-byte page of its target relative to its own page, and
the LDR or ADD after it adds the offset of the target in that page:

  adrpK:       adrp  x0, <page>        x0 = page(pc + adrpK) + 4096 * n
               ldr   q0, [x0, #off]    q0 = the 16 bytes at x0 + off

So what it computes depends on where the ADRP is. In the whole image the
code and the data move together, and it is enough that the image is at a
multiple of 4096 (ADRP_WITHIN_BOUNDS_ALIGNED in
utils/mlkem_native_image.ml). But the proofs about a function that is also
transcribed on its own, with the addresses of its tables as parameters,
need adrpK: the hypothesis adrp_within_bounds (word zetas) (word(pc +
poly_invntt_tomont_adrp3)) says that the table is within the range of
the ADRP at that address, and the lemma ADRP_LDR_Q_FOLD, applied at that
address, gives the address of the table from the page and the offset.

The read-only data are the tables with symbols, named after the symbol
with "rodata_" in front (e.g. rodata_mlk_zetas, since mlk_zetas is the
HOL constant for its contents), and the vectors of constants without
symbols that the functions load with ADRP and LDR, as above: for a
function f, f_consts is the block of all of them and, if there are
several, f_constK is the K-th one. The linker merges equal constants, so
some have several names. For an external symbol g, plt_g is its entry in
the procedure linkage table, and got_g its slot in the GOT, from the
dynamic relocations:

  plt_g:       adrp  x16, <page>        loads the address of g from
               ldr   x17, [x16, #off]   its slot got_g in the GOT and
               add   x16, x16, #off     jumps there
               br    x17

At the end of this file, the code of each function is listed as objdump
disassembles it, with each instruction at its offset from the start of
the function, the labels at an instruction on the line before it, the
name of the address that an ADRP with an LDR or ADD computes on the line
after the LDR or ADD, and the branches inside the function as arrows on
the right, from each branch to its target (marked with <). The operand of
a branch is the first label at its target, or its offset. Where there
are too many branches at once to draw them all, only the operand shows
the target. For example:

  loop2:
    +0x20  lsl     w0, w8, w1            <+
    +0x24  ldrb    w2, [x5, x3]           |
           ...                            |
  loop2_test:                             |
    +0x44  cmp     w1, #0x8               |
  loop2_back:                             |
    +0x48  b.ne    loop2                 -+'''

INLINE_LABELS = '''

With --dwarf, the labels also mark the calls of mlkem-native functions that
the compiler has inlined, which are not functions of their own in the
binary (here most of the poly and polyvec functions and some others),
found in the split debug information (see dwarf_inline.py):

  in_g:        ...        the first instruction of an inlined call of g
               ...
  in_g_end:    ...        the instruction after its last one

g is the name without the namespace (e.g. polyvec_ntt for
mlkem512_polyvec_ntt), numbered as in_g_N if g is inlined several times
into the same function, in the order of the addresses. The compiler may
move instructions of a call next to those of others, so the instructions
between in_g and in_g_end can include some of other calls. If they do,
the code of the call itself is given by labels for each of its ranges of
consecutive instructions, in_g_partJ to in_g_partJ_end, from J = 1:

  in_g:          in_g_part1:      first range of instructions of the call
                 in_g_part1_end:  other code (the caller, other calls)
                 in_g_part2:      second range of the call
  in_g_end:      in_g_part2_end:

The listings
note where the instructions of each inlined call start, with the chain of
inlined calls they belong to, e.g. "inlined: polyvec_ntt > poly_ntt".'''

def box(text):
    # Paragraphs whose lines all start with two spaces are diagrams, kept
    # as they are; lists start with " - "; the rest is filled.
    out = []
    for para in text.split('\n\n'):
        lines = para.split('\n')
        if all(l.startswith('  ') for l in lines):
            for l in lines:
                assert len(l.rstrip()) <= 73 and '*)' not in l and '(*' not in l, l
                out.append(l.rstrip())
        elif para.startswith(' - '):
            for it in para[3:].split('\n - '):
                out += textwrap.wrap(' '.join(it.split()), 73,
                                     break_on_hyphens=False,
                                     initial_indent=' - ', subsequent_indent='   ')
        else:
            out += textwrap.wrap(' '.join(para.split()), 73,
                                 break_on_hyphens=False)
        out.append('')
    return '\n'.join('(* %-73s *)' % l for l in out[:-1])

def table(rows):
    w = max(len(r[0]) for r in rows) + 3
    return '\n'.join('  %-*s 0x%04x, 0x%03x%s' % (w, '"%s",' % n, a, sz,
                     ';' if i + 1 < len(rows) else '') for i, (n, a, sz) in enumerate(rows))

def label_table(lay):
    out = []
    fs = [f for f, _ in sorted(lay.functions.items(), key=lambda x: x[1][0]) if lay.labels[f]]
    for i, f in enumerate(fs):
        items = ['"%s",0x%x' % (l, o) for l, o in
                 sorted(lay.labels[f].items(), key=lambda x: (x[1], x[0]))]
        lines = []; cur = '   ['
        for j, it in enumerate(items):
            piece = it + ('; ' if j + 1 < len(items) else ']')
            if len(cur) + len(piece) > 74:
                lines.append(cur.rstrip()); cur = '    '
            cur += piece
        lines.append(cur + (';' if i + 1 < len(fs) else ''))
        out.append('  "%s",\n%s' % (f, '\n'.join(lines)))
    return '\n'.join(out)

def rule(title):
    return '(* %s *)\n(* %-73s *)\n(* %s *)' % ('-' * 73, title, '-' * 73)

def write(lay, name, out, code=None):
    digest = hashlib.sha256(open(lay.path, 'rb').read()).hexdigest()
    intro = ('The layout of the binary %s of s2n-tls (see s2n_tls/README.md): '
             'names for the addresses in it, as offsets from the start of the image, and '
             'the sizes of its functions and data, for common/layout.ml. The proofs use '
             'these names, not the addresses themselves.\n\n'
             'This file is generated by s2n_tls/gen_layout.py from the binary with '
             'SHA-256 %s. Do not edit it by hand.\n\n' % (name, digest)) + LABELS + \
            (INLINE_LABELS if getattr(lay, 'inline', False) else '')
    out.write('(*\n * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.\n'
              ' * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0\n *)\n\n')
    out.write('(* %s *)\n%s\n(* %s *)\n\n' % ('=' * 73, box(intro), '=' * 73))
    out.write('needs "common/layout.ml";;\n\n')
    out.write('%s\n\ninstall_layout ["libs2n_size",0x%x;\n'
              '                "libs2n_data",0x%x; "libs2n_data_size",0x%x];;\n\n' %
              (rule('The size of the image, and the address and size of the writable data.'),
               lay.image_size, lay.data_segment[0], lay.data_segment[1]))
    tls_size = 0
    for l in run([lay.readelf, '-lW', lay.path]).splitlines():
        p = l.split()
        if len(p) >= 6 and p[0] == 'TLS':
            tls_size = int(p[5], 16)
    out.write('%s\n\ninstall_layout ["libs2n_tls_size",0x%x];;\n\n' %
              (rule('The size of the module\'s block of thread-local storage.'), tls_size))
    out.write('%s\n\ninstall_layout [%s];;\n\n' %
              (rule('The sections of the image with code and read-only data.'),
               ';\n                '.join('"libs2n%s",0x%x; "libs2n%s_size",0x%x' %
                   (n.replace('.', '_'), lay.sec[n][0], n.replace('.', '_'), lay.sec[n][1])
                   for n in ('.plt', '.text', '.rodata'))))
    out.write('%s\n\ninstall_layout (layout_objects [\n%s]);;\n\n' %
              (rule('The functions, as (name, address, size).'), table(lay.objects())))
    out.write('%s\n\ninstall_layout (layout_objects [\n%s]);;\n\n' %
              (rule('The read-only data, as (name, address, size).'), table(lay.data_objects())))
    out.write('%s\n\ninstall_layout (layout_objects [\n%s]);;\n\n' %
              (rule('The writable data, outside the image, as (name, address, size).'),
               table([(n, a, sz) for n, (a, sz) in lay.wdata.items()])))
    out.write('%s\n\ninstall_layout (layout_objects [\n%s]);;\n\n' %
              (rule('The entries of the procedure linkage table.'),
               table([('plt_' + s, a, 16) for s, a in sorted(lay.plt.items(), key=lambda x: x[1])])))
    out.write('%s\n\ninstall_layout [\n%s];;\n\n' %
              (rule('The slots of the global offset table.'),
               ';\n'.join('  "got_%s",0x%x' % (s, a) for s, a in lay.got.items())))
    out.write('%s\n\ninstall_layout [\n%s];;\n\n' %
              (rule('The thread-local variables, as offsets in the TLS block, and '
                    'their tls_index pairs in the GOT.'),
               ';\n'.join(['  "tls_%s",0x%x; "tls_%s_size",0x%x' %
                            (v.lstrip('_'), o, v.lstrip('_'), sz)
                            for v, (o, sz) in sorted(lay.tlvars.items(), key=lambda x: x[1])] +
                           ['  "got_tls_%s",0x%x' % (v, a) for v, a in lay.tls.items()])))
    out.write('%s\n\nlet libs2n_layout_chunks = [\n%s];;\n\n' %
              (rule('The chunks of the image, as (name, start, end), in address order.'),
               ';\n'.join('  "%s",0x%x,0x%x' % c for c in lay.chunks())))
    out.write('%s\n\ninstall_layout (layout_labels [\n%s]);;\n' %
              (rule('The labels in the functions, as offsets from their start.'), label_table(lay)))
    if code is None:
        out.write('\n%s\n\n%s' %
                  (rule('The code of the functions, with the labels and the branches.'),
                   listings(lay)))
    else:
        # For a big image the listings go to a text file of their own
        code.write(listings(lay))

# ---------------------------------------------------------------------------
# Listings of the code, with the labels and arrows for the branches
# ---------------------------------------------------------------------------

LABEL_ORDER = ['loop', 'join', 'exit', 'test', 'next', 'back', 'after', 'adrp', 'ret', 'in']

def label_key(l):
    m = re.match(r'(loop\d+)(_([a-z]+))?', l)
    kind = (m.group(3) or 'loop') if m else re.match(r'[a-z]+', l).group(0)
    return (LABEL_ORDER.index(kind) if kind in LABEL_ORDER else 99, l)

def listing(lay, f):
    """The code of f as lines: a line "name:" for the labels at each
    instruction, and each instruction at its offset from the start, with
    the branches inside f drawn as arrows on the right."""
    a0, size = lay.functions[f]
    code = [c for c in lay.code[f] if c[0] < a0 + size]    # not the padding
    at = collections.defaultdict(list)
    for l, o in lay.labels[f].items():
        at[o].append(l)
    for o in at:
        at[o].sort(key=label_key)
    data = {}
    for n, (a, sz) in lay.data.items():
        data.setdefault(a, n)
    for fn, vs in lay.consts.items():
        for k, (v, w) in enumerate(vs, 1):
            data.setdefault(v, fn + ('_consts' if len(vs) == 1 else '_const%d' % k))
    for g, a in lay.got.items():
        data.setdefault(a, 'got_' + g)
    rows = []                   # (text, offset of the instruction or None)
    page = {}
    notes = getattr(lay, 'inline_at', {}).get(f, {})
    for x, o, args in code:
        off = x - a0
        if off in notes:
            rows.append(('// inlined: ' + notes[off], None))
        if at[off]:
            line = ''
            for l in at[off]:
                if line and len(line) + len(l) + 2 > 44:
                    rows.append((line, None)); line = ''
                line += (' ' if line else '') + l + ':'
            rows.append((line, None))
        t = target(args)
        note = ''
        if o == 'adrp':
            m = re.match(r'(x\d+), ([0-9a-f]+) <', args)
            if m:
                page[m.group(1)] = int(m.group(2), 16)
            args = re.sub(r'[0-9a-f]+ <[^>]*>', '<page>', args)
        else:
            m = re.match(r'(?:[xwqdsbh]\d+), \[(x\d+)(?:, #(\d+))?\]', args) if o.startswith('ld') or o.startswith('st') else \
                re.match(r'(?:x\d+), (x\d+), #0x([0-9a-f]+)$', args) if o == 'add' else None
            if m and m.group(1) in page:
                v = page[m.group(1)] + (int(m.group(2), 16) if o == 'add' else int(m.group(2) or 0))
                if v in data:
                    note = '  // ' + data[v]
            if t is not None:
                if a0 <= t < a0 + 4 * len(code) and (BRANCH.match(o)):
                    ls = at.get(t - a0)
                    args = re.sub(r'[0-9a-f]+ <[^>]*>', ls[0] if ls else '+0x%x' % (t - a0), args)
                else:
                    m = re.search(r'<([^>+]+)(\+0x[0-9a-f]+)?>', args)
                    callee = lay.fname(m.group(1), t) if m else '?'
                    args = re.sub(r'[0-9a-f]+ <[^>]*>', callee + (m.group(2) or ''), args)
            args = re.sub(r'\s*//.*$', '', args)
            # drop objdump's own comments, e.g. the decimal value of an immediate
        if o in ('b', 'bl') or BRANCH.match(o) or o == 'adrp':
            args = re.sub(r'\s*//.*$', '', args)
        rows.append(('%7s  %-7s %s' % ('+0x%x' % off, o, args), off))
        if note:
            rows.append((' ' * 17 + note.strip(), None))
    # Arcs for the branches inside f, from the row of the branch to the row
    # of its target, each in a column, the shortest ones nearest the code
    row_of = {off: i for i, (_, off) in enumerate(rows) if off is not None}
    arcs = []
    for x, o, args in code:
        t = target(args)
        if BRANCH.match(o) and t is not None and a0 <= t < a0 + 4 * len(code) and t - a0 in row_of:
            arcs.append((row_of[x - a0], row_of[t - a0]))
    width = max(len(t) for t, _ in rows) + 2
    ncols = max(0, min(12, (78 - width - 2) // 2))
    cols = [[] for _ in range(ncols)]
    placed = []
    for src, dst in sorted(arcs, key=lambda a: (abs(a[0] - a[1]), a)):
        lo, hi = min(src, dst), max(src, dst)
        for c in range(ncols):
            if all(hi < l or lo > h for l, h in cols[c]):
                cols[c].append((lo, hi)); placed.append((src, dst, lo, hi, c)); break
    grid = [[' '] * (2 * ncols + 2) for _ in rows]
    for src, dst, lo, hi, c in placed:
        for r in range(lo + 1, hi):
            if grid[r][2 * c + 1] == ' ':
                grid[r][2 * c + 1] = '|'
    for src, dst, lo, hi, c in placed:
        for r in (src, dst):
            for k in range(2 * c + 1):
                if grid[r][k] not in '+<':
                    grid[r][k] = '-'
            grid[r][2 * c + 1] = '+'
        grid[dst][0] = '<'
    out = []
    for (t, _), g in zip(rows, grid):
        line = '  ' + t.ljust(width) + ''.join(g) if placed else '  ' + t
        out.append(line.rstrip())
    return out

def listings(lay):
    out = []
    for f, (a, sz) in sorted(lay.functions.items(), key=lambda x: x[1][0]):
        out.append('(*** %s: 0x%x, 0x%x bytes\n' % (f, a, sz))
        out += listing(lay, f)
        out.append(' ***)\n')
    return '\n'.join(out)

def main():
    ap = argparse.ArgumentParser(description='Generate the layout file of a libs2n.so')
    ap.add_argument('binary')
    ap.add_argument('--name', help='name of the build in the header, e.g. "gcc 12 -O2"')
    ap.add_argument('--objdump', default=os.environ.get('OBJDUMP', 'objdump'))
    ap.add_argument('--nm', default=os.environ.get('NM', 'nm'))
    ap.add_argument('--readelf', default=os.environ.get('READELF', 'readelf'))
    ap.add_argument('--dwarf', action='store_true',
                    help='add labels for inlined calls from the split debug information')
    ap.add_argument('--dwp', help='the split debug information (default BINARY.dwp)')
    ap.add_argument('--code', help='write the listings of the code to this file, '
                    'not into the layout file')
    args = ap.parse_args()
    lay = Layout(args.binary, args.objdump, args.nm, args.readelf)
    if args.dwarf:
        add_inline(lay, args.binary, args.dwp or args.binary + '.dwp')
    lay.check_names()
    code = open(args.code, 'w') if args.code else None
    write(lay, args.name or os.path.basename(args.binary), sys.stdout, code)
    if code:
        code.close()

if __name__ == '__main__':
    main()
