"""The Lean modules of the trees of boxes, from their short form.

A certificate for a box consists of integers: weights of the vertices (w), numbers of the edges (n0, n, q, b), and for
every face an upper bound (m) together with the table that proves it (k). In the Lean modules these numbers stand as
compressed text. The short form *.trees contains the same numbers sorted by kind, compressed with xz, and leaves out the
bounds m: each bound is the maximum of a sum of three table entries over the active nodes of its face, so it can be
computed again from the other numbers, the box and the table. bounds.c does this (about one millisecond for a
certificate). Nothing has to be trusted here: Lean checks every bound.

    unpack(data, directory)    the modules of one file as a dictionary {file name: text};
                               directory contains tables<N>.json.xz
    content(text)              SHA-256 of a module that does not depend on the version of zlib: the compressed
                               strings are replaced by their contents

The C programs bounds.c and zpack.c are called through native.py.
"""
import array
import base64
import ctypes
import hashlib
import json
import lzma
import os
import re
import zlib

import native

KIND = r"packed|row_steps|blk_steps\w*|(?:row|blk)_map\w* \d+"
STRING = re.compile(r'^(%s) "([A-Za-z0-9+/]*)"$' % KIND, re.M)
PLACE = re.compile(r'^(%s) "@"$' % KIND, re.M)


def decode(text):
    """Base 64 with the lowest bits first, then deflate."""
    return zlib.decompressobj(-15).decompress(base64.b64decode(text[::-1])[::-1])


def encode(data):
    """The same text as in the Lean modules. Deflate is taken from zpack.c (zlib 1.2.11), because another version of zlib
    may write another string for the same data."""
    out, size = ctypes.create_string_buffer(len(data) + len(data) // 500 + 1000), ctypes.c_ulong()
    bad = native.library().rawdeflate(data, ctypes.c_ulong(len(data)), out, ctypes.c_ulong(len(out)), ctypes.byref(size), 8)
    assert bad == 0
    z = out.raw[:size.value]
    z += bytes(-len(z) % 3)
    return base64.b64encode(z[::-1])[::-1].decode()


def content(text):
    h = hashlib.sha256(STRING.sub(lambda m: m[1] + ' "@"', text).encode())
    for m in STRING.finditer(text):
        h.update(b"\0" + decode(m[2]))
    return h.hexdigest()


def tables(directory, points):
    """The tables by name: number of levels, number of parts, eight numbers for every node, active range of the edge."""
    key = (directory, points)
    if key not in tables.cache:
        with lzma.open(os.path.join(directory, "tables%d.json.xz" % points)) as f:
            tables.cache[key] = {name: (t[0], t[1], *(array.array("i", x) for x in t[2:])) for name, t in json.load(f).items()}
    return tables.cache[key]


tables.cache = {}


class Numbers:
    """Boxes, triangulations and symmetries of the modules, by namespace."""

    def __init__(self, points):
        self.points, self.box, self.faces, self.symmetries = points, {}, {}, {}

    def read(self, text, strings):
        """text: a module with "@" for the strings; strings: their contents. Returns for each string its namespace and part."""
        places, it = [], iter(strings)
        for part in re.split(r"^(?=namespace )", text, flags=re.M):
            m = re.match(r"namespace (\S+)", part)
            space = m[1] if m else ""
            for place in PLACE.finditer(part):
                kind, raw = next(it)
                assert kind == place[1]
                places.append((space, part))
                if kind == "packed":
                    i = 0
                    while i < len(raw):
                        n = raw[i + 1]
                        name = raw[i + 2:i + 2 + n].decode()
                        size = int.from_bytes(raw[i + 2 + n:i + 6 + n], "little")
                        self.box[space, name] = raw[i + 6 + n:i + 6 + n + size]
                        i += 6 + n + size
                elif "_map" in kind:
                    self.faces[space] = raw
            m = re.search(r"^def Aut : List \(Nat × Nat × Nat\) := \[(.*)\]$", part, re.M)
            if m:
                self.symmetries[space] = [[int(x) >> 5 * i & 31 for i in range(self.points)]
                                          for x in re.findall(r"\((\d+), \d+, \d+\)", m[1])]
        return places

    def boxes(self, space, part, head, steps, edges, rows, lists):
        """The box in which each certificate is tested: for every edge the lower and the upper end in 1/1024."""
        N, E, R = self.points, edges, rows
        ends = [(head[7 + 2 * e], head[8 + 2 * e]) for e in range(E)]
        place = [3 * (max(p) * (max(p) - 1) // 2 + min(p)) for p in ends]
        number = {}
        for e, (u, v) in enumerate(ends):
            number[u, v] = number[v, u] = e
        moved = [[number[s[u], s[v]] for u, v in ends] for s in self.symmetries.get(space, [])]
        last = {int(a): int(b) for a, b in re.findall(r"\bone Ts (?:\d+ )?P f(\d+) \(?(?:Row\.salt )?X(\d+)", part)}

        def box(i):
            data = self.box[space, "X%d" % i]
            data += bytes(max(0, 3 * N * (N - 1) // 2 - len(data)))
            x = array.array("h")
            for j in place:
                y = data[j] | data[j + 1] << 8 | data[j + 2] << 16
                x.append(y & 4095)
                x.append(y >> 12)
            return x

        out, r = array.array("h"), 0
        for i in range(lists):
            o = 7 + 2 * E + 6 * i
            first, count = int.from_bytes(head[o + 1:o + 4], "little"), int.from_bytes(head[o + 4:o + 6], "little")
            if head[o] == 1:                      # a single certificate: the whole box is empty
                out.extend(box(last[first]))
                r += 1
                continue
            x = box(first)
            for _ in range(count):                # a step: one side of the cut is empty, the other one is the next box
                flags, e, cut = steps[r], number[steps[R + r], steps[2 * R + r]], steps[3 * R + r] + 256 * steps[4 * R + r]
                low, high = x[2 * e], x[2 * e + 1]
                same = {e}
                for p in moved:
                    if all(x[2 * p[j]] == x[2 * j] and x[2 * p[j] + 1] == x[2 * j + 1] for j in range(E)):
                        same.add(p[e])
                empty, rest = ((cut, high), (low, cut)) if flags & 2 else ((low, cut), (cut, high))
                y = x[:]
                for j in same if flags & 1 else (e,):
                    y[2 * j], y[2 * j + 1] = empty
                for j in (e,) if flags & 1 else same:
                    x[2 * j], x[2 * j + 1] = rest
                out.extend(y)
                r += 1
        assert r == R
        return out

    def bounds(self, directory, space, part, field, E, H, R, S):
        """The bounds of all faces, in the order in which the module stores them."""
        box = self.boxes(space, part, field["head"], field["op"], E, R, S)
        names = re.findall(r"LB(\d+(?:x\d+)?)\.L\b", re.search(r'^local notation "Ts" => (.*)$', part, re.M)[1])
        T, n, ints = [tables(directory, self.points)[a] for a in names], len(names), ctypes.POINTER(ctypes.c_int)
        columns = [(ints * n)(*[ctypes.cast(t[j].buffer_info()[0], ints) for t in T]) for j in (2, 3, 4)]
        out = ctypes.create_string_buffer(5 * H * R)
        bad = native.library().bounds(
            self.points, E, H, R, bytes(field["head"][7:7 + 2 * E]), self.faces[space],
            b"".join(field[a] for a in ("w", "n0", "n", "q", "b", "k")), field["h"], ctypes.c_void_p(box.buffer_info()[0]),
            (ctypes.c_int * n)(*[t[0] for t in T]), (ctypes.c_int * n)(*[t[1] for t in T]), *columns, out)
        assert bad == 0, (space, bad)
        return out.raw


def unpack(data, directory):
    size = int.from_bytes(data[:4], "little")
    info, at, stream = json.loads(lzma.decompress(data[4:4 + size])), 4 + size, {}
    for name, length in info["parts"]:
        stream[name] = memoryview(lzma.decompress(data[at:at + length]))
        at += length
    used, N, numbers, modules, result = dict.fromkeys(stream, 0), info["N"], Numbers(info["N"]), [], {}

    def take(name, length):
        i = used[name]
        used[name] = i + length
        assert used[name] <= len(stream[name])
        return bytes(stream[name][i:i + length])

    texts = bytes(stream["text"]).decode().split("\0")[:-1]
    for name, text, sizes in zip(info["names"], texts, info["info"], strict=True):
        strings = []
        for kind, z in zip(PLACE.findall(text), sizes, strict=True):
            if isinstance(z, int):
                strings.append((kind, take("other", z)))
                continue
            _, E, H, R, S, own = z
            length = dict(head=7 + 2 * E + 6 * S, op=5 * R, w=2 * N * R, n0=3 * E * R, n=2 * E * R, q=2 * E * R, b=2 * E * R, k=H * R, h=R)
            field = {a: take(a, n) for a, n in length.items()}
            field["m"] = take("m", 5 * H * R) if own else None
            strings.append((kind, (field, (E, H, R, S))))
        modules.append((name, text, strings, numbers.read(text, strings)))
    for name, text, strings, places in modules:
        new = []
        for (kind, raw), (space, part) in zip(strings, places):
            if isinstance(raw, tuple):
                field, shape = raw
                field["m"] = field["m"] or numbers.bounds(directory, space, part, field, *shape)
                raw = b"".join(field[a] for a in ("head", "op", "w", "n0", "n", "q", "b", "m", "k"))
            new.append('%s "%s"' % (kind, encode(raw)))
        it = iter(new)
        result[name] = PLACE.sub(lambda m: next(it), text)
    return result
