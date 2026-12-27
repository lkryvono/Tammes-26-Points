"""The Lean modules of the search, from their short form.

The search is a tree: a state (a partial triangulation) and a step that closes it or replaces it by all of its
children. Lean checks this tree in pieces ("units"). A module of units contains the steps, the finished maps, the
cuts and the first states as compressed text. The short form *.units leaves out what follows from the steps: the
states, the faces, the prices of the closed stars, the largest value of every face in a cut. units.c runs the search
again along the stored steps and computes them. The remaining numbers are stored with an arithmetic code; the
probabilities are learned from the numbers before and depend on the state of the search.
Nothing has to be trusted here: Lean checks the modules, and unpack.py compares them with MANIFEST.sha256.

    unpack(data, directory)    the modules of one file as a dictionary {file name: text}

A file consists of the length of the first part (4 bytes), the first part (xz: beginning, end and lines of every module
as patterns) and the numbers (read by units.c).
The C program units.c is compiled by native.py.
"""
import json
import lzma
import os
import struct
import subprocess
import tempfile

import native


def unpack(data, directory):
    size = int.from_bytes(data[:4], "little")
    info = json.loads(lzma.decompress(data[4:4 + size]))
    run, tables = native.path("units.exe"), native.path("search%d.case" % info["points"])
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        a, b = os.path.join(d, "a"), os.path.join(d, "b")
        with open(a, "wb") as f:
            f.write(data[4 + size:])
        subprocess.run([run, "d", tables, a, b], check=True, stdout=subprocess.DEVNULL)
        with open(b, "rb") as f:
            text = f.read()
    place, out = 0, {}

    def numbers(n):
        nonlocal place
        place += 4 * n
        return struct.unpack_from("<%dI" % n, text, place - 4 * n)

    def string(n):
        nonlocal place
        place += n
        return text[place - n:place]

    for g in info["groups"]:
        name = info["folder"] + g["name"]
        kind, _, count = numbers(3)
        roots = [numbers(3) for _ in range(count)]
        parts = numbers(numbers(1)[0])
        unit = ["%d_%d" % (r, k) for r, _, n in roots for k in range(n)]
        out[name + "S.lean"] = g["states"][0] + string(numbers(1)[0]).decode() + g["states"][1]
        first = 0
        for j, n in enumerate(parts):
            line = "".join(g["unit"].replace("@", u) for u in unit[first:first + n])
            out[name + "U%d.lean" % j] = g["units"][j][0] + string(numbers(1)[0]).decode() + g["units"][j][1] + line + g["end"]
            first += n
        used, q, lines = string(numbers(1)[0]), 0, []
        for r, word, n in roots:
            for k in range(n):
                m = int.from_bytes(used[q:q + 2], "little")
                below = struct.unpack_from("<%dH" % (2 * m), used, q + 2)
                q += 2 + 4 * m
                proof = "⟨" + "".join("a%d_%d, " % x for x in zip(below[::2], below[1::2])) + "trivial⟩" if m else "trivial"
                lines.append(g["closed"].replace("@", "%d_%d" % (r, k)).replace("#", proof))
            length = g["length"]
            degrees = [4 + (word >> 2 * (length - 1 - i) & 3) for i in range(length)]
            lines.append(g["root"].replace("@", "%d_%d" % (r, n - 1)).replace("$", str(r)).replace("%", str(degrees)))
        out[name + ".lean"] = g["begin"] + "".join(lines) + g["end"]
    if place != len(text):
        raise ValueError("unpack: length")
    return out
