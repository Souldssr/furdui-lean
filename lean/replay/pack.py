"""Pack the published HoffmanBasis lean4export file for Lean's kernel.

The packer has no authority to add declarations. It drops declarations that
mathlib already supplies, keeps a shared expression DAG and writes data only.
Replay.lean rejects new axioms and checks every added declaration.
"""
from array import array
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import sys
import orjson
import zstandard

DIGEST = "236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
NS = "OAI.NumberTheory.Transcendence.MixedTate.Hoffman."
TARGETS = {NS + s for s in ("hoffman_basis_rat", "hoffman_basis_alg", "algebraicIndependent_pi_oddZeta")}
BINDERS = {"default": 0, "implicit": 1, "strictImplicit": 2, "instImplicit": 3}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def records(file):
    digest = sha256()
    with file.open("rb") as f, zstandard.ZstdDecompressor().stream_reader(f) as src:
        rest = b""
        while block := src.read(4 << 20):
            digest.update(block)
            rows = (rest + block).split(b"\n")
            rest = rows.pop()
            for row in rows:
                yield orjson.loads(row)
        if rest:
            yield orjson.loads(rest)
    require(digest.hexdigest() == DIGEST, f"Unrecognized export {digest.hexdigest()}")
    print("Verified uncompressed export SHA-256", DIGEST, flush=True)


def get_data(file, lib):
    names = [""]
    pieces = []
    levels = []
    other = []
    decls = []
    kinds = Counter()
    # For all expressions, a,b,c are children or raw indices as appropriate.
    # The fixed-width arrays avoid retaining millions of JSON objects.
    tag = bytearray()
    a, b, c, extra = (array("I") for _ in range(4))
    literals = []
    roots = []
    goals = set()
    rows = records(file)
    meta = next(rows)["meta"]
    require(meta["lean"]["githash"] == LEAN and meta["format"]["version"] == "3.1.0", meta)
    print("Reading", meta, flush=True)
    for o in rows:
        if "ie" in o:
            if o["ie"] != len(tag):
                raise ValueError(f"Bad expression index {o['ie']}, expected {len(tag)}")
            y = z = u = 0
            if "app" in o:
                v = o["app"]
                t, x, y = 0, v["fn"], v["arg"]
            elif "const" in o:
                v = o["const"]
                t, x, y = 1, v["name"], len(other)
                other.append(v["us"])
            elif "bvar" in o:
                t, x = 2, o["bvar"]
            elif "lam" in o or "forallE" in o:
                t = 3 if "lam" in o else 4
                v = o["lam"] if t == 3 else o["forallE"]
                x, y, z, u = v["type"], v["body"], v["name"], BINDERS[v["binderInfo"]]
            elif "letE" in o:
                v = o["letE"]
                t, x, y, z = 5, v["type"], v["value"], v["body"]
                u = 2 * v["name"] + int(v["nondep"])
            elif "proj" in o:
                v = o["proj"]
                t, x, y, z = 6, v["struct"], v["typeName"], v["idx"]
            elif "sort" in o:
                t, x = 7, o["sort"]
            elif "natVal" in o or "strVal" in o:
                t, x = (8 if "natVal" in o else 9), len(literals)
                literals.append(o.get("natVal", o.get("strVal")))
            else:
                raise ValueError(o)
            tag.append(t)
            a.append(x)
            b.append(y)
            c.append(z)
            extra.append(u)
        elif "in" in o:
            require(o["in"] == len(names), o)
            v = o.get("str", o.get("num"))
            p = names[v["pre"]]
            s = v["str"] if "str" in v else v["i"]
            pieces.append((v["pre"], s))
            names.append((p + "." if p else "") + str(s))
        elif "il" in o:
            require(o["il"] == len(levels) + 1, o)
            if "succ" in o:
                levels.append((0, o["succ"]))
            elif "param" in o:
                levels.append((1, o["param"]))
            elif "max" in o:
                levels.append((2, *o["max"]))
            else:
                levels.append((3, *o["imax"]))
        else:
            kind, v = next(iter(o.items()))
            if kind == "inductive":
                n = names[v["types"][0]["name"]]
            else:
                n = names[v["name"]]
            if n in lib:
                continue
            if n in TARGETS:
                goals.add(n)
            if kind == "inductive":
                for d in v["types"] + v["ctors"]:
                    require(not d["isUnsafe"], n)
                    roots.append(d["type"])
            else:
                require(kind in ("def", "thm", "opaque"), (kind, n))
                require(not v.get("isUnsafe") and v.get("safety", "safe") == "safe", n)
                roots.extend((v["type"], v["value"]))
            kinds[kind] += 1
            decls.append((kind, v))
    require(goals == TARGETS, f"Missing proof targets: {TARGETS - goals}")
    print("New declarations", kinds, "expression nodes", len(tag), flush=True)
    remap = array("I", [0]) * len(tag)
    for i in roots:
        remap[i] = 1
    for i in reversed(range(len(tag))):
        if not remap[i]:
            continue
        t = tag[i]
        if t in (0, 3, 4, 5, 6):
            remap[a[i]] = 1
            if t != 6:
                remap[b[i]] = 1
            if t == 5:
                remap[c[i]] = 1
    count = sum(remap)
    print("Needed nodes", count, "names", len(names), "levels", len(levels)+1, flush=True)
    # Little-endian words. Strings carry a byte length and zero padding.
    words = array("I", [0x48504631, len(pieces)])
    def string(s):
        v = s.encode("utf-8")
        words.append(len(v))
        words.frombytes(v + b"\0" * (-len(v) % 4))
    def vec(items):
        words.append(len(items))
        words.extend(items)
    for p,s in pieces:
        if isinstance(s, int):
            words.extend((0,p,s))
        else:
            words.extend((1,p))
            string(s)
    words.append(len(levels))
    for level in levels:
        words.extend(level)
    words.append(count)
    j = 0
    for i,t in enumerate(tag):
        if not remap[i]:
            continue
        remap[i] = j
        j += 1
        if t == 0:
            words.extend((0, remap[a[i]], remap[b[i]]))
        elif t == 1:
            words.extend((1, a[i]))
            vec(other[b[i]])
        elif t == 2 or t == 7:
            words.extend((t, a[i]))
        elif t == 3 or t == 4:
            words.extend((t, remap[a[i]], remap[b[i]], c[i], extra[i]))
        elif t == 5:
            words.extend((5, remap[a[i]], remap[b[i]], remap[c[i]], extra[i]))
        elif t == 6:
            words.extend((6, remap[a[i]], b[i], c[i]))
        else:
            words.append(t)
            string(literals[a[i]])
    words.append(len(decls))
    for k,d in decls:
        if k == "inductive":
            first = d["types"][0]
            words.append(3)
            vec(first["levelParams"])
            words.extend((first["numParams"], len(d["types"])))
            ctors = {v["name"]: v for v in d["ctors"]}
            for t in d["types"]:
                words.extend((t["name"], remap[t["type"]], len(t["ctors"])))
                for n in t["ctors"]:
                    words.extend((n, remap[ctors[n]["type"]]))
            continue
        words.append({"def":0,"thm":1,"opaque":2}[k])
        words.append(d["name"])
        vec(d["levelParams"])
        words.extend((remap[d["type"]], remap[d["value"]]))
        vec(d["all"])
        if k == "def":
            h = d["hints"]
            words.append(0 if h == "opaque" else 1 if h == "abbrev" else 2+h["regular"])
    words.append(0x454E4421)
    return words


def main():
    p = argparse.ArgumentParser()
    p.add_argument("export", type=Path)
    p.add_argument("mathlib_names", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    require(sys.byteorder == "little" and array("I").itemsize == 4, "Expected 32-bit little-endian words")
    lib = set(args.mathlib_names.read_text(encoding="utf8").splitlines())
    require("Real.pi" in lib and not TARGETS.intersection(lib), "Unexpected mathlib")
    words = get_data(args.export, lib)
    with args.output.open("wb") as out:
        words.tofile(out)
    print("Wrote", len(words)*4, "bytes to", args.output)


if __name__ == "__main__":
    main()
