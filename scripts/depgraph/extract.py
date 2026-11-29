#!/usr/bin/env python3
"""Static extraction of the module and declaration dependency graphs of `src/`.

No Lean toolchain is needed: the script reads the `.lean` sources as text.

* Module graph: the `import` lines of every file under `src/`.
* Declaration graph: every top-level `theorem`, `lemma`, `def`, `abbrev`, `instance`,
  `structure`, `class`, `inductive`, `opaque`, `axiom` and `alias`, with its docstring and
  statement. An edge `a → b` means that the text of `a` (statement or proof) names `b`.
  Names are resolved like Lean resolves them where that can be done from the text alone
  (current namespace and its parents, `open` lines, `_root_`), and dot notation (`D.foo`) is
  resolved by suffix, restricted to the modules that the file imports.

What a text scan cannot see: instances found by type class search, `simp` lemmas used by `simp`
without being named, coercions, and names produced by tactics or attributes (`to_additive`,
`simps`). See `docs/depgraph/README.md`.

Usage: python3 scripts/depgraph/extract.py [--src src] [--out docs/depgraph/data.js]
"""

from __future__ import annotations

import argparse
import bisect
import json
import re
import subprocess
import sys
from collections import defaultdict, deque
from pathlib import Path

DECL_KINDS = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "class",
              "inductive", "opaque", "axiom", "alias", "irreducible_def")
MODIFIERS = {"private", "protected", "noncomputable", "public", "partial", "unsafe", "nonrec",
             "meta", "scoped", "local"}
SIG_MAX = 1200     # characters of a statement kept for display
DOC_MAX = 1500     # characters of a docstring kept for display
SRC_MAX = 60000    # characters of the source of one declaration kept for display

# Lean identifiers: letters (Greek except λ Π Σ), letter-like symbols, digits, sub/superscripts,
# `_ ' ! ?`, joined by `.`.
_ID_START = r"A-Za-z_\u00C0-\u024F\u0370-\u039F\u03A1\u03A2\u03A4-\u03BA\u03BC-\u03FF" \
            r"\u1D00-\u1DBF\u1F00-\u1FFF\u2100-\u214F\U0001D400-\U0001D7FF"
_ID_REST = _ID_START + r"0-9'!?\u2070-\u209F\u1D62-\u1D6A\u2C7C"
ID_ATOM = rf"(?:[{_ID_START}][{_ID_REST}]*|«[^»]*»)"
# a leading `.` is kept: `.foo` is dot notation on the expected type
ID_RE = re.compile(rf"(?<![{_ID_REST}.])\.?{ID_ATOM}(?:\.{ID_ATOM})*")

LEAN_KEYWORDS = set("""
fun by have show from at with match do let in if then else for calc exact intro intros refine
rw simp simpa using only obtain rcases rintro use apply constructor cases induction generalizing
ext congr norm_num linarith nlinarith positivity ring field gcongr grw omega decide trivial
Type Sort Prop where deriving instance this fun_prop aesop tauto exacts suffices
sorry theorem lemma def abbrev structure class inductive namespace section end open variable
universe true false True False
""".split())


# --------------------------------------------------------------------------------------------
# Comment handling


def strip_comments(text: str):
    """Blank out comments and string literals, keeping newlines and columns.

    Returns the cleaned text, the docstrings `(end_offset, text)` and the module docstrings.
    """
    out = list(text)
    docs, mod_docs = [], []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "-" and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif c == "/" and text.startswith("/-", i):
            kind = "doc" if text.startswith("/--", i) else "mod" if text.startswith("/-!", i) \
                else "plain"
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            body = text[i + 3:j - 2] if kind != "plain" else ""
            if kind == "doc":
                docs.append((j, body.strip(), i))
            elif kind == "mod":
                mod_docs.append(body.strip())
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out), docs, mod_docs


# --------------------------------------------------------------------------------------------
# Per-file scan


def split_commands(clean: str):
    """Yield `(start_offset, line_no, chunk)` for every command that starts in column 0."""
    starts = [0] + [m.end() for m in re.finditer(r"\n", clean)]
    lines = clean.split("\n")
    cmd_starts = [(starts[i], i + 1) for i, ln in enumerate(lines) if ln and not ln[0].isspace()]
    for idx, (off, line_no) in enumerate(cmd_starts):
        end = cmd_starts[idx + 1][0] if idx + 1 < len(cmd_starts) else len(clean)
        yield off, line_no, clean[off:end]


def depth0_split(chunk: str):
    """Split a declaration at its first `:=`, `where` or `|` outside brackets."""
    depth = 0
    i, n = 0, len(chunk)
    while i < n:
        c = chunk[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if chunk.startswith(":=", i):
                return chunk[:i], chunk[i + 2:]
            if chunk.startswith("where", i) and (i == 0 or chunk[i - 1].isspace()) and \
                    (i + 5 >= n or chunk[i + 5].isspace()):
                return chunk[:i], chunk[i:]
            if c == "|" and re.search(r"\n[ \t]*$", chunk[:i]):
                return chunk[:i], chunk[i:]
        i += 1
    return chunk, ""


HEADER_RE = re.compile(
    r"^(?P<attrs>(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*)"
    r"(?P<mods>(?:(?:" + "|".join(MODIFIERS) + r")\s+)*)"
    r"(?P<kind>class\s+inductive|" + "|".join(DECL_KINDS) + r")\b\s*"
    r"(?P<name>" + ID_ATOM + r"(?:\." + ID_ATOM + r")*)?")


def scan_file(path: Path, module: str):
    text = path.read_text(encoding="utf-8")
    clean, docs, mod_docs = strip_comments(text)
    newlines = [m.start() for m in re.finditer(r"\n", text)]

    imports = []
    for m in re.finditer(r"^(?:public\s+|meta\s+|private\s+)*import\s+(\S+)", clean, re.M):
        imports.append(m.group(1))

    title = ""
    if mod_docs:
        m = re.search(r"^#\s+(.+)$", mod_docs[0], re.M)
        title = m.group(1).strip() if m else mod_docs[0].split("\n")[0].strip()

    # scope stack: (kind, name, opens)
    scopes = [("file", "", [])]
    decls = []
    doc_ptr = 0
    docs.sort()

    def namespace():
        return ".".join(s[1] for s in scopes if s[0] == "namespace" and s[1])

    def opens():
        acc = []
        for s in scopes:
            acc.extend(s[2])
        return acc

    for off, line_no, chunk in split_commands(clean):
        # the docstring immediately before this command
        doc, doc_start = "", off
        while doc_ptr < len(docs) and docs[doc_ptr][0] <= off:
            if _only_space(text, docs[doc_ptr][0], off):
                doc, doc_start = docs[doc_ptr][1], docs[doc_ptr][2]
            else:
                doc, doc_start = "", off
            doc_ptr += 1
        head = chunk.lstrip()
        local_opens = []
        # `open A B in`, `set_option … in`, `include … in`, `omit … in` prefixes
        while True:
            m = re.match(r"(open|set_option|include|omit|seal|unseal)\b([^\n]*?)\bin\s*\n", head)
            if not m:
                break
            if m.group(1) == "open":
                local_opens += _open_names(m.group(2))
            head = head[m.end():]
        first = head.split(None, 1)[0] if head.split() else ""
        if first == "namespace":
            name = head.split()[1]
            for part in name.split("."):
                scopes.append(("namespace", part, []))
            continue
        if first in ("section", "noncomputable", "public", "@[expose]") and \
                re.match(r"(@\[expose\]\s*)?(public\s+)?(noncomputable\s+)?section\b", head):
            m = re.match(r"(?:@\[expose\]\s*)?(?:public\s+)?(?:noncomputable\s+)?section\s*(\S*)",
                         head)
            scopes.append(("section", m.group(1) if m else "", []))
            continue
        if first == "end":
            parts = head.split()
            name = parts[1] if len(parts) > 1 and not parts[1].startswith("#") else ""
            pops = len(name.split(".")) if name else 1
            for _ in range(pops):
                if len(scopes) > 1:
                    scopes.pop()
            continue
        if first == "open":
            scopes[-1][2].extend(_open_names(head[4:].split("\n")[0]))
            continue
        m = HEADER_RE.match(head)
        if not m or not m.group("kind"):
            continue
        kind = re.sub(r"\s+", " ", m.group("kind"))
        name = m.group("name")
        ns = namespace()
        if kind == "instance" and (not name or name in ("priority",) or
                                   head[m.end("kind"):].lstrip().startswith((":", "(", "[", "{"))):
            name = None
        sig, body = depth0_split(head[m.end("kind"):] if name is None else head[m.end():])
        if name is None:
            full = f"{ns + '.' if ns else ''}instance@{path.stem}:{line_no}"
            anonymous = True
        else:
            anonymous = False
            full = name[7:] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
        aliases = []
        if kind in ("structure", "class"):
            aliases = _structure_members(full, body)
        elif kind in ("inductive", "class inductive"):
            aliases = [f"{full}.{c}" for c in re.findall(rf"\n\s*\|\s*({ID_ATOM})", body)]
        mods = m.group("mods").split()
        decls.append({
            "name": full,
            "kind": kind,
            "module": module,
            "line": line_no,
            "ns": ns,
            "opens": opens() + local_opens,
            "private": "private" in mods,
            "anonymous": anonymous,
            "doc": doc[:DOC_MAX],
            "sig": _tidy(_display_sig(kind, name, sig)),
            "sig_ids": _ids(sig),
            "body_ids": _ids(body),
            "aliases": aliases,
            "src": text[doc_start:_src_end(docs, off, off + len(chunk))].rstrip()[:SRC_MAX],
            "src_line": bisect.bisect_left(newlines, doc_start) + 1,
        })
    return {"module": module, "imports": imports, "title": title,
            "lines": text.count("\n") + 1}, decls


def _src_end(docs, start, end):
    """The end of a declaration's text: before the docstring of the next command, if any."""
    for _, _, doc_start in docs:
        if start < doc_start < end:
            return doc_start
    return end


def _only_space(text, a, b):
    seg = text[a:b]
    seg = re.sub(r"@\[(?:[^\[\]]|\[[^\]]*\])*\]", "", seg)
    return seg.strip() == ""


def _open_names(s):
    s = re.sub(r"\b(hiding|renaming)\b.*", "", s)
    s = re.sub(r"\([^)]*\)", "", s)
    return [w for w in s.split() if w not in ("scoped", "in")]


def _structure_members(full, body):
    members = [f"{full}.mk"]
    m = re.search(rf"where\s*\n?\s*({ID_ATOM})\s*::", body)
    if m:
        members.append(f"{full}.{m.group(1)}")
    for fm in re.finditer(rf"\n\s{{2,}}\(?((?:{ID_ATOM}\s+)*{ID_ATOM})\s*(?=[:({{\[])", body):
        for f in fm.group(1).split():
            if f not in LEAN_KEYWORDS:
                members.append(f"{full}.{f}")
    return members


def _ids(s):
    return sorted({t for t in ID_RE.findall(s)} - LEAN_KEYWORDS)


def _tidy(s):
    s = re.sub(r"[ \t]+\n", "\n", s).strip()
    return s if len(s) <= SIG_MAX else s[:SIG_MAX] + " …"


def _display_sig(kind, name, sig):
    return f"{kind} {name or ''}{sig}".rstrip()


# --------------------------------------------------------------------------------------------
# Resolution


def resolve(decls, modules):
    by_name = {}
    for i, d in enumerate(decls):
        by_name.setdefault(d["name"], i)
    for i, d in enumerate(decls):
        for a in d["aliases"]:
            by_name.setdefault(a, i)
    # suffix index for dot notation: the last one and two components
    suffix = defaultdict(set)
    for name, i in by_name.items():
        parts = name.split(".")
        for k in (1, 2):
            if len(parts) > k:
                suffix[".".join(parts[-k:])].add(i)

    closure = import_closure(modules)
    direct = {m["module"]: set(m["imports"]) | {m["module"]} for m in modules}
    mod_of = [d["module"] for d in decls]

    def visible(i, mod):
        return mod_of[i] == mod or mod_of[i] in closure.get(mod, ())

    stats = {"exact": 0, "dot": 0, "ambiguous": 0}
    memos = {}
    for i, d in enumerate(decls):
        ns_parts = d["ns"].split(".") if d["ns"] else []
        prefixes = [".".join(ns_parts[:k]) for k in range(len(ns_parts), -1, -1)]
        # `theorem A.B.c` opens `A.B` and `A` for its own statement and proof
        own = d["name"].split(".")[:-1]
        for k in range(len(own), 0, -1):
            p = ".".join(own[:k])
            if p not in prefixes:
                prefixes.insert(len(own) - k, p)
        # an `open X` line may name `X` relative to the namespace or to an earlier `open`
        opens = list(dict.fromkeys(d["opens"]))
        opened = list(dict.fromkeys(
            f"{base}.{o}" if base else o for o in opens for base in prefixes + opens if base != o))

        memo = memos.setdefault((tuple(prefixes), tuple(opened)), {})

        def look(tok):
            if tok not in memo:
                memo[tok] = look_uncached(tok)
            return memo[tok]

        def look_uncached(tok):
            if tok.startswith("_root_."):
                return by_name.get(tok[7:])
            for p in prefixes:
                j = by_name.get(f"{p}.{tok}" if p else tok)
                if j is not None:
                    return j
            for q in opened:
                j = by_name.get(f"{q}.{tok}")
                if j is not None:
                    return j
            return None

        def by_suffix(tail):
            cands = [c for c in suffix.get(tail, ()) if visible(c, d["module"])]
            if len(cands) > 1:
                # prefer the file itself and the files it imports directly
                near = [c for c in cands if mod_of[c] in direct[d["module"]]]
                if len(near) == 1:
                    return near[0]
                stats["ambiguous"] += 1
            return cands[0] if len(cands) == 1 else None

        def resolve_tok(tok):
            """The declarations that a token names: one in scope, then dot-notation calls."""
            if tok.startswith("."):
                parts = tok[1:].split(".")
                found = []
                for part in parts:
                    if "_" in part or len(part) >= 8:
                        j = by_suffix(part)
                        if j is not None:
                            stats["dot"] += 1
                            found.append(j)
                return found
            j = look(tok)
            if j is not None:
                stats["exact"] += 1
                return [j]
            parts = tok.split(".")
            found, start = [], 1
            # a prefix of the token may be a declaration and the rest projections: `foo.le`
            for k in range(len(parts) - 1, 0, -1):
                j = look(".".join(parts[:k]))
                if j is not None:
                    stats["exact"] += 1
                    found.append(j)
                    start = k
                    break
            if len(parts) == 1:
                # a bare name with `_` that the scope rules miss (an `export`, a namespace the
                # scan did not see): accept a unique visible declaration with that last part
                if "_" in tok and len(tok) >= 6:
                    j = by_suffix(tok)
                    if j is not None:
                        stats["dot"] += 1
                        found.append(j)
                return found
            # dot notation `x.foo.bar`: each later part is a call on the previous result.
            # Resolve `foo.bar` together first, then each part on its own by its last name;
            # short names after the first (`le`, `pos`, `symm`) are left out, being mostly Mathlib's.
            if not found and len(parts) >= 3:
                j = by_suffix(".".join(parts[-2:]))
                if j is not None:
                    stats["dot"] += 1
                    return [j]
            # `NeZero.pos`: a capitalised first part longer than one letter is a namespace that
            # is not ours (Mathlib's), not a variable like `D` or `hP`
            if not found and len(parts[0]) > 1 and parts[0][0].isupper():
                return found
            for k in range(start, len(parts)):
                part = parts[k]
                if k > 1 and "_" not in part and len(part) < 8:
                    continue
                j = by_suffix(part)
                if j is not None:
                    stats["dot"] += 1
                    found.append(j)
            return found

        deps_s, deps_p = set(), set()
        for tok in d["sig_ids"]:
            deps_s.update(resolve_tok(tok))
        for tok in d["body_ids"]:
            deps_p.update(resolve_tok(tok))
        deps_s.discard(i)
        deps_p -= deps_s | {i}
        d["ds"] = sorted(deps_s)
        d["dp"] = sorted(deps_p)
    return stats


def import_closure(modules):
    imp = {m["module"]: [x for x in m["imports"] if x in _known(modules)] for m in modules}
    closure = {}
    for m in imp:
        seen, q = set(), deque(imp[m])
        while q:
            x = q.popleft()
            if x in seen:
                continue
            seen.add(x)
            q.extend(imp.get(x, ()))
        closure[m] = seen
    return closure


def transitive_reduction(adj):
    """Drop every edge `a → b` that is implied by a longer path. `adj` must be acyclic."""
    n = len(adj)
    order, state = [], [0] * n

    def visit(v):
        stack = [(v, iter(adj[v]))]
        state[v] = 1
        while stack:
            u, it = stack[-1]
            w = next(it, None)
            if w is None:
                stack.pop()
                order.append(u)
            elif not state[w]:
                state[w] = 1
                stack.append((w, iter(adj[w])))

    for v in range(n):
        if not state[v]:
            visit(v)
    reach = [0] * n            # bitset of the vertices reachable from v, v excluded
    for v in order:            # children come first
        r = 0
        for w in adj[v]:
            r |= reach[w] | (1 << w)
        reach[v] = r
    out = []
    for v in range(n):
        via = 0
        for w in adj[v]:
            via |= reach[w]
        out.append(sorted(w for w in set(adj[v]) if not (via >> w) & 1))
    return out


def folder_of(module):
    parts = module.split(".")
    return ".".join(parts[:2]) if len(parts) > 2 else parts[0]


def proof_tree(decls, spine_arg, major_arg):
    """A spanning tree of the declarations reachable from the spine.

    The spine is a chain fixed by hand (the main line of the proof), the major branches hang from
    given parents, and every other declaration hangs from the declaration that first reaches it
    in a breadth-first search started from the spine and the major branches, in that order.
    Returns the parent of each node in the tree (-1 for the root), subtree sizes, the spine and
    the major branches as indices.
    """
    by_name = {d["name"]: i for i, d in enumerate(decls)}
    spine = [by_name[n] for n in spine_arg.split(",") if n in by_name]
    major = []
    parent = {}
    for k, i in enumerate(spine):
        parent[i] = spine[k - 1] if k else -1
    for pair in major_arg.split(","):
        child, _, par = pair.partition(":")
        if child in by_name and par in by_name and by_name[par] in parent:
            parent.setdefault(by_name[child], by_name[par])
            major.append(by_name[child])
        elif child in by_name and par in by_name:
            # parent is itself a major branch listed later; resolve in a second pass
            major.append(by_name[child])
            parent.setdefault(by_name[child], by_name[par])
    q = deque(spine + major)
    while q:
        i = q.popleft()
        for j in decls[i]["ds"] + decls[i]["dp"]:
            if j not in parent:
                parent[j] = i
                q.append(j)
    children = defaultdict(list)
    for c, p in parent.items():
        if p >= 0:
            children[p].append(c)
    size = {}
    order, stack = [], [spine[0]] if spine else []
    while stack:
        v = stack.pop()
        order.append(v)
        stack.extend(children[v])
    for v in reversed(order):
        size[v] = 1 + sum(size[c] for c in children[v])
    parent = {k: v for k, v in parent.items() if k in size}
    return parent, size, spine, major


def write_chunks(folder, decls, modules):
    """Statements, docstrings and sources, one script per source folder, loaded on demand."""
    folder.mkdir(parents=True, exist_ok=True)
    groups = defaultdict(dict)
    mod_folder = {m["module"]: folder_of(m["module"]) for m in modules}
    for i, d in enumerate(decls):
        groups[mod_folder[d["module"]]][i] = [d["sig"], d["doc"], d["src"], d["src_line"]]
    total = 0
    for name, body in groups.items():
        data = json.dumps(body, ensure_ascii=False, separators=(",", ":"))
        (folder / f"{name}.js").write_text(
            f"window.DEPGRAPH_CHUNK({json.dumps(name)}, {data});\n", encoding="utf-8")
        total += len(data)
    print(f"wrote {len(groups)} source chunks in {folder} ({total / 1e6:.1f} MB)", file=sys.stderr)


def git_head(path):
    try:
        return subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], capture_output=True,
                              text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "main"


_known_cache = {}


def _known(modules):
    key = id(modules)
    if key not in _known_cache:
        _known_cache[key] = {m["module"] for m in modules}
    return _known_cache[key]


# --------------------------------------------------------------------------------------------
# Output


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--src", default="src")
    ap.add_argument("--out", default="docs/depgraph/data.js")
    ap.add_argument("--json", default=None, help="also write plain JSON here")
    ap.add_argument("--repo", default="https://github.com/leanprover-community/riemann-hypothesis",
                    help="repository used for the source links of the viewer")
    ap.add_argument("--spine", default="riemannHypothesis,New.grh,"
                    "New.eventually_primeRemainder_le_mul_rpow,"
                    "New.eventually_primeRemainder_natCast_le,New.Data.primeRemainder_le,"
                    "New.star_inequality",
                    help="the main line of the proof, from the final theorem down")
    ap.add_argument("--major", default="New.Data.span_short_integralRamified_eq_top:New.star_inequality,"
                    "New.Data.indexLe_normalizedPoincare:New.star_inequality,"
                    "New.Data.enough_forms:New.star_inequality,"
                    "New.Data.integral_forms_long:New.star_inequality,"
                    "New.zeta_zeros_on_line:riemannHypothesis,"
                    "New.LFunction_ne_zero_of_primeRemainder_le:New.grh,"
                    "New.eventually_abs_primeRemainder_exp_le:New.eventually_primeRemainder_natCast_le,"
                    "New.TwistedLattice.covolume_add_index_nonneg:New.Data.integral_forms_long,"
                    "New.Data.seesaw_identity:New.Data.span_short_integralRamified_eq_top,"
                    "New.Data.isSpread_goodPoincare:New.Data.enough_forms",
                    help="main branches as child:parent pairs (Theorems A, B, C and their key inputs)")
    ap.add_argument("--roots", default="riemannHypothesis,LFunction_ne_zero_of_half_lt_re,"
                    "LFunction_eq_zero_re,riemannZeta_eq_zero_re,"
                    "LFunction_eq_zero_re_of_isPrimitive")
    args = ap.parse_args()

    src = Path(args.src)
    modules, decls = [], []
    for path in sorted(src.rglob("*.lean")):
        module = ".".join(path.relative_to(src).with_suffix("").parts)
        mod, ds = scan_file(path, module)
        modules.append(mod)
        decls.extend(ds)

    stats = resolve(decls, modules)

    known = {m["module"] for m in modules}
    for m in modules:
        m["imports_internal"] = [x for x in m["imports"] if x in known]
        m["imports_external"] = sorted({x.split(".")[0] for x in m["imports"] if x not in known})

    # reachability from the five theorems of Main
    roots = [i for i, d in enumerate(decls) if d["name"] in args.roots.split(",")]
    reach = set(roots)
    q = deque(roots)
    while q:
        i = q.popleft()
        for j in decls[i]["ds"] + decls[i]["dp"]:
            if j not in reach:
                reach.add(j)
                q.append(j)
    # longest-path depth from the roots is costly on a large DAG; BFS depth is enough for display
    depth = {i: 0 for i in roots}
    q = deque(roots)
    while q:
        i = q.popleft()
        for j in decls[i]["ds"] + decls[i]["dp"]:
            if j not in depth:
                depth[j] = depth[i] + 1
                q.append(j)

    tree_parent, tree_size, spine, major = proof_tree(decls, args.spine, args.major)

    used_by = defaultdict(int)
    for d in decls:
        for j in d["ds"] + d["dp"]:
            used_by[j] += 1

    mod_index = {m["module"]: k for k, m in enumerate(modules)}
    reduced = transitive_reduction([[mod_index[x] for x in m["imports_internal"]] for m in modules])
    mod_reach = {decls[i]["module"] for i in reach}
    out_modules = [{
        "n": m["module"],
        "t": m["title"],
        "l": m["lines"],
        "i": [mod_index[x] for x in m["imports_internal"]],
        "ir": reduced[k],
        "x": m["imports_external"],
        "r": m["module"] in mod_reach,
    } for k, m in enumerate(modules)]
    out_decls = [{
        "n": d["name"],
        "k": d["kind"],
        "m": mod_index[d["module"]],
        "ln": d["line"],
        "ds": d["ds"],
        "dp": d["dp"],
        "u": used_by[i],
        "r": 1 if i in reach else 0,
        "dep": depth.get(i, -1),
        **({"tp": tree_parent[i], "ts": tree_size[i]} if i in tree_parent else {}),
        **({"p": 1} if d["private"] else {}),
    } for i, d in enumerate(decls)]

    edges = sum(len(d["ds"]) + len(d["dp"]) for d in decls)
    meta = {
        "roots": roots,
        "spine": spine,
        "major": major,
        "chunks": sorted({folder_of(m["module"]) for m in modules}),
        "repo": args.repo,
        "commit": git_head(src),
        "stats": {
            "modules": len(modules),
            "declarations": len(decls),
            "edges": edges,
            "reachable": len(reach),
            "resolved_exact": stats["exact"],
            "resolved_dot": stats["dot"],
            "ambiguous_dot": stats["ambiguous"],
        },
    }
    payload = {"meta": meta, "modules": out_modules, "decls": out_decls}
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    out.write_text("window.DEPGRAPH = " + data + ";\n", encoding="utf-8")
    if args.json:
        Path(args.json).write_text(data, encoding="utf-8")
    write_chunks(out.parent / "src", decls, modules)
    print(json.dumps(meta["stats"], indent=2), file=sys.stderr)
    print(f"wrote {out} ({len(data) / 1e6:.1f} MB)", file=sys.stderr)


if __name__ == "__main__":
    main()
