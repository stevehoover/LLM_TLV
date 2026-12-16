"""Trust check (a): plant small bugs in the generated Verilog and require EQY
to catch each one.

Three mutation kinds, one mutant each:
  const   flip one sized literal (1'b0 <-> 1'b1; wider literals flip bit 0);
          if no literal site is usable, fall back to a stuck-at constant:
          one assignment's right-hand side becomes '0 (reported as
          kind "const", "fallback": "stuck-at-0")
  op      swap one binary operator (& <-> |, + <-> -, == <-> !=, ^ -> |, < <-> >=)
  cond    invert one condition (the condition of a ?: or of an `if (...)`)

Only the logic part of the generated file is mutated: text after SandPiper's
"Generated Code Ends" marker (or the whole file if there is none). Sites are
the right-hand sides of `assign` statements and of procedural `=`/`<=`
assignments (multi-line statements included) and `if (...)` conditions;
never text inside [...] ranges or comments. A site is picked with a seeded
RNG; a mutant that Yosys cannot elaborate is skipped and the next site is
tried. The choice never looks at EQY results, so a surviving mutant is
reported, not hidden.
"""

import os
import random
import re

LITERAL = re.compile(r"\b(\d+)'([bBhHdD])([0-9a-fA-F_]+)\b")
OP_SWAP = {"&": "|", "|": "&", "+": "-", "-": "+", "==": "!=", "!=": "==",
           "^": "|", "<": ">=", ">": "<="}
# Binary operator: preceded (after optional whitespace) by an operand end,
# followed (after optional whitespace) by an operand start.
BINOP = re.compile(r"(?<=[\w)\]}])(\s*)(==|!=|&|\||\^|\+|-|<|>)(?![&|=<>])(\s*)(?=[\w(~!{'])")
# Start of an assignment statement: `assign lhs =`, or a procedural `lhs <=` / `lhs =`
# at the start of a line or after begin/else/if(...).
STMT = re.compile(r"(?m)(?:^\s*assign\s+|^\s*|\bbegin\s+|\belse\s+|\)\s*)"
                  r"[A-Za-z_][\w.]*(?:\s*\[[^\]\n]*\])*\s*(<=|=)(?!=)")
IF = re.compile(r"\bif\s*\(")


def logic_region_start(text):
    i = text.find("Generated Code Ends")
    if i < 0:
        return 0
    j = text.find("\n", i)
    return len(text) if j < 0 else j + 1


def mask(text):
    """Copy of text with comments and [...] ranges blanked (newlines kept),
    so offsets stay aligned and those regions are never mutated."""
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
            continue
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
            continue
        c = text[i]
        if c == "[":
            depth += 1
        if depth and c != "\n":
            out[i] = " "
        if c == "]" and depth:
            depth -= 1
        i += 1
    return "".join(out)


def _cond_start(seg, q):
    """Start index of the condition of the '?' at q: scan back to an
    unmatched '(' or '{', or a ',', ':', '?' at depth 0, or the start."""
    depth = 0
    i = q - 1
    while i >= 0:
        c = seg[i]
        if c in ")}":
            depth += 1
        elif c in "({":
            if depth == 0:
                return i + 1
            depth -= 1
        elif depth == 0 and c in ",:?":
            return i + 1
        i -= 1
    return 0


def _rhs_spans(m_text, start):
    """(a, b) absolute spans of assignment right-hand sides in m_text[start:]."""
    spans = []
    for m in STMT.finditer(m_text, start):
        a = m.end()
        b = m_text.find(";", a)
        if b < 0:
            continue
        spans.append((a, b))
    return spans


def candidates(text, kind):
    """List of (start, end, replacement) absolute offsets for one kind."""
    start = logic_region_start(text)
    mt = mask(text)
    out = []
    if kind == "cond":
        for m in IF.finditer(mt, start):
            depth, i = 1, m.end()
            while i < len(mt) and depth:
                if mt[i] == "(":
                    depth += 1
                elif mt[i] == ")":
                    depth -= 1
                i += 1
            if depth == 0 and mt[m.end():i - 1].strip():
                a, b = m.end(), i - 1
                out.append((a, b, "!(" + text[a:b] + ")"))
    for a, b in _rhs_spans(mt, start):
        seg = mt[a:b]
        if kind == "const":
            for m in LITERAL.finditer(seg):
                width, base, digits = m.groups()
                d = digits.replace("_", "")
                v = int(d, {"b": 2, "h": 16, "d": 10}[base.lower()]) ^ 1
                fmt = {"b": "b", "h": "x", "d": "d"}[base.lower()]
                out.append((a + m.start(), a + m.end(), f"{width}'{base}{format(v, fmt).zfill(len(d))}"))
        elif kind == "op":
            for m in BINOP.finditer(seg):
                op = m.group(2)
                s = a + m.start(2)
                out.append((s, s + len(op), OP_SWAP[op]))
        elif kind == "cond":
            q = seg.find("?")
            while q >= 0:
                cs = _cond_start(seg, q)
                cond = seg[cs:q]
                if cond.strip():
                    s = a + cs + (len(cond) - len(cond.lstrip()))
                    e = a + q - (len(cond) - len(cond.rstrip()))
                    out.append((s, e, "!(" + text[s:e] + ")"))
                q = seg.find("?", q + 1)
    return out


def stuck_at_candidates(text):
    """(start, end, "'0") for each assignment right-hand side."""
    start = logic_region_start(text)
    mt = mask(text)
    out = []
    for a, b in _rhs_spans(mt, start):
        if text[a:b].strip() and text[a:b].strip() != "'0":
            out.append((a, b, " '0"))
    return out


def apply(text, cand):
    a, b, rep = cand
    new = text[:a] + rep + text[b:]
    line_no = text.count("\n", 0, a) + 1
    ls = text.rfind("\n", 0, a) + 1
    le = text.find("\n", a)
    le = len(text) if le < 0 else le
    before = text[ls:le]
    after = new[ls:le + len(rep) - (b - a)]
    return new, {"line": line_no, "before": before.strip(), "after": after.strip()}


def make_mutants(gen_sv, out_dir, elaborates, seed=1, kinds=("const", "op", "cond")):
    """Write one mutant per kind to out_dir. elaborates(path) -> bool must say
    whether Yosys accepts the mutant. Returns a list of dicts
    {kind, path, line, before, after, sites} or {kind, error} when no site works."""
    os.makedirs(out_dir, exist_ok=True)
    with open(gen_sv) as f:
        text = f.read()
    res = []
    for kind in kinds:
        tries = [(None, candidates(text, kind))]
        if kind == "const":
            tries.append(("stuck-at-0", stuck_at_candidates(text)))
        done, tried = None, []
        for fallback, cands in tries:
            rng = random.Random(f"{seed}:{kind}:{fallback}")
            rng.shuffle(cands)
            tried.append(len(cands))
            for c in cands[:25]:
                mtext, info = apply(text, c)
                if mtext == text:
                    continue
                path = os.path.join(out_dir, f"mutant_{kind}.sv")
                with open(path, "w") as f:
                    f.write(mtext)
                if elaborates(path):
                    done = {"kind": kind, "path": path, "sites": len(cands), **info}
                    if fallback:
                        done["fallback"] = fallback
                    break
            if done:
                break
        res.append(done or {"kind": kind, "error": f"no usable site (candidates tried per list: {tried})"})
    return res
