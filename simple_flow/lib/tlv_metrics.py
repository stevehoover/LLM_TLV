"""TL-Verilog-ness metrics: how much of a conversion's logic is TL-Verilog
pipesignal assignments versus Verilog left in \\SV / \\SV_plus, and how much
of the original's logic was copied unchanged.

Copied from the quality audit script (dec16/audit/quality_work/
tlv_quality.py: parsing, analyze() and verbatim_share()), unchanged, so the
flow's gate and the audit compute the same numbers. Regex-based; checked by
hand on about 10 files.
"""
import re

# ---------------------------------------------------------------- parsing

def strip_comments(lines):
    """Return list of (code_without_comments, had_comment) per line."""
    out = []
    in_block = False
    for ln in lines:
        code = ""
        i = 0
        had = False
        while i < len(ln):
            if in_block:
                j = ln.find("*/", i)
                had = True
                if j < 0:
                    i = len(ln)
                else:
                    in_block = False
                    i = j + 2
                continue
            if ln.startswith("//", i):
                had = True
                break
            if ln.startswith("/*", i):
                in_block = True
                had = True
                i += 2
                continue
            if ln[i] == '"':
                j = ln.find('"', i + 1)
                j = len(ln) if j < 0 else j + 1
                code += ln[i:j]
                i = j
                continue
            code += ln[i]
            i += 1
        out.append((code, had))
    return out


def classify_lines(text):
    """Classify every line: m5, sv_pre, sv_header, sv_body, svplus, tlv, tlv_struct, blank.

    Returns list of dicts with keys: raw, code, cls.
    """
    raw = text.split("\n")
    stripped = strip_comments(raw)
    res = []
    region = "sv"          # plain Verilog file starts in SV context
    svplus_indent = None
    header_state = 0       # 0 before module, 1 inside header, 2 after header
    depth = 0
    for ln, (code, _) in zip(raw, stripped):
        s = ln.strip()
        indent = len(ln) - len(ln.lstrip(" \t"))
        cls = None
        if re.match(r"^\\m5_TLV_version", s):
            cls = "m5"
        elif re.match(r"^\\m5\b", ln):
            region, svplus_indent, cls = "m5", None, "m5"
        elif re.match(r"^\s*\\TLV\b", ln):
            region, svplus_indent, cls = "tlv", None, "tlv_struct"
        elif re.match(r"^\s*\\SV(?!_)\b", ln):
            region, svplus_indent, cls = "sv", None, "sv_pre"
        elif region == "tlv" and re.match(r"^\s*\\SV_plus\b", ln):
            svplus_indent, cls = indent, "tlv_struct"
        if cls is None:
            if region == "m5":
                cls = "m5"
            elif region == "tlv":
                if svplus_indent is not None:
                    if s == "" or indent > svplus_indent:
                        cls = "svplus"
                    else:
                        svplus_indent = None
                if cls is None:
                    c = code.strip()
                    if re.match(r"^(\||@-?\d|/[A-Za-z_]|\?\$|\\|m5\+|m5_)", c) and "=" not in c:
                        cls = "tlv_struct"
                    else:
                        cls = "tlv"
            else:  # sv
                c = code.strip()
                if header_state == 0 and re.match(r"^module\b", c):
                    header_state = 1
                if header_state == 1:
                    cls = "sv_header"
                    for ch in c:
                        if ch == "(":
                            depth += 1
                        elif ch == ")":
                            depth -= 1
                    if depth == 0 and c.endswith(";"):
                        header_state = 2
                elif header_state == 0:
                    cls = "sv_pre"
                else:
                    cls = "sv_body"
                if re.match(r"^endmodule\b", c) or c.startswith("`default_nettype"):
                    cls = "sv_pre"
        if code.strip() == "":
            cls_eff = "blank"
        else:
            cls_eff = cls
        res.append({"raw": ln, "code": code, "cls": cls_eff, "region_cls": cls})
    return res


def balanced_prefix(s, start):
    """Return index after the balanced paren group beginning at s[start]=='('."""
    d = 0
    for i in range(start, len(s)):
        if s[i] == "(":
            d += 1
        elif s[i] == ")":
            d -= 1
            if d == 0:
                return i + 1
    return len(s)


CTRL_KW = re.compile(r"^(always_ff|always_comb|always_latch|always|initial|begin|end\w*|else|generate|default\s*:|unique|priority)\b\s*(:\s*\w+)?\s*")


def strip_control(s):
    """Strip leading control keywords from a statement so the assignment shows."""
    s = s.strip()
    changed = True
    while changed and s:
        changed = False
        m = CTRL_KW.match(s)
        if m:
            s = s[m.end():].lstrip()
            changed = True
            continue
        if s.startswith("@"):
            k = s.find("(")
            if k >= 0 and s[1:k].strip() == "":
                s = s[balanced_prefix(s, k):].lstrip()
            else:
                s = re.sub(r"^@\s*\*", "", s).lstrip()
            changed = True
            continue
        m = re.match(r"^(if|for|case|casez|casex|while)\s*\(", s)
        if m:
            s = s[balanced_prefix(s, m.end() - 1):].lstrip()
            changed = True
            continue
        m = re.match(r"^[\w'\.]+(\s*,\s*[\w'\.]+)*\s*:(?!:)\s*", s)
        if m and not re.match(r"^\w+\s*:\s*\w+\s*\(", s):  # case label
            s = s[m.end():].lstrip()
            changed = True
            continue
    return s


LHS = re.compile(r"^(?P<lhs>\{[^}]*\}|(?:<<\d+|>>\d+)?(?:\*|\$\$|\$)?[A-Za-z_][\w]*(?:\s*\[[^\]]*\])*(?:\.\w+)*(?:\s*\[[^\]]*\])*)\s*(?P<op><=|=)(?!=)")
DECL = re.compile(r"^(wire|reg|logic|integer|bit|genvar|localparam|parameter|typedef|var)\b")


def statements(lines):
    """Split classified lines into statements; yields (cls, text)."""
    buf, bcls = "", None
    for d in lines:
        cls = d["cls"]
        if cls in ("blank",):
            continue
        if cls in ("tlv_struct", "m5"):
            if buf.strip():
                yield bcls, buf.strip()
            buf, bcls = "", None
            yield cls, d["code"].strip()
            continue
        code = d["code"]
        if bcls is None:
            bcls = cls
        elif bcls != cls and buf.strip() == "":
            bcls = cls
        parts = code.split(";")
        for k, p in enumerate(parts):
            buf += " " + p
            if k < len(parts) - 1:
                yield bcls, buf.strip()
                buf, bcls = "", cls
    if buf.strip():
        yield bcls, buf.strip()


PIPE_NAME_OK = re.compile(r"^[a-z]{2}[a-z0-9]*(_[a-z]+[0-9]*)*$")
EXEMPT_LHS = {"clk", "reset", "resetn", "rst"}


def lhs_base(lhs):
    l = re.sub(r"^(<<\d+|>>\d+)", "", lhs)
    l = l.lstrip("*$")
    m = re.match(r"[A-Za-z_]\w*", l)
    return m.group(0) if m else l


def analyze(text):
    L = classify_lines(text)
    m = {}
    code_by = {}
    for d in L:
        code_by.setdefault(d["cls"], []).append(d["code"])
    body_classes = ("sv_body", "svplus", "tlv", "tlv_struct")
    m["body_code_lines"] = sum(len(code_by.get(c, [])) for c in body_classes)
    m["svplus_code_lines"] = len(code_by.get("svplus", []))
    m["sv_body_code_lines"] = len(code_by.get("sv_body", []))
    m["tlv_code_lines"] = len(code_by.get("tlv", [])) + len(code_by.get("tlv_struct", []))
    ver = m["svplus_code_lines"] + m["sv_body_code_lines"]
    m["verilog_line_share"] = round(ver / m["body_code_lines"], 3) if m["body_code_lines"] else 0.0

    tlv_logic = in_conn = out_conn = sv_logic = svplus_pipe_assign = 0
    star_refs_logic = 0
    sv_assign_lhs = {}
    split_bases = {}
    decl_internal = 0
    instances = 0
    for cls, st in statements(L):
        if cls in ("tlv_struct", "m5"):
            continue
        s = strip_control(st)
        if not s:
            continue
        if cls == "tlv":
            mm = LHS.match(s)
            if not mm:
                continue
            lhs, rhs = mm.group("lhs"), s[mm.end():].strip()
            if lhs.startswith("*"):
                out_conn += 1
            elif re.match(r"^\*[A-Za-z_]\w*(\[[^\]]*\])?$", rhs):
                in_conn += 1
            else:
                tlv_logic += 1
                star_refs_logic += len(re.findall(r"(?<![\w\)\]])\*[A-Za-z_]\w*", rhs))
        elif cls in ("sv_body", "svplus"):
            dm = DECL.match(s)
            if dm:
                kw = dm.group(1)
                if kw in ("wire", "reg", "logic", "bit", "var"):
                    names = re.sub(r"\[[^\]]*\]", " ", s[dm.end():].split("=")[0])
                    names = [n for n in re.findall(r"[A-Za-z_]\w*", names)
                             if n not in ("signed", "unsigned", "wire", "reg", "logic")]
                    names = [n for n in names if n not in EXEMPT_LHS]
                    decl_internal += len(names)
                    if "=" in s and names:
                        sv_logic += 1
                continue
            if re.match(r"^[A-Za-z_]\w*\s*(#\s*\(|[A-Za-z_]\w*\s*\()", s) and not re.match(r"^(assign|if|for|case)\b", s):
                instances += 1
                continue
            s2 = re.sub(r"^assign\s+", "", s)
            mm = LHS.match(s2)
            if not mm:
                continue
            lhs = mm.group("lhs")
            base = lhs_base(lhs)
            if base in EXEMPT_LHS:
                continue
            sv_logic += 1
            if "$" in lhs:
                svplus_pipe_assign += 1
            sv_assign_lhs[base] = sv_assign_lhs.get(base, 0) + 1
            if "[" in lhs and not lhs.startswith("{"):
                split_bases.setdefault(base, set()).add(re.sub(r"\s", "", lhs))
    m["tlv_logic_assigns"] = tlv_logic
    m["tlv_in_conn"] = in_conn
    m["tlv_out_conn"] = out_conn
    m["sv_logic_stmts"] = sv_logic
    m["svplus_pipesig_assigns"] = svplus_pipe_assign
    tot = tlv_logic + sv_logic
    m["tlv_share"] = round(tlv_logic / tot, 3) if tot else 0.0
    m["star_refs_in_tlv_logic"] = star_refs_logic
    m["verilog_internal_decls"] = decl_internal
    m["sv_multi_assigned_signals"] = sum(1 for v in sv_assign_lhs.values() if v > 1)
    m["sv_split_assigned_vectors"] = sum(1 for v in split_bases.values() if len(v) > 1)
    m["instances"] = instances

    ver_code = "\n".join(code_by.get("sv_body", []) + code_by.get("svplus", []))
    all_code = "\n".join(d["code"] for d in L)
    tlv_code = "\n".join(code_by.get("tlv", []) + code_by.get("tlv_struct", []))
    m["assign_kw"] = len(re.findall(r"\bassign\b", ver_code))
    m["always_blocks"] = len(re.findall(r"\balways(_ff|_comb|_latch)?\b", ver_code))
    m["always_comb"] = len(re.findall(r"\balways_comb\b|\balways\s*@\s*\(\s*\*\s*\)|\balways\s*@\s*\*", ver_code))
    m["proc_if_case"] = len(re.findall(r"\b(if|case|casez|casex)\s*\(", ver_code))
    m["generate_constructs"] = len(re.findall(r"\bgenerate\b|\bgenvar\b|\bbegin\s*:\s*\w+", ver_code)) + len(re.findall(r"`if(n)?def\b", all_code))
    m["for_loops"] = len(re.findall(r"\bfor\s*\(", ver_code))
    m["next_state_lt"] = len(re.findall(r"<<\d+\$", all_code))
    m["ahead_gt"] = len(re.findall(r">>\d+\$", all_code))
    m["pipelines"] = len(set(re.findall(r"(?<![\w\)\]\s])\|([a-z]\w*)", tlv_code)) | set(re.findall(r"^\s*\|([a-z]\w*)", tlv_code, re.M)))
    m["stages"] = len(set(re.findall(r"^\s*@(-?\d+)", tlv_code, re.M)))
    m["scopes"] = len(set(re.findall(r"^\s*/([a-z]\w*)", tlv_code, re.M)))
    m["reset_pipesig"] = int(bool(re.search(r"\$reset\b", all_code)))
    m["when_conds"] = len(re.findall(r"\?\$\w+", tlv_code))
    m["tlv_macro_defs"] = len(re.findall(r"^\\TLV\s+\w+\s*\(", text, re.M))
    m["macro_insts"] = len(re.findall(r"m5\+\w+", all_code))
    m5calls = re.findall(r"\bm5_(\w+)", all_code)
    m["m5_calls"] = len([c for c in m5calls if c != "TLV_version"])
    m["m5_if_blocks"] = len([c for c in m5calls if c.startswith("if")])
    m["m5_repeat_macros"] = len([c for c in m5calls if re.match(r"(macro|repeat|for|foreach|fn|loop)\b", c)])
    names = set(re.findall(r"\$\$?([A-Za-z_]\w*)", "\n".join(code_by.get("tlv", []) + code_by.get("svplus", []))))
    names -= {"clog2", "signed", "unsigned", "display", "bits"}
    m["pipesig_names"] = len(names)
    m["illegal_pipesig_names"] = len([n for n in names if not PIPE_NAME_OK.match(n)])
    body_raw = [d["raw"] for d in L if d["region_cls"] not in ("sv_header",)]
    m["tabs_outside_header"] = sum(r.count("\t") for r in body_raw)
    m["has_tlv_header"] = int(text.startswith("\\m5_TLV_version") and "use(m5-1.0)" in text)
    m["converted_note"] = int(bool(re.search(r"[Cc]onverted (to TL-Verilog|by)", text)))
    m["clk_wire"] = int(bool(re.search(r"\b(wire\s+clk\b|assign\s+clk\b)", all_code)))
    m["reset_internal"] = int(bool(re.search(r"\$reset\b|\bwire\s+reset\b|\bassign\s+reset\b", all_code)))
    return m, L


def comment_chars(text):
    """Non-whitespace characters inside comments (outside the module header)."""
    n = 0
    for d in classify_lines(text):
        if d["region_cls"] == "sv_header":
            continue
        n += len(re.sub(r"\s", "", d["raw"])) - len(re.sub(r"\s", "", d["code"]))
    return n


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def verbatim_share(orig_text, cand_text):
    """Share of the original's body logic lines that appear unchanged in the candidate."""
    OL = classify_lines(orig_text)
    CL = classify_lines(cand_text)
    cand = set(norm(d["code"]) for d in CL if d["cls"] not in ("blank",))
    pool = [norm(d["code"]) for d in OL if d["cls"] == "sv_body"]
    pool = [p for p in pool if len(p) >= 12 and not re.match(r"^(end|begin|else)\b\W*$", p)]
    if not pool:
        return 0.0, 0
    hit = sum(1 for p in pool if p in cand)
    return round(hit / len(pool), 3), len(pool)
