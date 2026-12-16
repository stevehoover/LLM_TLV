"""Quality gate: is the TL-Verilog a real conversion or Verilog passed through?

EQY proves behavior, not that the logic moved into TL-Verilog. A file that
keeps its logic as Verilog `assign`s and `always` blocks inside \\SV_plus can
pass EQY while converting nothing. Counted on the .tlv file:

  pipesignal_assigns   statements in \\TLV code (outside \\SV_plus) that
                       assign a pipesignal: `$x = ...;`, `<<1$x = ...;`
  logic_pipesignals    the same, minus pure connections (`$x = *port;` or
                       `$x = $y;`, not registers) with nothing else on the right
  verilog_lines        non-blank, non-comment lines inside \\SV_plus blocks,
                       plus lines of `always` blocks in \\SV regions
  assigns              `assign` statements anywhere in the file
  verilog_statements   assigns plus nonblocking `<=` assignments inside
                       \\SV_plus blocks and `always` blocks

Rule (applied to every output, stated in RESULTS): PASS-THROUGH when
logic_pipesignals < verilog_statements (or is 0), i.e. fewer TL-Verilog
logic statements than Verilog ones. A PASS-THROUGH output is not a real
conversion and never counts as PASS.
"""

import re

PIPE_ASSIGN = re.compile(r"^\s*(?:<<\d+)?\$[A-Za-z_]\w*(?:\[[^\]]*\])?\s*=(?!=)")
CONNECTION = re.compile(r"^\s*\$[A-Za-z_]\w*(?:\[[^\]]*\])?\s*=\s*"
                        r"(?:\*[A-Za-z_]\w*|\$[A-Za-z_]\w*)(?:\[[^\]]*\])?\s*;\s*(//.*)?$")
NONBLOCKING = re.compile(r"[\w\]}]\s*<=(?!=)")
REGION = re.compile(r"^\\(TLV|SV|m5|SV_plus)\b")


def _strip_comment(line):
    return line.split("//", 1)[0]


def measure(tlv_text):
    lines = tlv_text.splitlines()
    region = None
    svplus_indent = None
    in_block_comment = False
    always_depth = None
    m = {"pipesignal_assigns": 0, "logic_pipesignals": 0, "verilog_lines": 0,
         "svplus_lines": 0, "always_lines": 0, "assigns": 0, "procedural_assigns": 0}
    for raw in lines:
        line = raw.rstrip()
        stripped = line.strip()
        if in_block_comment:
            if "*/" in stripped:
                in_block_comment = False
            continue
        if stripped.startswith("/*") and "*/" not in stripped:
            in_block_comment = True
            continue
        top = REGION.match(line)
        if top and not line.startswith(" "):
            region = top.group(1)
            svplus_indent = None
            continue
        code = _strip_comment(line)
        if not code.strip():
            continue
        m["assigns"] += len(re.findall(r"\bassign\b", code))
        indent = len(line) - len(line.lstrip(" "))
        if region == "TLV":
            if svplus_indent is not None and indent <= svplus_indent:
                svplus_indent = None
            if svplus_indent is not None:
                m["svplus_lines"] += 1
                m["procedural_assigns"] += len(NONBLOCKING.findall(code))
                continue
            if stripped.startswith("\\SV_plus"):
                svplus_indent = indent
                continue
            if PIPE_ASSIGN.match(code):
                m["pipesignal_assigns"] += 1
                if not CONNECTION.match(line):
                    m["logic_pipesignals"] += 1
        elif region == "SV":
            if always_depth is None and re.search(r"\balways(_ff|_comb|_latch)?\b", code):
                always_depth = 0
            if always_depth is not None:
                m["always_lines"] += 1
                m["procedural_assigns"] += len(NONBLOCKING.findall(code))
                always_depth += len(re.findall(r"\bbegin\b", code)) - len(re.findall(r"\bend\b", code))
                if always_depth <= 0 and (";" in code or re.search(r"\bend\b", code)):
                    always_depth = None
    m["verilog_lines"] = m["svplus_lines"] + m["always_lines"]
    m["verilog_statements"] = m["assigns"] + m["procedural_assigns"]
    m["passthrough"] = m["logic_pipesignals"] < m["verilog_statements"] or m["logic_pipesignals"] == 0
    return m
