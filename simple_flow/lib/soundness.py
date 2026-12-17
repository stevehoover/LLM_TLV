"""Structural checks that EQY cannot do; both are PASS requirements.

clock_check: EQY's sby strategy maps every flop to one global clock
(formalff -clk2ff), so the proof is the same whatever 1-bit net clocks a
flop: a gate with `wire clk = <some data input>;` passes EQY. This lists
the (clock net, polarity) of every flop, latch and memory write port on
both sides after flatten / proc -ifx / opt_clean (so a `wire clk = i_clk;`
alias collapses onto the port) and fails if the gate uses a pair gold does
not, or if exactly one side has flops. Copied from the soundness audit
(dec16/audit/soundness_work/clockcheck.py), made callable.

directive_check: the proof reads both sides with `read_verilog -formal`
(FORMAL defined, SYNTHESIS not), and SandPiper copies preprocessor
directives from the .tlv into its output, so a gate can branch on `ifdef
FORMAL` and pass EQY while synthesis sees other logic. Reject `ifdef,
`ifndef, `elsif, `define and `include in converted.tlv, and in the
generated Verilog outside SandPiper's own header block.
"""

import json
import os
import re
import subprocess
import tempfile

FF_CLK = {"$dff": "CLK", "$dffe": "CLK", "$adff": "CLK", "$adffe": "CLK", "$sdff": "CLK",
          "$sdffe": "CLK", "$sdffce": "CLK", "$dffsr": "CLK", "$dffsre": "CLK", "$aldff": "CLK",
          "$aldffe": "CLK", "$dlatch": "EN", "$adlatch": "EN", "$mem_v2": "WR_CLK"}


def clocks(path, top, defines=(), params=(), renames=()):
    """renames: gold port renames, applied as in the EQY file (eqy_check)."""
    from .eqy_check import read_script
    with tempfile.TemporaryDirectory() as d:
        j = os.path.join(d, "n.json")
        p = subprocess.run(["yosys", "-q", "-p",
                            read_script(path, top, defines, params, "main", renames)
                            + f"hierarchy -top {top} -check; flatten; proc -ifx; opt_clean; write_json {j}"],
                           capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=120)
        if p.returncode != 0:
            raise RuntimeError(f"yosys could not read {path}: {p.stderr[-1500:]}")
        mod = json.load(open(j))["modules"][top]
    port_of = {}
    # inputs last so an input name wins when an output is wired to the same bit
    for pname, pt in sorted(mod["ports"].items(), key=lambda kv: kv[1]["direction"] == "input"):
        for i, b in enumerate(pt["bits"]):
            port_of[b] = pname if len(pt["bits"]) == 1 else f"{pname}[{i}]"
    net_of = {}
    for nname, n in mod["netnames"].items():
        for b in n["bits"]:
            if not nname.startswith("$"):
                net_of.setdefault(b, nname)
    out = set()
    for c in mod["cells"].values():
        pin = FF_CLK.get(c["type"])
        if not pin:
            continue
        pol = c["parameters"].get("CLK_POLARITY", c["parameters"].get("EN_POLARITY", "1"))
        for b in c["connections"][pin]:
            name = port_of.get(b) or ("const" if isinstance(b, str) else "internal:" + net_of.get(b, str(b)))
            out.add((c["type"].lstrip("$"), name, str(pol)[-1]))
    return out


def clock_check(gold, gate, top, defines=(), params=(), renames=()):
    try:
        g, t = clocks(gold, top, defines, params, renames), clocks(gate, top, defines, params)
    except RuntimeError as e:
        return {"pass": False, "error": str(e)}
    gk, tk = {(n, p) for _, n, p in g}, {(n, p) for _, n, p in t}
    ok = tk <= gk and bool(gk) == bool(tk)
    return {"pass": ok, "gold_clocks": sorted(gk), "gate_clocks": sorted(tk),
            "gate_only": sorted(tk - gk)}


DIRECTIVE = re.compile(r"`(ifdef|ifndef|elsif|define|include)\b")


def _strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def sandpiper_header_span(lines):
    """(start, end) line indexes of SandPiper's header block: from the
    "Generated Code Inlined Here" marker to the "Signals declared
    top-level" comment (or to "Generated Code Ends" if that is missing)."""
    start = next((i for i, l in enumerate(lines) if "Generated Code Inlined Here" in l), None)
    if start is None:
        return None
    end = next((i for i in range(start, len(lines)) if "Signals declared top-level" in lines[i]
                or "Generated Code Ends" in lines[i]), len(lines))
    return start, end


def directive_check(tlv_text, gen_text):
    found = []
    for i, l in enumerate(_strip_comments(tlv_text).split("\n"), 1):
        for m in DIRECTIVE.finditer(l):
            found.append(f"converted.tlv:{i}: `{m.group(1)}")
    raw = gen_text.split("\n")
    span = sandpiper_header_span(raw)
    for i, l in enumerate(_strip_comments(gen_text).split("\n")):
        if span and span[0] <= i < span[1]:
            continue
        for m in DIRECTIVE.finditer(l):
            found.append(f"generated.sv:{i + 1}: `{m.group(1)}")
    return {"pass": not found, "directives": found}
