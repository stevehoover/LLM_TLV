"""Step 2: compile TL-Verilog with SandPiper-SaaS, then elaborate the
generated Verilog with Yosys so Verilog-level errors also go back to the
conversion call.

SandPiper-SaaS asks the user to accept the Makerchip Terms of Service on its
first run and records acceptance in ~/.makerchip_accepted. This flow never
answers that prompt: it checks for the file first and stops with the command
the user must run. stdin is /dev/null, so the prompt can never be answered by
accident either.
"""

import difflib
import glob
import os
import re
import shutil
import subprocess
from pathlib import Path

TOS_FILE = Path.home() / ".makerchip_accepted"
SANDPIPER_ARGS = ["--inlineGen", "--noline", "--iArgs"]


class TermsNotAccepted(RuntimeError):
    pass


def find_sandpiper():
    exe = os.environ.get("SANDPIPER_SAAS") or shutil.which("sandpiper-saas")
    if exe:
        return exe
    # pip --user installs on macOS land here and are often not on PATH.
    hits = sorted(glob.glob(str(Path.home() / "Library/Python/*/bin/sandpiper-saas")))
    hits += sorted(glob.glob(str(Path.home() / ".local/bin/sandpiper-saas")))
    return hits[-1] if hits else None


def tos_accept_command():
    exe = find_sandpiper() or "sandpiper-saas"
    return f"{exe} --help   (read https://makerchip.com/terms/ and answer y)"


def check_tos():
    if not TOS_FILE.exists():
        raise TermsNotAccepted(
            "SandPiper-SaaS Terms of Service have not been accepted on this machine "
            f"({TOS_FILE} is missing). The flow will not accept them for you. Run once, "
            f"interactively: {tos_accept_command()}")


M5DEF = re.compile(r"[A-Za-z_][A-Za-z0-9_]*=[A-Za-z0-9_]*")


def parse_m5_args(text):
    """'--m5def cond_w_1=1 --m5def cond_shared=0' -> argv list. Only --m5def
    NAME=VALUE pairs are accepted (the shape of the old flow's config.json
    M5_configs values); anything else is refused."""
    words, argv = text.split(), []
    if len(words) % 2:
        raise ValueError(f"bad M5 arguments {text!r} (want --m5def NAME=VALUE ...)")
    for flag, val in zip(words[::2], words[1::2]):
        if flag != "--m5def" or not M5DEF.fullmatch(val):
            raise ValueError(f"bad M5 arguments {text!r} (want --m5def NAME=VALUE ...)")
        argv += [flag, val]
    return argv


def compile_tlv(tlv_path, out_sv, top, workdir, timeout=180, reference_sv=None, m5_args=()):
    """Return (ok, log_text). ok means SandPiper exited 0, wrote out_sv, and
    Yosys elaborated it with `top` as the top module (see elaborate()).
    m5_args: argv from parse_m5_args, appended to the SandPiper command."""
    check_tos()
    exe = find_sandpiper()
    if not exe:
        return False, "sandpiper-saas not found (set SANDPIPER_SAAS or put it on PATH)"
    os.makedirs(workdir, exist_ok=True)
    if os.path.exists(out_sv):
        os.remove(out_sv)
    argv = [exe, "-i", os.path.abspath(tlv_path), "-o", os.path.basename(out_sv),
            "--outdir", os.path.abspath(os.path.dirname(out_sv))] + list(m5_args) + SANDPIPER_ARGS
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout,
                           cwd=workdir, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return False, f"SandPiper timed out after {timeout}s"
    log = f"$ {' '.join(argv)}\n[exit {p.returncode}]\n{p.stdout}\n{p.stderr}"
    if p.returncode != 0 or not os.path.exists(out_sv) or os.path.getsize(out_sv) == 0:
        return False, log

    ok, ylog = elaborate(out_sv, top, workdir, reference_sv=reference_sv)
    return ok, log + "\n--- yosys elaboration of the generated Verilog ---\n" + ylog


# Yosys warnings on the generated Verilog that are always conversion bugs:
# an identifier used without a declaration (e.g. SandPiper's implicit `clk`
# when the original clock port has another name) and a wire read with no
# driver. Undriven wires that the original Verilog also has are ignored.
_IMPLICIT = re.compile(r"Identifier `\\?([^']+)' is implicitly declared")
_UNDRIVEN = re.compile(r"Wire \S+?\.\\?(\S+) is used but has no driver")


def _yosys_check(sv_path, top, workdir, defines=()):
    dflags = " ".join(f"-D{d}" for d in defines)
    script = (f"read_verilog -sv -formal {dflags} {os.path.abspath(sv_path)}; "
              f"hierarchy -top {top} -check; proc; check")
    return subprocess.run([shutil.which("yosys"), "-q", "-p", script], capture_output=True,
                          text=True, cwd=workdir, stdin=subprocess.DEVNULL, timeout=120)


def elaborate(sv_path, top, workdir, defines=(), reference_sv=None):
    """Yosys must read and elaborate sv_path with no implicitly declared
    identifiers and no undriven wires that reference_sv (the original) lacks."""
    if not shutil.which("yosys"):
        return False, "yosys not found on PATH"
    p = _yosys_check(sv_path, top, workdir, defines)
    text = f"[yosys exit {p.returncode}]\n{p.stdout}\n{p.stderr}"
    if p.returncode != 0:
        return False, text
    out = p.stdout + p.stderr
    problems = []
    for n in sorted(set(_IMPLICIT.findall(out))):
        msg = f"lint: identifier `{n}` is used but never declared in the generated Verilog"
        if n == "clk":
            msg += (" (SandPiper clocks every `<<1` register with a signal named `clk`; if the"
                    " clock port has another name, declare `wire clk = <clock port>;` in the"
                    " \\SV region after the module header)")
        problems.append(msg)
    undriven = set(_UNDRIVEN.findall(out))
    if undriven and reference_sv:
        r = _yosys_check(reference_sv, top, workdir, defines)
        undriven -= set(_UNDRIVEN.findall(r.stdout + r.stderr))
    problems += [f"lint: wire `{n}` is read but has no driver in the generated Verilog"
                 for n in sorted(undriven)]
    if problems:
        return False, text + "\n" + "\n".join(problems) + "\n"
    return True, text


_YOSYS_ERR = re.compile(r"^(\S+?\.s?v):(\d+): ERROR: (.*)$", re.M)
_YOSYS_WARN_LINE = re.compile(r"^(\S+?\.s?v):(\d+): Warning: (.*)$", re.M)


def _norm(s):
    return " ".join(s.replace("*", " * ").split())


def _best_tlv_line(gen_line, tlv_lines):
    """1-based TLV line most similar to a generated Verilog line, or None.
    SandPiper rewrites `$sig` to DEFAULT_sig_a0 and drops `*` from `*sig`,
    so compare with those rewrites undone on the generated side."""
    g = re.sub(r"\b[A-Z0-9_]+?_([A-Za-z0-9_]+?)_(?:a|n)\d+\b", r"$\1", gen_line)
    g = re.sub(r"^\s*assign\s+", "", g)
    g = " ".join(g.split())
    if len(g) < 4:
        return None, 0.0
    best, score = None, 0.0
    for i, t in enumerate(tlv_lines, 1):
        tt = " ".join(t.replace("<<1", "").split())
        if not tt:
            continue
        r = difflib.SequenceMatcher(None, g, tt).ratio()
        if r > score:
            best, score = i, r
    return (best, score) if score >= 0.5 else (None, score)


def _star_hint(tlv_line, gen_line):
    """`2*W` in TLV is read as a Verilog-signal reference `*W` and comes out
    as `2W`. Detect a `*` followed by an identifier in the TLV line whose
    generated counterpart lost the `*`."""
    hits = []
    for m in re.finditer(r"([0-9A-Za-z_)\]])\*([A-Za-z_]\w*)", tlv_line):
        if (m.group(1) + m.group(2)) in gen_line.replace(" ", ""):
            hits.append(m.group(0))
    if not hits:
        return ""
    return ("Cause: in TL-Verilog, `*name` is a reference to a Verilog signal, so SandPiper "
            f"strips the `*` in {', '.join('`' + h + '`' for h in hits)} and emits "
            f"{', '.join('`' + h.replace('*', '') + '`' for h in hits)}. Write multiplication "
            "with spaces around the operator (`2 * W`), here and everywhere else in the file.")


def locate_errors(log, gen_sv, tlv_path, max_errors=6):
    """For each Yosys error/lint line about the generated Verilog, show the
    offending generated line and the TL-Verilog line it most likely came
    from, so the fix request can point at TLV source. Returns '' if none."""
    try:
        gen = open(gen_sv).read().splitlines()
        tlv = open(tlv_path).read().splitlines()
    except OSError:
        return ""
    gen_base = os.path.basename(gen_sv)
    out = []
    seen = set()
    items = [(int(n), msg, "ERROR") for f, n, msg in _YOSYS_ERR.findall(log)
             if os.path.basename(f) == gen_base]
    items += [(int(n), msg, "lint") for f, n, msg in _YOSYS_WARN_LINE.findall(log)
              if os.path.basename(f) == gen_base and "implicitly declared" in msg]
    for n, msg, kind in items:
        if n in seen or not (1 <= n <= len(gen)):
            continue
        seen.add(n)
        gl = gen[n - 1]
        tn, score = _best_tlv_line(gl, tlv)
        block = [f"Yosys {kind} at generated Verilog line {n}: {msg}",
                 f"  generated line {n}: {gl.strip()}"]
        if tn:
            block.append(f"  most likely TL-Verilog source, line {tn} of your file: {tlv[tn - 1].strip()}")
            hint = _star_hint(tlv[tn - 1], gl)
            if hint:
                block.append("  " + hint)
        else:
            block.append("  (no similar TL-Verilog line found; this line was generated by SandPiper)")
        out.append("\n".join(block))
        if len(out) >= max_errors:
            break
    return "\n\n".join(out)
