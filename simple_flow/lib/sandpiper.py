"""Step 2: compile TL-Verilog with SandPiper-SaaS, then elaborate the
generated Verilog with Yosys so Verilog-level errors also go back to the
conversion call.

SandPiper-SaaS asks the user to accept the Makerchip Terms of Service on its
first run and records acceptance in ~/.makerchip_accepted. This flow never
answers that prompt: it checks for the file first and stops with the command
the user must run. stdin is /dev/null, so the prompt can never be answered by
accident either.
"""

import glob
import os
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


def compile_tlv(tlv_path, out_sv, top, workdir, timeout=180):
    """Return (ok, log_text). ok means SandPiper exited 0, wrote out_sv, and
    Yosys elaborated it with `top` as the top module."""
    check_tos()
    exe = find_sandpiper()
    if not exe:
        return False, "sandpiper-saas not found (set SANDPIPER_SAAS or put it on PATH)"
    os.makedirs(workdir, exist_ok=True)
    if os.path.exists(out_sv):
        os.remove(out_sv)
    argv = [exe, "-i", os.path.abspath(tlv_path), "-o", os.path.basename(out_sv),
            "--outdir", os.path.abspath(os.path.dirname(out_sv))] + SANDPIPER_ARGS
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout,
                           cwd=workdir, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return False, f"SandPiper timed out after {timeout}s"
    log = f"$ {' '.join(argv)}\n[exit {p.returncode}]\n{p.stdout}\n{p.stderr}"
    if p.returncode != 0 or not os.path.exists(out_sv) or os.path.getsize(out_sv) == 0:
        return False, log

    ok, ylog = elaborate(out_sv, top, workdir)
    return ok, log + "\n--- yosys elaboration of the generated Verilog ---\n" + ylog


def elaborate(sv_path, top, workdir, defines=()):
    yosys = shutil.which("yosys")
    if not yosys:
        return False, "yosys not found on PATH"
    dflags = " ".join(f"-D{d}" for d in defines)
    script = f"read_verilog -sv -formal {dflags} {os.path.abspath(sv_path)}; hierarchy -top {top} -check; proc"
    p = subprocess.run([yosys, "-q", "-p", script], capture_output=True, text=True,
                       cwd=workdir, stdin=subprocess.DEVNULL, timeout=120)
    return p.returncode == 0, f"[yosys exit {p.returncode}]\n{p.stdout}\n{p.stderr}"
