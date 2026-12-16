"""Reproducibility record for summary.json: tool versions and prompt hashes.

The model id each call actually used is in calls.jsonl ("models", from
claude -p's modelUsage); summary.json lists the union as "models_used".
"""

import glob
import hashlib
import os
import re
import shutil
import subprocess

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def sha256_text(text):
    return hashlib.sha256(text.encode()).hexdigest()


def _run(argv):
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
        return (p.stdout + p.stderr).strip().splitlines()[0] if (p.stdout + p.stderr).strip() else ""
    except (OSError, subprocess.TimeoutExpired) as e:
        return f"unavailable: {e}"


def sandpiper_versions(compile_log_text=""):
    """pip client version from its dist-info; server version from a compile log."""
    client = "unknown"
    hits = sorted(glob.glob(os.path.expanduser("~/Library/Python/*/lib/python/site-packages/"
                                               "sandpiper_saas-*.dist-info")))
    if hits:
        client = os.path.basename(hits[-1]).replace("sandpiper_saas-", "").replace(".dist-info", "")
    m = re.search(r"SandPiper\(TM\) (\S+)", compile_log_text or "")
    return {"client": client, "server": m.group(1) if m else "unknown"}


def _eqy_job_hash(eqy):
    if not eqy:
        return None
    p = os.path.join(os.path.dirname(eqy), "..", "share", "yosys", "python3", "eqy_job.py")
    return sha256_file(p) if os.path.exists(p) else None


def code_version():
    """Commit of the simple_flow code, a dirty flag and a hash of the code."""
    repo = os.path.dirname(HERE)
    commit = _run(["git", "-C", repo, "rev-parse", "HEAD"])
    dirty = subprocess.run(["git", "-C", repo, "status", "--porcelain", "--", HERE],
                           capture_output=True, text=True).stdout.strip()
    h = hashlib.sha256()
    for p in sorted(glob.glob(os.path.join(HERE, "**", "*.py"), recursive=True)
                    + glob.glob(os.path.join(HERE, "prompts", "*"))
                    + glob.glob(os.path.join(HERE, "templates", "*"))):
        if "/.tools/" in p or "__pycache__" in p:
            continue
        h.update(os.path.relpath(p, HERE).encode())
        h.update(open(p, "rb").read())
    return {"commit": commit, "dirty": bool(dirty), "code_sha256": h.hexdigest()}


def collect(claude_cmd, system_prompt_path=None, compile_log_text=""):
    eqy = shutil.which("eqy")
    rec = {
        "code": code_version(),
        "auth": "api_key_env" if os.environ.get("ANTHROPIC_API_KEY") else "claude_login",
        "z3": _run(["z3", "--version"]) if shutil.which("z3") else "not on PATH",
        "yices": _run(["yices-smt2", "--version"]) if shutil.which("yices-smt2") else "not on PATH",
        "claude_cli": _run([claude_cmd, "--version"]),
        "yosys": _run(["yosys", "-V"]),
        # The local EQY build prints no version and its source checkout was
        # not kept, so the commit is unknown; hash the installed files instead.
        "eqy": {"path": eqy, "commit": "unknown (built from source, checkout not kept)",
                "sha256_eqy": sha256_file(eqy) if eqy else None,
                "sha256_eqy_job": _eqy_job_hash(eqy)},
        "sby": _run(["sby", "--version"]) if shutil.which("sby") else "not on PATH",
        "sandpiper_saas": sandpiper_versions(compile_log_text),
        "prompt_sha256": {os.path.relpath(p, HERE): sha256_file(p)
                          for p in sorted(glob.glob(os.path.join(HERE, "prompts", "*"))
                                          + glob.glob(os.path.join(HERE, "templates", "*")))},
    }
    if system_prompt_path:
        rec["system_prompt_sha256"] = {os.path.abspath(system_prompt_path): sha256_file(system_prompt_path)}
    return rec
