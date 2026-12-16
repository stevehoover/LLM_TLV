"""Step 4 failure path, part 2: hand off to the existing step-by-step router
(desktop_agent_verilog_conversion/router), which stays the fallback.

v1 writes handoff.md with the commands to run; it does not start the router.
The router needs the Docker toolchain image (see the router README).
"""

import os

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CONV = os.path.join(REPO, "desktop_agent_verilog_conversion")


def write(run_dir, top, original_sv, reason, serv_dir="<path/to/serv>"):
    mod_dir = f"{serv_dir}/tlv/{top}"
    text = f"""# Handoff to the step-by-step router: {top}

The simple flow did not reach a passing EQY result.

Reason: {reason}

Simple-flow artifacts are in this directory (converted .tlv attempts,
generated Verilog, check.eqy, EQY work dir, calls.jsonl).

To fall back to the existing router (unchanged by the simple flow):

```
{CONV}/scripts/prep.sh {mod_dir} {os.path.abspath(original_sv)} {top}
MM_SERV_DIR={serv_dir} \\
MM_PROVIDERS="deepseek:2,claude:6" \\
python3 {CONV}/router/router.py {mod_dir}
```

prep.sh refuses an existing directory; pick a fresh module dir name if
{mod_dir} already exists. The router runs fev.sh in the mm-convert Docker
image, so Docker must be up.
"""
    path = os.path.join(run_dir, "handoff.md")
    with open(path, "w") as f:
        f.write(text)
    return path
