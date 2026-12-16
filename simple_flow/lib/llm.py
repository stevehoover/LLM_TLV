"""LLM calls through Claude Code headless (`claude -p`), tools disabled.

Every call is logged as one JSON line in <run_dir>/calls.jsonl with the
token usage, cost and wall time that `--output-format json` reports.

Flags used (Claude Code 2.1.x, from `claude --help`):
  -p                       print mode (headless)
  --tools ""               no built-in tools: a plain text-in, text-out call
  --output-format json     single JSON result with usage and cost
  --model <alias|name>     model choice
  --system-prompt <text>   replaces the default Claude Code system prompt
  --setting-sources ""     load no user/project/local settings (no hooks,
                           no CLAUDE.md or memory files in the context)
  --strict-mcp-config      no MCP servers (none are passed)
  --disable-slash-commands no skills
  --no-session-persistence for one-shot calls; the conversion call keeps its
                           session so compile fixes can `--resume` it
  --max-budget-usd <x>     per-call spending cap
"""

import json
import os
import shutil
import subprocess
import time

CLAUDE_CMD = os.environ.get("SIMPLE_FLOW_CLAUDE", "claude")


class LLMError(RuntimeError):
    pass


def available():
    return shutil.which(CLAUDE_CMD) is not None


def call(prompt, *, system, model, run_dir, label, resume=None, persist=False,
         max_budget_usd=None, timeout=900):
    """Run one headless call. Returns (text, record).

    resume: a session id from an earlier call to continue that conversation.
    persist: keep the session on disk so a later call can resume it.
    """
    argv = [CLAUDE_CMD, "-p",
            "--tools", "",
            "--output-format", "json",
            "--model", model,
            "--system-prompt", system,
            "--setting-sources", "",
            "--strict-mcp-config",
            "--disable-slash-commands"]
    if resume:
        argv += ["--resume", resume]
    elif not persist:
        argv += ["--no-session-persistence"]
    if max_budget_usd:
        argv += ["--max-budget-usd", str(max_budget_usd)]

    t0 = time.time()
    proc = subprocess.run(argv, input=prompt, capture_output=True, text=True,
                          timeout=timeout, cwd=run_dir)
    wall = time.time() - t0

    record = {"label": label, "model_requested": model, "resume": resume,
              "wall_s": round(wall, 2), "returncode": proc.returncode,
              "prompt_chars": len(prompt)}
    data = None
    try:
        data = json.loads(proc.stdout)
    except (json.JSONDecodeError, ValueError):
        record["stdout_head"] = proc.stdout[:2000]
        record["stderr_head"] = proc.stderr[:2000]

    if data is not None:
        usage = data.get("usage") or {}
        record.update({
            "session_id": data.get("session_id"),
            "is_error": data.get("is_error"),
            "subtype": data.get("subtype"),
            "models": list((data.get("modelUsage") or {}).keys()),
            "duration_ms": data.get("duration_ms"),
            "duration_api_ms": data.get("duration_api_ms"),
            "num_turns": data.get("num_turns"),
            "total_cost_usd": data.get("total_cost_usd"),
            "input_tokens": usage.get("input_tokens"),
            "cache_creation_input_tokens": usage.get("cache_creation_input_tokens"),
            "cache_read_input_tokens": usage.get("cache_read_input_tokens"),
            "output_tokens": usage.get("output_tokens"),
        })

    with open(os.path.join(run_dir, "calls.jsonl"), "a") as f:
        f.write(json.dumps(record) + "\n")

    if data is None or proc.returncode != 0 or data.get("is_error"):
        raise LLMError(f"claude -p call '{label}' failed (rc={proc.returncode}); see calls.jsonl")
    return data.get("result") or "", record


def extract_block(text, must_start=None):
    """Return the largest fenced code block in text (or the whole text if it
    has no fence). If must_start is given, prefer blocks whose first
    non-blank line starts with it."""
    blocks = []
    lines = text.splitlines()
    inside = False
    cur = []
    for line in lines:
        if line.strip().startswith("```"):
            if inside:
                blocks.append("\n".join(cur))
                cur = []
                inside = False
            else:
                inside = True
            continue
        if inside:
            cur.append(line)
    if not blocks:
        blocks = [text]
    if must_start:
        good = [b for b in blocks if b.lstrip().startswith(must_start)]
        if good:
            blocks = good
    return max(blocks, key=len).strip("\n") + "\n"
