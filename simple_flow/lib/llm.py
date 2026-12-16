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

import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

CLAUDE_CMD = os.environ.get("SIMPLE_FLOW_CLAUDE", "claude")
# One headless claude call at a time on this machine, across all flow
# processes: parallel `claude -p` runs can race the login refresh and fail.
# Every call takes an exclusive flock first.
LOCK_FILE = os.environ.get("SIMPLE_FLOW_CLAUDE_LOCK",
                           os.path.join(os.path.expanduser("~"), ".cache", "simple_flow_claude.lock"))


class _ClaudeLock:
    def __enter__(self):
        os.makedirs(os.path.dirname(LOCK_FILE), exist_ok=True)
        self.f = open(LOCK_FILE, "a")
        t0 = time.time()
        fcntl.flock(self.f, fcntl.LOCK_EX)
        self.waited = round(time.time() - t0, 2)
        return self

    def __exit__(self, *exc):
        fcntl.flock(self.f, fcntl.LOCK_UN)
        self.f.close()


class LLMError(RuntimeError):
    pass


def available():
    return shutil.which(CLAUDE_CMD) is not None


def call(prompt, *, system, model, run_dir, label, resume=None, persist=False,
         max_budget_usd=None, timeout=900, tools="", allowed_tools=None, cwd=None,
         system_file=None, transcript=None):
    """Run one headless call. Returns (text, record).

    resume: a session id from an earlier call to continue that conversation.
    persist: keep the session on disk so a later call can resume it.
    tools: built-in tools to enable ("" = none, the default). With tools,
      allowed_tools lists the permission rules that are pre-approved; the
      call runs in --permission-mode dontAsk, so anything else is denied.
    cwd: working directory of the call (default run_dir). calls.jsonl is
      always written to run_dir.
    system_file: read the system prompt from this file instead (used for
      long system prompts).
    transcript: if set, run with --output-format stream-json --verbose and
      save every event (tool calls and results included) to this path.
    """
    argv = [CLAUDE_CMD, "-p",
            "--tools", tools,
            "--output-format", "stream-json" if transcript else "json",
            "--model", model,
            "--setting-sources", "",
            "--strict-mcp-config",
            "--disable-slash-commands"]
    if transcript:
        argv += ["--verbose"]
    if system_file:
        argv += ["--system-prompt-file", system_file]
    else:
        argv += ["--system-prompt", system]
    if tools:
        argv += ["--permission-mode", "dontAsk"]
        if allowed_tools:
            argv += ["--allowedTools", *allowed_tools]
    if resume:
        argv += ["--resume", resume]
    elif not persist:
        argv += ["--no-session-persistence"]
    if max_budget_usd:
        argv += ["--max-budget-usd", str(max_budget_usd)]

    lock = _ClaudeLock()
    lock.__enter__()
    t0 = time.time()
    try:
        proc = subprocess.run(argv, input=prompt, capture_output=True, text=True,
                              timeout=timeout, cwd=cwd or run_dir)
    except subprocess.TimeoutExpired:
        lock.__exit__()
        with open(os.path.join(run_dir, "calls.jsonl"), "a") as f:
            f.write(json.dumps({"label": label, "model_requested": model, "timeout_s": timeout,
                                "wall_s": round(time.time() - t0, 2)}) + "\n")
        raise LLMError(f"claude -p call '{label}' timed out after {timeout}s")
    wall = time.time() - t0
    lock.__exit__()

    record = {"label": label, "model_requested": model, "resume": resume,
              "wall_s": round(wall, 2), "returncode": proc.returncode,
              "prompt_chars": len(prompt), "tools": tools, "lock_wait_s": lock.waited,
              "auth": "api_key_env" if os.environ.get("ANTHROPIC_API_KEY") else "claude_login",
              "prompt_sha256": hashlib.sha256(prompt.encode()).hexdigest(),
              "system_sha256": hashlib.sha256(
                  (open(system_file).read() if system_file else system).encode()).hexdigest()}
    data = None
    try:
        if transcript:
            with open(transcript, "w") as f:
                f.write(proc.stdout)
            events = [json.loads(l) for l in proc.stdout.splitlines() if l.strip()]
            data = next(e for e in reversed(events) if e.get("type") == "result")
            init = next((e for e in events if e.get("subtype") == "init"), {})
            record["api_key_source"] = init.get("apiKeySource")
        else:
            data = json.loads(proc.stdout)
    except (json.JSONDecodeError, ValueError, StopIteration):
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


_FILE_BLOCK = re.compile(r"^===FILE:\s*(\S+?)\s*===\s*$\n(.*?)^===END===\s*$", re.M | re.S)


def extract_tlv(text):
    """The TL-Verilog file from a conversion reply. Accepts a ```tlv fence
    (the user prompt's format) or `===FILE: <name>.tlv===` ... `===END===`
    blocks (the format the long system prompt asks for)."""
    files = {name: body for name, body in _FILE_BLOCK.findall(text)}
    tlv = [b for n, b in files.items() if n.endswith(".tlv")]
    if tlv:
        body = max(tlv, key=len)
        if "```" in body:  # a fence inside the file block
            body = extract_block(body, must_start="\\m5_TLV_version")
        return body.strip("\n") + "\n"
    return extract_block(text, must_start="\\m5_TLV_version")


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
