# Simple flow: whole-module Verilog to TL-Verilog (v1)

A separate, minimal conversion flow, agreed with Steve Hoover on Dec 15 2026.
It does not touch the step-by-step router in
`desktop_agent_verilog_conversion/router`, which stays the fallback.

## Steps

1. **Convert.** One LLM call converts the whole Verilog module to TL-Verilog
   (`prompts/convert.md`, with `prompts/tlv_reference.md` inlined).
2. **Compile.** SandPiper-SaaS compiles it, then Yosys elaborates the
   generated Verilog. On failure the log goes back to the same conversion
   conversation (`claude -p --resume <session>`, `prompts/fix.md`), at most
   `--max-fix` times (default 3).
3. **Match.** One LLM call reads the original Verilog and the
   SandPiper-generated Verilog and writes EQY match lines in Verilog space
   (`prompts/match.md`).
4. **EQY.** Original Verilog (gold) vs generated Verilog (gate). On failure:
   the debug agent (`lib/debug_agent.py`, a v1 stub with the interface
   wired), then a handoff to the router (`lib/handoff.py` writes
   `handoff.md` with the commands; it does not start the router).

## Safety rules

- Only `gold-match`, `gate-match`, `gold-nomatch` and `gate-nomatch` lines
  are taken from the mapping call. Each line is checked against a strict
  pattern; anything else is rejected and saved to `match_rejected.txt`.
  Every other `.eqy` section comes from `templates/check.eqy`.
- Pass is decided from EQY's exit code and the status files it writes
  (`PASS`/`FAIL`/`UNKNOWN`/`ERROR`/`TIMEOUT` and
  `strategies/<partition>/<strategy>/status`), never from printed output.
  Zero partitions (empty `partition.list`) is a vacuous proof and fails. A
  match list where no line resolved to a net (read from `matched.ids`)
  also fails.
- SandPiper-SaaS Terms of Service: the flow never accepts them. If
  `~/.makerchip_accepted` is missing it stops at step 2 and prints the
  command to run yourself.

`python3 simple_flow/tests/test_eqy_check.py` checks both rules.

## Usage

```
python3 simple_flow/simple_flow.py \
  --verilog /path/to/serv/rtl/serv_aligner.v --top serv_aligner \
  --out /path/to/run_dir [--model sonnet] [--max-fix 3] [--define RISCV_FORMAL]
```

`--gen-sv <file.sv>` skips steps 1 and 2 and runs steps 3 and 4 against a
supplied SandPiper output (useful to test the match and EQY half alone).

Run dir contents: `attempt_N.tlv`, `attempt_N.sv`, `attempt_N.compile.log`,
`converted.tlv`, `generated.sv`, `match_reply.txt`, `match_lines.eqy`,
`check.eqy`, `eqy_out/`, `eqy_out.log`, `calls.jsonl` (one line per LLM call
with tokens, cost and time), `summary.json`, and on failure
`debug_request.json` and `handoff.md`.

## LLM calls

Claude Code headless on the user's subscription:

```
claude -p --tools "" --output-format json --model <m> --system-prompt <s> \
  --setting-sources "" --strict-mcp-config --disable-slash-commands \
  [--resume <session> | --no-session-persistence] [--max-budget-usd <x>]
```

`--tools ""` disables all tools. `--setting-sources ""` keeps user and
project settings, hooks and CLAUDE.md files out of the call (a trivial
prompt costs about 600 context tokens instead of about 6,800).

## Toolchain

- `yosys` on PATH (Homebrew is fine).
- `eqy` and `sby`: not on PATH by default. The driver puts
  `simple_flow/.tools/eqy/bin` and `simple_flow/.tools/venv/bin` first on
  PATH (override the root with `SIMPLE_FLOW_TOOLS`). `.tools/` is gitignored.
  To rebuild it: build YosysHQ/eqy and YosysHQ/sby from source with
  `make install PREFIX=simple_flow/.tools/eqy` (eqy needs `yosys-config`),
  then `python3 -m venv simple_flow/.tools/venv` and
  `simple_flow/.tools/venv/bin/pip install z3-solver click`.
- Solver: smtbmc with yices if `yices-smt2` is on PATH, otherwise z3.
- `sandpiper-saas` (pip package `sandpiper-saas`), found on PATH, via
  `SANDPIPER_SAAS`, or under `~/Library/Python/*/bin`.
- Docker is not used.
