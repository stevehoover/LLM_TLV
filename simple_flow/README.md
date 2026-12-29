# Simple flow: whole-module Verilog to TL-Verilog

A separate, minimal conversion flow. It does not touch the step-by-step router in
`desktop_agent_verilog_conversion/router`, which stays the fallback.

## Steps

1. **Convert.** One LLM call converts the whole Verilog module to TL-Verilog
   (`prompts/convert.md`, with `prompts/tlv_reference.md` inlined). The
   system prompt is `prompts/system.md`, or the file given with
   `--system-prompt PATH`. `prompts/system_prompt_flow.md` is the long prompt
   used for the reported runs (rules from the 27 router tasks plus 11
   before/after examples from serv; it is a draft that waits for review,
   and its header comment says where each example comes from). Pass it
   with `--system-prompt simple_flow/prompts/system_prompt_flow.md`.
   The reply may use a ```tlv fence or
   `===FILE: <name>.tlv===` ... `===END===` blocks.
2. **Compile.** SandPiper-SaaS compiles it, then Yosys elaborates the
   generated Verilog and lints it (an identifier used without a declaration,
   or a wire read with no driver that the original does not also have, is a
   compile failure). On failure the log goes back to the same conversion
   conversation (`claude -p --resume <session>`, `prompts/fix.md`), at most
   `--max-fix` times (default 3). Each Yosys error on a generated line is
   shown with that line and the TL-Verilog line it most likely came from
   (`sandpiper.locate_errors`), with a hint for known SandPiper rewrites
   (`2*W` in TLV is read as the signal reference `*W` and comes out as `2W`).
3. **Match.** One LLM call reads the original Verilog and the
   SandPiper-generated Verilog and writes EQY match lines in Verilog space
   (`prompts/match.md`).
4. **EQY.** Original Verilog (gold) vs generated Verilog (gate), SBY in prove
   mode (k-induction). The `[script]` recipe is `main` by default
   (`templates/check_main.eqy`): the uncommented `[script]` lines of the
   router's `fev/fev.eqy` on origin/main after PR 42, `hierarchy -top X
   -check; flatten; proc; clean`. `--eqy-recipe strict`
   (`templates/check_strict.eqy`) is main with the three changes of the
   proposed second PR: both sides read without `-formal`, `memory -nordff`
   after `proc`, and `clk2fflogic` at the end. Each side is read with
   `read_verilog -defer` and elaborated once with its parameters (`chparam`
   then `hierarchy -top X` in the `[gold]`/`[gate]` sections): `chparam` on
   a module already elaborated at read time gave false FAILs (Dec 17,
   serv_bufreg; even `chparam -set MDU 0`, the default value, failed).
   `--eqy-recipe prep` selects the v1
   script (`prep -top X -flatten; setundef -anyseq`), kept only to compare
   verdicts. An EQY run is stopped after `--eqy-timeout` seconds (default
   1800), together with the solver processes it started. With
   `--abc-on-timeout` (off by default) a timed-out run is then decided by
   ABC `dprove` on the whole-module miter (`lib/abc_check.py`, the recipe
   measured on the benchmark as `abc_dprove_synth`); a pass there is final
   `pass_abc_only`, never `pass`, and only the clock check runs after it.
   On failure: the debug agent (below), then a handoff to the
   router (`lib/handoff.py` writes `handoff.md`; it does not start it).
5. **Trust checks** on an EQY pass (`lib/trust.py`): the mutation check and
   the parameter configurations (below), plus the quality gate
   (`lib/quality.py`).

6. **Project testbench** (optional, after an EQY pass; `lib/tb_step.py`, also
   `tb_check.py` on its own). With `--tb-command "<shell command>"`,
   `--tb-project DIR` and `--tb-module-file REL`, the flow copies the
   project, runs its own testbench command once untouched (baseline), then
   with the SandPiper-generated Verilog in place of the original module
   file. If that run does not pass, an agent (`prompts/tb_update.md`, at
   most `--tb-rounds` rounds) may edit testbench and build files only; the
   flow discards a round that touches a design file, removes a check or
   changes a literal, and reruns the command itself. A canary run with the
   module's outputs inverted shows whether the testbench depends on the
   module at all. Status in `summary.json` "tb": `tb_pass`,
   `tb_pass_after_update`, `tb_fail` (the run is then not a pass),
   `tb_baseline_fail`. A testbench pass covers only what the testbench
   exercises (on serv's hello program a planted XOR bug in serv_alu is not
   seen; a planted subtract bug is).

`report.md` (`lib/report.py`) is written next to `summary.json` at the end
of every run. It says what the result rests on and what it does not cover:
which side of each `` `ifdef `` in the original the proof read (Yosys
defines `FORMAL` with `-formal`, `SYNTHESIS` without it), a pass that rests
on ABC alone, checks that were skipped, and whether the project's own
testbench was run with the converted module.

`summary.json` "final": `pass` only when EQY passed, the clock check
passed, all 3 mutants were caught, every `--config` passed and the output
is not PASS-THROUGH;
`eqy_pass_trust_failed` (reasons in `not_pass_because`) or
`eqy_pass_passthrough` otherwise; `_after_debug` is appended when the debug
agent's edit is what passed.

## Structural soundness checks

`lib/soundness.py`, both PASS requirements:

- **Clock check.** EQY's SBY strategy maps every flop to one global clock,
  so a gate whose flops are clocked by the wrong 1-bit net (for example
  `wire clk = i_signed;`) still passes EQY. The check lists the (clock
  net, polarity) of every flop, latch and memory write port on both sides
  after `flatten; proc -ifx; opt_clean` and fails if the gate uses a pair
  gold does not, or if only one side has flops.
- **Directive check.** The proof reads both sides with `read_verilog
  -formal` (FORMAL defined, SYNTHESIS not), and SandPiper copies
  preprocessor directives into its output. `` `ifdef``, `` `ifndef``,
  `` `elsif``, `` `define`` and `` `include`` are rejected in
  `converted.tlv` and in the generated Verilog outside SandPiper's own
  header block. This runs in the compile step, so the fix loop and the
  debug agent see it as a compile error.

Known limits that remain: memories (recipe main stops with an EQY error
on them; recipe strict splits a memory into many partitions and is slow, so
it can time out), the FORMAL-only proof of
SandPiper's own header configuration under recipes main and prep, and the 3-mutant check, which is
weak (Yosys `mutate` with 20 mutants is the proposed replacement and is
not wired in).

## Quality gate

EQY proves behavior, not that the logic became TL-Verilog. `lib/quality.py`
scores the final `.tlv` with the metrics in `lib/tlv_metrics.py` (the
quality audit's code). Two hard rules: `tlv_share >= 0.50` (TLV pipesignal
logic assignments over those plus Verilog logic statements in `\SV` and
`\SV_plus`, connections excluded) and `verbatim_share <= 0.094` (share of
the original's logic lines copied unchanged). Failing either one makes the
output PASS-THROUGH: not a real conversion, never PASS. Soft warnings: no
TLV macro, Verilog internal declarations, more than 1 `*signal` read in TLV
logic, more than 2 always blocks, `verilog_line_share > 0.176`. Every
threshold is the worst value among the 13 serv conversions committed to the
serv repo, so all of those pass; the thresholds are calibrated on serv leaf
modules only.

## Reproducibility

Each `calls.jsonl` line records the model id `claude -p` used (`models`,
from its `modelUsage`), the auth mode, a sha256 of the prompt and of the
system prompt, and the time spent waiting for the claude lock. All
`claude -p` calls on the machine take one exclusive lock
(`~/.cache/simple_flow_claude.lock`), so they never run in parallel.
`summary.json` has `models_used` and `provenance`: the simple_flow commit,
a dirty flag and a hash of its code, the auth mode, `claude --version`,
z3 and yices versions,
`yosys -V`, the sandpiper-saas client version (pip dist-info) and server
version (from the compile log), sha256 of every file in `prompts/` and
`templates/` and of the `--system-prompt` file, and for EQY the sha256 of
the installed `eqy` and `eqy_job.py` (the local build prints no version and
its source checkout was not kept, so the EQY commit is unknown).

## Safety rules

- Only `gold-match`, `gate-match`, `gold-nomatch` and `gate-nomatch` lines
  are taken from the mapping call. Each line is checked against a strict
  pattern; anything else is rejected and saved to `match_rejected.txt`.
  Every other `.eqy` section comes from `templates/check.eqy`.
- A match line that names a top-level port on either side (read from Yosys)
  is dropped and logged in `match_dropped_ports.txt`: EQY already matches
  ports by name, a second match makes the partition step fail ("conflicting
  matches for gold bit"), and a nomatch on a port would drop an interface
  signal from the comparison.
- Pass is decided from EQY's exit code and the status files it writes
  (`PASS`/`FAIL`/`UNKNOWN`/`ERROR`/`TIMEOUT` and
  `strategies/<partition>/<strategy>/status`), never from printed output.
  Zero partitions (empty `partition.list`) is a vacuous proof and fails. A
  match list where no line resolved to a net (read from `matched.ids`)
  also fails.
- The debug agent may change `converted.tlv` only (see below); the flow
  recompiles, rematches and reruns EQY itself. The agent never decides pass.
- SandPiper-SaaS Terms of Service: the flow never accepts them. If
  `~/.makerchip_accepted` is missing it stops at step 2 and prints the
  command to run yourself.

## Debug agent (v2)

On an EQY failure, up to `--debug-rounds` rounds (default 2, 0 = off). Each
round builds `debug_round_<N>/` inside the run dir with copies of the
original Verilog, `converted.tlv`, the generated Verilog, `check.eqy`, the
match lines, the verdict and the failing partitions' SBY logs, then runs
`claude -p` there with tools `Read,Edit,Glob,Grep`, permission mode
`dontAsk` and only the allow rules `Read(./**) Glob(./**) Grep(./**)
Edit(./converted.tlv)`, so reads outside the sandbox (for example the old
proven TL-Verilog next to the original) and edits of any other file are
denied. The session is saved as `debug_transcript_<N>.jsonl` (stream-json).
After the call the flow discards the round if any file other than
`converted.tlv` in the sandbox was created, changed or deleted, if any tool
call that succeeded named a path outside the sandbox
(`debug_audit_<N>.json` lists those and the denied attempts), or if the
transcript is missing. A kept edit is compiled (a compile
failure goes to the next round as `compile.log`), matched by a fresh match
call and checked by EQY (`eqy_out_debug_<N>/`).

## Trust checks

- **Mutation check** (`lib/mutate.py`): one constant flip, one operator swap
  and one inverted condition are planted in the generated Verilog (logic
  after SandPiper's "Generated Code Ends" marker: right-hand sides of
  assignments, multi-line ones included, and `if` conditions; never inside
  `[...]` or comments), sites chosen by a seeded RNG (`--mutation-seed`)
  without looking at EQY results. A site is used only if Yosys elaborates
  the mutant and Yosys's equivalence passes (`equiv_make`, `equiv_simple`,
  `equiv_induct`) do not prove it equal to the unmutated gate for the
  tested parameters, so a mutation in dead code (an inactive generate
  branch, a constant parameter ternary arm) is skipped rather than reported
  as an escape. This compares gate with mutated gate only. If no sized
  literal is usable, the constant kind falls back to a stuck-at-0
  right-hand side (`"fallback": "stuck-at-0"`). Each mutant is run through the same EQY setup;
  it is caught only if a partition reports FAIL (a counterexample). Results
  in `mutation/mutation.json`.
- **Configurations**: each `--config NAME:P=V[,P=V]` reruns EQY with
  `chparam -set` on both sides, same gate file, results in
  `configs/configs.json`. `--param NAME=VALUE` sets parameters for the main
  run as well. The match lines are filtered again for each configuration
  with that configuration's port and net names, since a net can exist only
  under some parameter values.
- **Match-line filter**: besides lines naming a top-level port and lines
  that conflict with EQY's by-name pairing, a line naming a net that exists
  on neither the ports nor the nets of its side is dropped as stale (EQY
  would ignore it with a warning). This keeps the vacuity rule ("no match
  line resolved") about real lines; wildcards and escaped names are left
  to EQY.
- `trust_check.py --run-dir <dir> --top <m> [--config ...]` reruns EQY and
  both checks on an existing run dir without LLM calls.

`python3 simple_flow/tests/test_eqy_check.py` and
`python3 simple_flow/tests/test_flow_parts.py` check the rules above (the
second needs yosys; neither calls an LLM).

## Usage

```
python3 simple_flow/simple_flow.py \
  --verilog /path/to/serv/rtl/serv_aligner.v --top serv_aligner \
  --out /path/to/run_dir [--model sonnet] [--max-fix 3] [--define RISCV_FORMAL] \
  [--system-prompt PATH] [--config W_4:W=4] [--debug-rounds 2] [--mutations 3|0]
```

`--tlv <file.tlv>` skips step 1 and compiles a supplied TL-Verilog file.
`--gen-sv <file.sv>` skips steps 1 and 2 and runs steps 3 to 5 against a
supplied SandPiper output.

Calibration options (Dec 17), used to judge the old step-by-step flow's
final files with the old flow's own setup (dec17/calibration/judge_oldflow.py
derives them from each module directory by one rule):

- `--match-file F` / `--config-match NAME=F`: match lines (Verilog names)
  instead of the mapping call. Same validation and filters as LLM lines.
- `--gold-port-rename OLD=NEW`: rename a port of the original before EQY
  and the clock check, inside Yosys (`rename` fails if OLD is missing or
  NEW exists). The old flow's gold was prepared.sv, the original with
  `i_clk` renamed `clk`; this applies the same rename to the original.
- `--m5 NAME=ARGS --m5-default NAME`: the old flow's config.json
  M5_configs. Each is compiled from the same TL-Verilog (`ARGS` may only be
  `--m5def N=V` pairs); `--config NAME:P=V@M5NAME` picks the gate for a
  parameter set. A file that needs M5 knobs is not one parameterized
  module; this option exists to judge such files, the flow's own
  conversions still use parameter ternaries.

Benchmark: `bench/serv13.tsv` lists the 13 serv modules, their top names and
the parameter configurations the old incremental flow proved;
`bench/run_bench.py --out <dir> [--modules ...] [-- <flow args>]` runs them
in parallel and writes `SUMMARY.tsv`.

Run dir contents: `attempt_N.tlv`, `attempt_N.sv`, `attempt_N.compile.log`,
`attempt_N.located.txt`, `reply_N.txt`, `converted.tlv`, `generated.sv`,
`match_reply.txt`, `match_lines.eqy`, `check.eqy`, `eqy_out/`, `eqy_out.log`,
`calls.jsonl` (one line per LLM call with tokens, cost and time),
`summary.json`, `mutation/`, `configs/`, and on failure `debug_round_N/`,
`debug_N.tlv`, `debug_reply_N.txt` and `handoff.md`.

## LLM calls

Claude Code headless on the user's subscription:

```
claude -p --tools "" --output-format json --model <m> --system-prompt <s> \
  --setting-sources "" --strict-mcp-config --disable-slash-commands \
  [--resume <session> | --no-session-persistence] [--max-budget-usd <x>]
```

`--tools ""` disables all tools (the debug agent is the one exception, see
above). `--setting-sources ""` keeps user and project settings, hooks and
CLAUDE.md files out of the call (a trivial prompt costs about 600 context
tokens instead of about 6,800). Cost figures are the `total_cost_usd` that
`claude -p` reports (list price), not a bill.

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
