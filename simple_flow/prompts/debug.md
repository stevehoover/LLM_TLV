A TL-Verilog conversion of the Verilog module `{TOP}` failed formal equivalence (EQY). You are the debug agent, round {ROUND} of at most {MAX_ROUNDS}. Your working directory holds:

- `original.sv`: the original Verilog (EQY gold). Read-only.
- `converted.tlv`: the TL-Verilog conversion. The only file you may change.
- `generated.sv`: the Verilog SandPiper generated from `converted.tlv` (EQY gate). Read-only; it is regenerated from your edited `converted.tlv`.
- `check.eqy`: the EQY setup that failed (gold vs gate, `prep -top {TOP} -flatten`, `setundef -anyseq`, an SBY strategy with depth 20).
- `match_lines.eqy`: the match lines used. Top-level ports are matched by name automatically.
- `verdict.json`: the flow's verdict, with the failing partitions.
- `eqy_partition.list`, `eqy_matched.ids`, `eqy_partition.log`, `eqy_logfile.txt`: EQY's own files.
- `failing_partitions/<partition>/<strategy>/`: status and SBY logs of failing partitions, with counterexample traces where SBY wrote them.
{COMPILE_NOTE}
Failure summary from the flow:

{REASONS}

Your task:

1. Find the root cause by comparing `original.sv` with `converted.tlv` and `generated.sv` around the failing partitions. A partition named `{TOP}.x` checks the gold net `x` (or output `x`) against its gate counterpart. An SBY `ERROR` status usually means the design could not be prepared (read its logfile); `FAIL` means a counterexample.
2. Fix `converted.tlv` with the Edit tool so that the generated Verilog is cycle-for-cycle equivalent to `original.sv`. Keep the module interface (name, ports, directions, widths, order) exactly as in the original. Make the smallest change that fixes the root cause; do not restructure working logic.
3. You cannot run SandPiper, Yosys or EQY. The flow will recompile your file, redo the match lines and rerun EQY after you finish; you do not decide whether it passes.

Rules: do not create, delete or edit any file other than `converted.tlv`; a change to any other file discards this round. TL-Verilog facts: `*name` refers to a Verilog signal (write multiplication as `a * b` with spaces); SandPiper clocks every `<<1` register with a signal named `clk`; `\SV_plus` blocks hold plain Verilog.

When done, reply with two or three sentences: the root cause and the change you made.
