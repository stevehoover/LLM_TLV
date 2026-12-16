Two Verilog designs below should be functionally equivalent. GOLD is the original Verilog. GATE is Verilog that SandPiper generated from a TL-Verilog conversion of GOLD. An EQY equivalence check will compare them after `prep -top {TOP} -flatten`.

Write the EQY match lines that pair each GOLD state element (every register / flip-flop output) with the GATE net that holds the same value in the same cycle, and optionally key internal combinational nets that clearly correspond. Ports already match by name; do not list them.

SandPiper names: a pipesignal `$foo` in `|default @0` becomes `DEFAULT_foo_a0`; the next-state value of a `<<1$foo` register is `DEFAULT_foo_n1`, and the flop output (the current value) is `DEFAULT_foo_a0`. Match GOLD register outputs to the GATE flop output, not to the `_n1` next-state net.

Rules for your answer:
- One line per match, only these forms:
  `gold-match <gold_net> <gate_net>`
  `gate-match <gate_net> <gold_net>`
  `gold-nomatch <gold_net>`
  `gate-nomatch <gate_net>`
- Net names exactly as they appear in the Verilog (no `\` escapes unless the
  name is an escaped identifier), no comments, no other text.
- Only pair nets you are confident carry the same value every cycle.

Answer with the lines in a single ```eqy fenced block and nothing else.

## GOLD (original)

```verilog
{GOLD}
```

## GATE (SandPiper-generated)

```verilog
{GATE}
```
