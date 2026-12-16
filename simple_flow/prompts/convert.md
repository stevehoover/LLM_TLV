Convert the Verilog module below to TL-Verilog in one pass.

Requirements:

1. Same behavior, cycle for cycle. The result is compiled by SandPiper and
   checked by formal equivalence (EQY) against the original Verilog, so every
   output must match on every cycle, including during and after reset.
2. Keep the module interface identical: module name, port names, directions,
   widths and order. Put the header verbatim in the `\SV` region.
3. Use idiomatic TL-Verilog in `|default @0`:
   - internal combinational wires become pipesignals (`$name`),
   - registers become `<<1$name = ...;` next-state assignments (hold the value
     with `? ... : $name` when the original only updates under a condition),
   - `if`/`else` and `case` become ternary expressions,
   - a positive synchronous reset input becomes `$reset = *<reset_port>;`
     and is used in expressions,
   - outputs are driven with `*o_port = ...;`.
   Keep internal signal names from the original (drop prefixes only if they
   would clash). Keep the original comments next to the logic they describe.
4. Anything that cannot be a pipesignal (memories, instances, generate loops,
   signed or user-typed signals, asynchronous reset) stays Verilog inside an
   `\SV_plus` block in `|default @0`.
5. Do not add, remove or rename ports. Do not add debug or testbench code.

Answer with the complete TL-Verilog file in a single ```tlv fenced block and
nothing else.

{TLV_REFERENCE}

## Verilog to convert (top module `{TOP}`)

```verilog
{VERILOG}
```
