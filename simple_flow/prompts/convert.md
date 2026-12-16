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
4. Convert the body of every `generate if` / `else` block to pipesignals
   too. Write each arm's logic as its own pipesignals and select between
   arms with a ternary on the Verilog parameter, for example
   `$q[B:0] = (W == 1) ? $q_w1 : $q_w4;` and
   `<<1$r[31:0] = (W == 1) ? ... : ...;`. Keep each arm's logic, including
   its priority, exactly as in its branch. The result is checked for every
   parameter configuration by changing the Verilog parameters, so do not
   use M5 knobs for parameter choices, and make every range valid for all
   legal parameter values.
5. Only these stay Verilog inside an `\SV_plus` block in `|default @0`:
   memory arrays, module instances, signed or user-typed signals,
   asynchronous reset, and `generate for` loops. Everything else becomes
   pipesignals. A file whose logic is mostly Verilog inside `\SV_plus`, or
   that copies the original's statements unchanged, is rejected even if it
   is equivalent.
6. Do not add, remove or rename ports. Do not add debug or testbench code.

Answer with the complete TL-Verilog file in a single ```tlv fenced block and
nothing else.

{TLV_REFERENCE}

## Verilog to convert (top module `{TOP}`)

```verilog
{VERILOG}
```
