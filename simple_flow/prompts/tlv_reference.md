# TL-Verilog Quick Reference (condensed)

(Adapted from desktop_agent_verilog_conversion/router/guide_appendix.md and
the TLV File Format / Signal Assignments tasks in
desktop_agent_verilog_conversion/instructions/conversion_tasks.md.)

- Every expression lives in a pipestage: `|pipe @N` (hierarchy scopes like
  `/core[2:0]` may wrap them). Code in a `\TLV` region is indented 3 spaces
  per scope; whitespace and indentation are significant. No tabs.
- Pipesignals are never declared; a `$sig` exists by being assigned exactly
  once. Single-bit assignments take no range on the left-hand side; vectors
  give the range right after the name: `$foo[3:0] = ...;`.
- Verilog signals (ports, Verilog wires) are written with a `*` prefix inside
  `\TLV` code: `$a = *i_a;`, `*o_b = $b;`.
- References: `$sig` (same scope), `/child$sig`, `|pipe$sig`.
- State: `<<1$cnt[15:0] = $reset ? 16'b0 : $cnt + 16'b1;` assigns the value
  `$cnt` takes in the next cycle (a flip-flop clocked by `clk`). A register
  that only updates under a condition recirculates its value:
  `<<1$r = $en ? $d : $r;`. Do not also assign `$cnt` directly.
- SandPiper assumes a free-running clock named `clk`.
- `\SV_plus` embeds Verilog (always blocks, instantiations, memories) inside
  `\TLV`. Pipesignals may be read there. A pipesignal ASSIGNED there must be
  written `$$sig[...]` with an explicit range, in exactly one place.
- Inside `\SV_plus` and in TLV expressions, keep whitespace between operators
  and identifiers (`! $a`, `| $b`, `a ? b : c`) so `|b` or `/b` is not read as
  a TLV scope. Escape Verilog `$` system tasks as `\$clog2`, `\$display`.
- Keep memory arrays, module instantiations, `generate for` loops and signed
  or user-typed signals as Verilog in `\SV_plus`. The body of a
  `generate if` becomes pipesignals, with arms selected by a ternary on the
  parameter (`$x = (W == 1) ? $x_w1 : $x_w4;`).
- Statements are declarative and order-free.

## File skeleton

```tlv
\m5_TLV_version 1d: tl-x.org
\m5
   use(m5-1.0)
\SV
module my_mod (
   input wire clk,
   input wire rst,
   input wire [7:0] i_a,
   output wire [7:0] o_q);
\TLV
   |default
      @0
         $reset = *rst;
         $a[7:0] = *i_a;
         <<1$q[7:0] = $reset ? 8'b0 : $a;
         *o_q = $q;
\SV
endmodule
```

The `\SV` region holds the module header exactly as in the original
Verilog (same name, port names, directions, widths and order) and the
closing `endmodule`. All logic goes in the `\TLV` region.
