Your TL-Verilog did not compile cleanly (fix request {ATTEMPT} of at most {MAX_ATTEMPTS}). Fix the errors without changing the intended behavior or the module interface.

Yosys reads the Verilog that SandPiper generated from your file, so its line numbers refer to the generated Verilog, not to your TL-Verilog. Where possible, each error below is mapped back to the line of your TL-Verilog it most likely came from. Fix the TL-Verilog source line, not the generated text.

Answer with the complete corrected TL-Verilog file in a single ```tlv fenced block and nothing else.

## Errors mapped to your TL-Verilog

{LOCATED}

## Compile log

```
{LOG}
```
