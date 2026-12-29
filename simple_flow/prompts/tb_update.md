The Verilog module `{TOP}` in `{MODULE_FILE}` was converted to TL-Verilog, and that file now holds the Verilog that SandPiper generated from it. The module name and ports are the same as before, but internal signal names differ and the code is SystemVerilog (`logic`, `always_ff`, `$info`, macros). It may include header files that are in the same directory.

The project's own testbench passed with the original module. With the converted module it does not compile or does not pass. Your working directory is a copy of the project with the converted module in place. Update the project's testbench or build files so that they work with the converted module.

The flow runs this command from the project root (you cannot run it or change it):

    {COMMAND}

You may edit only these files:

{EDITABLE}

Allowed changes, for example: the language option of the simulator, a file list, an include path, a hierarchical reference in the testbench to an internal signal that now has another name.

Rules. A change that breaks one of them is detected and the whole round is discarded.

1. Do not change `{MODULE_FILE}`, any other design file, any firmware or expected-output file, and do not create or delete files.
2. Do not weaken the test: do not add prints, do not remove or bypass a check, do not change expected values, stimulus, parameters, delays or timeouts, do not force signals, and do not define `{TOP}` again.
3. The converted design may be wrong. If the simulation compiles and runs but gives a wrong result, and the cause is in the design, make no edit and say so. That is a correct answer.
4. Make the smallest change that solves the problem.

{NOTE}

Output of the command with the original module (end of the log, passes):

```
{BASELINE_LOG}
```

Output of the command with the converted module (end of the log, does not pass):

```
{SWAPPED_LOG}
```

When done, reply with two or three sentences: the cause, and the change you made or why you made none.
