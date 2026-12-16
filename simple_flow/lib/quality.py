"""Quality gate: is the TL-Verilog a real conversion or Verilog passed through?

EQY proves behavior, not that the logic moved into TL-Verilog. A file that
keeps its logic as Verilog inside \\SV_plus can pass EQY while converting
nothing. Metrics come from lib/tlv_metrics.py (the quality audit's code).

Two HARD rules; either one failing makes the output PASS-THROUGH, which is
not a real conversion and never counts as PASS:
  tlv_share      >= 0.50   TLV pipesignal logic assignments / (those +
                           Verilog logic statements in \\SV and \\SV_plus);
                           pure connections excluded
  verbatim_share <= 0.094  share of the original's logic lines (12+ chars)
                           that appear unchanged in the output
SOFT rules are warnings only: TLV macro present, no Verilog internal
declarations, at most 1 `*signal` read in TLV logic, at most 2 always
blocks, verilog_line_share <= 0.176.

Every threshold is the worst value among the 13 serv conversions committed
to the serv repo (the old incremental flow's final files), so each of those
passes by construction. They are calibrated on serv leaf modules only.
"""

from . import tlv_metrics

HARD = {"tlv_share": ("min", 0.50), "verbatim_share": ("max", 0.094)}
SOFT = {"verilog_line_share": ("max", 0.176), "tlv_macro_defs": ("min", 1),
        "verilog_internal_decls": ("max", 0), "star_refs_in_tlv_logic": ("max", 1),
        "always_blocks": ("max", 2)}


def _check(m, table):
    bad = []
    for k, (d, t) in table.items():
        v = m[k]
        if (d == "min" and v < t) or (d == "max" and v > t):
            bad.append(f"{k}={v:g} ({'>=' if d == 'min' else '<='} {t:g})")
    return bad


def measure(tlv_text, orig_text=None):
    m, _ = tlv_metrics.analyze(tlv_text)
    if orig_text is not None:
        m["verbatim_share"], m["verbatim_pool"] = tlv_metrics.verbatim_share(orig_text, tlv_text)
    else:
        m["verbatim_share"], m["verbatim_pool"] = 0.0, 0
    hard, soft = _check(m, HARD), _check(m, SOFT)
    # The counts asked for in the results table.
    m["pipesignal_assigns"] = m["tlv_logic_assigns"] + m["tlv_in_conn"]
    m["sv_plus_and_always_lines"] = m["svplus_code_lines"] + m["sv_body_code_lines"]
    m["assigns"] = m["assign_kw"]
    m["gate"] = "REJECT" if hard else ("PASS_WITH_WARNINGS" if soft else "PASS")
    m["hard_fails"] = hard
    m["soft_warnings"] = soft
    m["passthrough"] = bool(hard)
    return m
