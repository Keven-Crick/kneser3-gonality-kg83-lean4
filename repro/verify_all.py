#!/usr/bin/env python3
"""Offline structural and hygiene verifier for kneser3-gonality-kg83-lean4 v1.0.0."""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(list(ROOT.glob("*.lean")) + list((ROOT / "Kneser3").glob("*.lean")))
assert len(lean_files) == 52, f"Expected 52 Lean files, got {len(lean_files)}"

forbidden = [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]
for f in lean_files:
    txt = f.read_text(encoding="utf-8")
    # Strip block and line comments before checking for forbidden Lean tokens
    no_blk = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    no_cmt = re.sub(r"--[^\n]*", "", no_blk)
    for pat in forbidden:
        assert not re.search(pat, no_cmt), f"Forbidden token {pat} in {f.name}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
for sym in ["scrambleExact8", "gonalityExact8", "separation8", "all_k3_from_10", "lambda2_exact", "spectral_cut", "ekr_three"]:
    assert sym in audit or any(sym in f.read_text(encoding="utf-8") for f in lean_files), f"Missing {sym}"

assert (ROOT / "paper" / "main.pdf").is_file()
assert (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.37.0"
print(f"PASS: verified {len(lean_files)} pure-Init Lean 4.37.0 modules (0 sorry/axiom/native_decide/Mathlib) and paper/main.pdf.")
