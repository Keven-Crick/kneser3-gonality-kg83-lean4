# Exact Scramble Number, Divisorial Gonality, and Strict Separation on `KG(8, 3)` in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25428335.svg)](https://doi.org/10.5281/zenodo.25428335)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.1` (December 19, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25428335`](https://doi.org/10.5281/zenodo.25428335) (Concept DOI: [`10.5281/zenodo.25428334`](https://doi.org/10.5281/zenodo.25428334))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Scope & Priority:** Strictly pure-core `Lean 4.37.0` (`Init` only, zero `Mathlib`, zero `sorry`, zero `native_decide`, zero external solver premises). Every theorem is for $k = 3$ ($\mathrm{KG}(n, 3)$) only; $n = 7$ is out of scope. **Priority is unassessed** (dated December 19, 2026 comparison against open-access literature).

---

## Contributions and Exact Prior-Art Demarcation

1. **Exact Resolution and Strict Separation on $\mathrm{KG}(8, 3)$ (Original Discovery — `NOVEL-BUT-MUST-CITE`):**
   - `Kneser3.KG83.scrambleExact8` (`pp.all` `fa163e93…`): $\mathrm{sn}(\mathrm{KG}(8, 3)) = 34$
   - `Kneser3.KG83.gonalityExact8` (`pp.all` `ff25af0a…`): $\mathrm{dgon}(\mathrm{KG}(8, 3)) = 35$
   - `Kneser3.KG83.separation8` (`pp.all` `cc2081a0…`): $\mathrm{sn}(\mathrm{KG}(8, 3)) < \mathrm{dgon}(\mathrm{KG}(8, 3))$
   - Explicitly left open by Ballinas et al. (`arXiv:2609.00258v3`), Badalov (`doi:10.6084/m9.figshare.35204230.v1`, which states *"The exact values at n = 7, 8 are outside the result"*), and `hexagonmath.org` `2611.01350v1` §3.
2. **Independent Pure-Core Lean 4.37.0 Formalization for $n \ge 10$ and Conjecture 5.3 ($n \ge 8$):**
   - Matrix-free pure-integer Johnson-incidence proof of Lovász's spectral cut (`spectral_cut`) and Hoffman/Erdős–Ko–Rado (`hoffman_lower`, `ekr_three`).
   - Conjecture 5.3 egg-cut formula for $k = 3, n \ge 8$ (`lambda2_exact`), uniform edge-scramble optimality for $n \ge 12$ (`edge_optimal_from_12`, sharp at $n = 11$), and $\mathrm{sn}(\mathrm{KG}(n, 3)) = \mathrm{dgon}(\mathrm{KG}(n, 3)) = \binom{n-1}{3}$ for all $n \ge 10$ (`all_k3_from_10`, sharp for `star2Eggs` at $n = 9$ via `star2_fails_at_9`).
   - **Prior Unrefereed Prose Credits:** `hexagonmath.org` `2611.01350v1` (28 Nov 2026, unrefereed; distinct from Lizi Guo's unrelated `arXiv:2611.01350`) §3 states a prose proof of Ballinas Conjecture 5.3 for $k \ge 2, n > 2k$, and Badalov (`doi:10.6084/m9.figshare.35204230.v1`, 3 Dec 2026, unrefereed) gives a prose proof of $\mathrm{sn} = \mathrm{dgon} = \binom{n-1}{3}$ for $n \ge 9$ ($n = 9$, $n = 10, 11$, and $n \ge 12$). Accordingly, the $n \ge 10$ and $n \ge 8$ $\lambda_2$ modules are framed strictly as an independent, kernel-checked pure-`Init` Lean 4 formalization accompanying the $\mathrm{KG}(8, 3)$ result.
   - **Component Credits:** Ballinas, Caine, Hopkins, Rivera Laboy (`arXiv:2609.00258v3`, Thm. 1.1, Thm. 1.4, Cor. 3.2/3.10, Prop. 3.3, Conj. 5.3); Harp, Jackson, Jensen, Speeter (`doi:10.1016/j.dam.2021.11.003`); Echavarria et al. (`doi:10.1016/j.dam.2021.12.009`); Cenek et al. (`arXiv:2108.09821v2`, Thm. 3.1; and `arXiv:2209.01459v1` / *Art Discrete Appl. Math.* **9**(2) (2026) `#P2.05`, `doi:10.26493/2590-9770.1792.fb4`, Thm. 1.1 `sn <= screewidth` for the underlying star tree-cut separator upper-bound lemma — this package contributes the Lean formalization `sn_upper_of_cert` and the explicit `KG(8, 3)` order-34 certificate, not the separator lemma); Gerbner, Lemons, Palmer, Patkós, Szécsi (`doi:10.1137/120878744`, Thm. 4.2); Brešar, Dravec (`arXiv:2108.10801v1`, Lemma 2.4); Baker, Norine (`doi:10.1016/j.aim.2007.04.012`); Baker, Shokrieh (`arXiv:1107.1313v2`, Prop. 4.1(b), Lemma 3.7(a)); Balbuena, Marcote (`doi:10.1016/j.amc.2018.09.072`); Harvey, Wood (`arXiv:1310.5400v1`); Liu, Cao, Lu (`arXiv:2011.12725v2`); Frankl, Kupavskii (`arXiv:2004.08718v1`); Chau, Ellis, Friedgut, Lifshitz (`arXiv:2312.06370v4`); and earlier $k = 2$ Lean 4 formalization (`doi:10.5281/zenodo.25393322`).

## Verification Summary (Dual-ISA `x86_64` + `aarch64`, Official `Lean 4.37.0`)

- **Whole-chain fresh kernel replay:** `52 / 52` modules in the transitive import closure (`Kneser3/*`, `KG83*.lean`, `Audit.lean`) pass `leanchecker --fresh` with exit code `0` on both `x86_64` and `aarch64`.
- **Standard axioms only:** Full `343`-name Audit map (`69e36c29…`) identical across both ISAs, depending strictly on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Mutation testing:** All false structural mutants killed and all add-only true controls pass identically on both ISAs across both base `Kneser3` (`6/6` + `1`) and `KG83` (`5/5` + `1` for `sn = 34`; `6/6` + `1` for `dgon = 35` & `sn < dgon`).

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build KG83GonalityExact Audit
leanchecker --fresh KG83GonalityExact
```
