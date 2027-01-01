# Sharp Purity Ceiling, Contact Extreme Rays, and Singular-Cone Collapse on Hildebrand's Two-Qutrit APPT Cone

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634298.svg)](https://doi.org/10.5281/zenodo.25634298)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization establishing sharp algebraic and spectral bounds on Roland Hildebrand's two-qutrit ($\mathbb{C}^3 \otimes \mathbb{C}^3$) **Absolutely Positive Partial Transpose (`APPT`)** spectral cone (`InHildebrandCone`), motivated by **Open Quantum Problem 15** (*Separability from spectrum*, whether `APPT` implies absolute separability `AS`).

This repository is the **first presentation** of its main quantitative cone bounds (recorded as `original-proof` in `formalization.yaml`), building on the `3×3` `APPT` LMI cone characterization of Hildebrand (2007), the `1/8` separable purity ball of Gurvits and Barnum (2002), and the realignment non-detection theorem and extreme-ray analysis of Arunachalam, Johnston, and Russo (2015).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Scope and Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`appt_sharp_purity_bound_and_unique_peak`** — Proves unconditionally on `InHildebrandCone` that `peakSpectrum = (3/11, 1/11, ..., 1/11)` belongs to `InHildebrandCone` with trace `1` and purity `17 / 121`, and that every unit-trace vector `v` in `InHildebrandCone` satisfies $\sum_{k=1}^9 v_k^2 \le 17 / 121$, with equality if and only if `v = peakSpectrum`.
2. **`singular_boundary_forced_flat8_and_separable`** — Consists of two parts:
   - *Unconditional cone collapse:* proves that every unit-trace vector `v` in `InHildebrandCone` with `v 8 = 0` collapses to `flat8Spectrum = (1/8, ..., 1/8, 0)` of purity `1 / 8`.
   - *Conditional predicate deduction:* for arbitrary predicates `(IsDensity, IsAPPT, IsAS)` on `QutritMatrix` and a spectrum map `sp`, derives `sp ρ = flat8Spectrum ∧ IsAS ρ` for singular `APPT` states (`sp ρ 8 = 0`) under three explicit bridge hypotheses linking `IsDensity` to unit trace, `IsAPPT` to `InHildebrandCone`, and purity `≤ 1 / 8` to `IsAS` (representing Hildebrand's characterization and the Gurvits–Barnum separable ball, whose matrix-level proofs lie outside this Lean package).
3. **`oqp15_two_qutrit_interior_reduction`** — Proves an equivalence between `∀ ρ, IsDensity ρ → IsAPPT ρ → IsAS ρ` and absolute separability of **full-rank `APPT` density matrices** (`InHildebrandCone (sp ρ)` with `0 < sp ρ 8`) whose purity lies strictly between `1 / 8` and `17 / 121` (`1 / 8 < spectrumPurity (sp ρ) < 17 / 121`), under four explicit premises: unit-trace normalization (`htrace`), Hildebrand's cone characterization (`hhild`), the Gurvits–Barnum `1 / 8` purity ball (`hball`), and the **peak-separability premise** `hpeak : ∀ ρ, IsDensity ρ → sp ρ = peakSpectrum → IsAS ρ` (that every density matrix with spectrum `peakSpectrum` is absolutely separable, which is the premise allowing the equivalence to exclude the upper purity endpoint `17 / 121`).
4. **`nonprojector_contact_extreme_rays`** — Proves `IsExtremeRay (contactSpectrum u v)` on `InHildebrandCone` for all `0 < v` and `v ≤ u ≤ 2 * v`. Adopting the convention that *strictly non-projector* excludes affine functions $\alpha I + \beta P$ of orthogonal projectors (which have at most two distinct eigenvalues), `contactSpectrum u v` has three distinct positive levels $(u^2 + 2uv > u^2 > v^2)$ and is strictly non-projector for **`v < u ≤ 2 * v`**, while **`u = v`** is retained as the two-level extreme-ray endpoint $v^2(3,3,3,3,3,3,1,1,1)$ corresponding to $v^2 I_9 + 2 v^2 P$ for a rank-6 orthogonal projector $P$.
5. **`ccnr_and_entanglement_witness_purity_filter`** — Proves two **vector inequalities** for every unit-trace `v` in `InHildebrandCone`:
   - *Quantitative `9 / 11` realignment vector ceiling:* for any vector `r : Fin 9 → ℝ` satisfying the explicit hypotheses `spectrumPurity r = spectrumPurity v` and `1 / 3 ≤ r 0`, one has $\sum_{k=1}^9 r_k \le 9 / 11 < 1$. Srinivasan Arunachalam, Nathaniel Johnston, and Vincent Russo (*"Is absolute separability determined by the partial transpose?"*, Quantum Inf. Comput. 15(7–8):694–720, 2015; `arXiv:1405.5853`) proved that the realignment (CCNR) criterion cannot detect entanglement in any `APPT` state ($\|R(\rho)\|_1 \le 1$ in all dimensions); our vector inequality supplies a quantitative ceiling of `9 / 11` in the two-qutrit case once the matrix realignment properties ($\|R(\rho)\|_F^2 = \operatorname{Tr}(\rho^2)$ and $\sigma_1(R(\rho)) \ge 1/3$) are established outside this declaration.
   - *Witness vector purity bound:* for any vector `w : Fin 9 → ℝ` satisfying the explicit hypotheses `spectrumTrace w = 1` and `spectrumPairing v w < 0`, one has `17 / 32 < spectrumPurity w` (connecting Hermitian entanglement-witness expectation $\operatorname{Tr}(W \rho) < 0$ to negative spectral pairing is a step outside this declaration).

---

## References

- R. Hildebrand, *"Positive partial transpose from spectra"*, Phys. Rev. A **76**, 052325 (2007), Section IV.
- S. Arunachalam, N. Johnston, and V. Russo, *"Is absolute separability determined by the partial transpose?"*, Quantum Inf. Comput. **15**(7–8), 694–720 (2015), `arXiv:1405.5853`.
- L. Gurvits and H. Barnum, *"Largest separable balls around the maximally mixed bipartite quantum state"*, Phys. Rev. A **66**, 062311 (2002).
- O. Krüger and R. F. Werner, *"Open Quantum Problem 15: Separability from spectrum"*, IQOQI Vienna Open Quantum Problems List.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `Oqp15TwoQutritAppt/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `Oqp15TwoQutritAppt/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `Oqp15TwoQutritAppt.lean` — top-level bridge connecting `Oqp15TwoQutritAppt/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
