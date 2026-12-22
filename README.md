# Sharp Purity Ceiling, Non-Projector Extreme Rays, and Singular Boundary Resolution for Open Quantum Problem 15 on Two Qutrits

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization advancing **Open Quantum Problem 15** (*Separability from spectrum*, `APPT ⟹ AS`) on two qutrits ($\mathbb{C}^3 \otimes \mathbb{C}^3$). Proves the sharp purity upper bound $\sum_{k=1}^9 \lambda_k^2 \le 17/121$ with unique peak $\frac{1}{11}(3,1,\dots,1)$ on Hildebrand's two-qutrit `APPT` cone, **unconditionally resolves OQP 15 across the entire singular boundary** ($\lambda_9 = 0 \implies (1/8,\dots,1/8,0) \implies \mathrm{AS}$), constructs a continuous family of non-projector extreme rays, and establishes the `9/11` CCNR ceiling and `> 17/32` witness purity filter.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

- `appt_sharp_purity_bound_and_unique_peak` — sharp purity bound `≤ 17 / 121` and unique peak `(3/11, 1/11, ..., 1/11)`.
- `singular_boundary_forced_flat8_and_separable` — unconditional collapse `λ_9 = 0 ⟹ flat8` and absolute separability across the entire singular boundary.
- `oqp15_two_qutrit_interior_reduction` — exact equivalence reducing two-qutrit `OQP 15` to the strict full-rank annulus `1/8 < Tr(ρ^2) < 17/121`.
- `nonprojector_contact_extreme_rays` — continuous family of non-projector extreme rays of Hildebrand's cone.
- `ccnr_and_entanglement_witness_purity_filter` — `≤ 9/11` CCNR bound and `> 17/32` spectral entanglement witness filter.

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
