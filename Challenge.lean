module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp Purity Ceiling, Extreme Rays, and Singular Boundary Resolution for Open Quantum Problem 15 on Two Qutrits

Standalone statement surface formalizing the sharp `17 / 121` purity upper bound with unique peak
`(3/11, 1/11, ..., 1/11)` on Hildebrand's two-qutrit Absolutely Positive Partial Transpose (`APPT`)
spectral cone, the unconditional resolution of Open Quantum Problem 15 (`APPT ⟹ AS`) across the
entire singular boundary (`λ_9 = 0`), continuous non-projector extreme rays, and CCNR / witness
purity filters.
-/

namespace Oqp15TwoQutritAppt

open scoped BigOperators

def SortedSpectrum (v : Fin 9 → ℝ) : Prop :=
  v 1 ≤ v 0 ∧ v 2 ≤ v 1 ∧ v 3 ≤ v 2 ∧
  v 4 ≤ v 3 ∧ v 5 ≤ v 4 ∧ v 6 ≤ v 5 ∧
  v 7 ≤ v 6 ∧ v 8 ≤ v 7 ∧ 0 ≤ v 8

def spectrumTrace (v : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, v k

def spectrumPurity (v : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, (v k) ^ 2

def spectrumPairing (v w : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, v k * w k

def hildebrandForm (a b c x y z u1 u2 u3 : ℝ) : ℝ :=
  a * u1 ^ 2 + b * u2 ^ 2 + c * u3 ^ 2 -
  x * u1 * u2 - y * u1 * u3 - z * u2 * u3

def InHildebrandCone (v : Fin 9 → ℝ) : Prop :=
  SortedSpectrum v ∧
  (∀ u1 u2 u3 : ℝ,
    0 ≤ hildebrandForm (v 8) (v 6) (v 3) (v 0 - v 7) (v 1 - v 5) (v 2 - v 4) u1 u2 u3) ∧
  (∀ u1 u2 u3 : ℝ,
    0 ≤ hildebrandForm (v 8) (v 5) (v 3) (v 0 - v 7) (v 1 - v 6) (v 2 - v 4) u1 u2 u3)

noncomputable def peakSpectrum : Fin 9 → ℝ :=
  ![3 / 11, 1 / 11, 1 / 11, 1 / 11, 1 / 11, 1 / 11, 1 / 11, 1 / 11, 1 / 11]

noncomputable def flat8Spectrum : Fin 9 → ℝ :=
  ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 0]

def contactSpectrum (u v : ℝ) : Fin 9 → ℝ :=
  ![u ^ 2 + 2 * u * v, u ^ 2 + 2 * u * v, u ^ 2 + 2 * u * v,
    u ^ 2 + 2 * u * v, u ^ 2 + 2 * u * v, u ^ 2 + 2 * u * v,
    u ^ 2, u ^ 2, v ^ 2]

def IsExtremeRay (s : Fin 9 → ℝ) : Prop :=
  InHildebrandCone s ∧ 0 < spectrumTrace s ∧
  ∀ y z : Fin 9 → ℝ, InHildebrandCone y → InHildebrandCone z →
    (∀ k : Fin 9, y k + z k = 2 * s k) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ k : Fin 9, y k = t * s k

abbrev QutritMatrix := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ


/-- **Sharp Two-Qutrit APPT Purity Ceiling (`17 / 121`) and Unique Peak**: every unit-trace
spectrum `v` in Hildebrand's two-qutrit `APPT` cone satisfies `∑ k, (v k)^2 ≤ 17 / 121`, with
equality if and only if `v = (3/11, 1/11, ..., 1/11)`. -/
theorem appt_sharp_purity_bound_and_unique_peak :
    InHildebrandCone peakSpectrum ∧
    spectrumTrace peakSpectrum = 1 ∧
    spectrumPurity peakSpectrum = 17 / 121 ∧
    ∀ v : Fin 9 → ℝ, InHildebrandCone v → spectrumTrace v = 1 →
      spectrumPurity v ≤ 17 / 121 ∧
      (spectrumPurity v = 17 / 121 ↔ v = peakSpectrum) := by
  sorry

/-- **Singular Boundary Resolution of Two-Qutrit OQP 15 (`λ_9 = 0 ⟹ flat8 ⟹ AS`)**: every
unit-trace singular spectrum (`v 8 = 0`) in Hildebrand's two-qutrit `APPT` cone collapses to
`flat8Spectrum = (1/8, ..., 1/8, 0)` of purity `1 / 8`, and consequently every singular two-qutrit
`APPT` density matrix is Absolutely Separable (`IsAS ρ`) via the Gurvits–Barnum separable ball. -/
theorem singular_boundary_forced_flat8_and_separable :
    (∀ v : Fin 9 → ℝ, InHildebrandCone v → spectrumTrace v = 1 → v 8 = 0 →
      v = flat8Spectrum ∧ spectrumPurity v = 1 / 8) ∧
    (∀ (IsDensity IsAPPT IsAS : QutritMatrix → Prop) (sp : QutritMatrix → Fin 9 → ℝ),
      (∀ ρ, IsDensity ρ → spectrumTrace (sp ρ) = 1) →
      (∀ ρ, IsDensity ρ → (IsAPPT ρ ↔ InHildebrandCone (sp ρ))) →
      (∀ ρ, IsDensity ρ → spectrumPurity (sp ρ) ≤ 1 / 8 → IsAS ρ) →
      ∀ ρ, IsDensity ρ → IsAPPT ρ → sp ρ 8 = 0 →
        sp ρ = flat8Spectrum ∧ IsAS ρ) := by
  sorry

/-- **Exact Interior Annulus Reduction of Two-Qutrit OQP 15**: given Hildebrand's `APPT` spectral
characterization, the Gurvits–Barnum `1 / 8` purity ball, and absolute separability at `peakSpectrum`,
full two-qutrit `APPT ⟹ AS` is equivalent to absolute separability on the strict full-rank purity
annulus `0 < λ_9` and `1 / 8 < Tr(ρ^2) < 17 / 121`. -/
theorem oqp15_two_qutrit_interior_reduction
    (IsDensity IsAPPT IsAS : QutritMatrix → Prop) (sp : QutritMatrix → Fin 9 → ℝ)
    (htrace : ∀ ρ, IsDensity ρ → spectrumTrace (sp ρ) = 1)
    (hhild : ∀ ρ, IsDensity ρ → (IsAPPT ρ ↔ InHildebrandCone (sp ρ)))
    (hball : ∀ ρ, IsDensity ρ → spectrumPurity (sp ρ) ≤ 1 / 8 → IsAS ρ)
    (hpeak : ∀ ρ, IsDensity ρ → sp ρ = peakSpectrum → IsAS ρ) :
    (∀ ρ, IsDensity ρ → IsAPPT ρ → IsAS ρ) ↔
      (∀ ρ, IsDensity ρ → InHildebrandCone (sp ρ) →
        0 < sp ρ 8 → 1 / 8 < spectrumPurity (sp ρ) → spectrumPurity (sp ρ) < 17 / 121 →
        IsAS ρ) := by
  sorry

/-- **Continuous Family of Non-Projector Contact Extreme Rays**: for all `0 < v` and `v ≤ u ≤ 2 * v`,
`contactSpectrum u v` generates an extreme ray of Hildebrand's two-qutrit `APPT` cone. -/
theorem nonprojector_contact_extreme_rays (u v : ℝ)
    (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    IsExtremeRay (contactSpectrum u v) := by
  sorry

/-- **CCNR Realignment Ceiling (`9 / 11`) and Entanglement Witness Purity Filter (`> 17 / 32`)**:
every unit-trace `APPT` spectrum forces `∑ k, r k ≤ 9 / 11` for any realignment singular-value
vector `r` with `∑ k, (r k)^2 = ∑ k, (v k)^2` and `1 / 3 ≤ r 0`, and forces `17 / 32 < ∑ k, (w k)^2`
for every unit-trace witness spectrum `w` achieving `∑ k, v k * w k < 0`. -/
theorem ccnr_and_entanglement_witness_purity_filter
    (v : Fin 9 → ℝ) (hv : InHildebrandCone v) (ht : spectrumTrace v = 1) :
    (∀ r : Fin 9 → ℝ, spectrumPurity r = spectrumPurity v → 1 / 3 ≤ r 0 →
      spectrumTrace r ≤ 9 / 11) ∧
    (∀ w : Fin 9 → ℝ, spectrumTrace w = 1 → spectrumPairing v w < 0 →
      17 / 32 < spectrumPurity w) := by
  sorry

end Oqp15TwoQutritAppt
