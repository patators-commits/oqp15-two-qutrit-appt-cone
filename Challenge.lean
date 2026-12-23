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
# Sharp Purity Ceiling, Contact Extreme Rays, and Singular-Cone Collapse on Hildebrand's Two-Qutrit APPT Cone

Standalone statement surface proving on Hildebrand's two-qutrit (`3 × 3`) Absolutely Positive
Partial Transpose (`APPT`) spectral cone (`InHildebrandCone`):
1. The sharp `17 / 121` purity upper bound with unique peak `(3/11, 1/11, ..., 1/11)`.
2. Unconditional flat-spectrum collapse (`v 8 = 0 ⟹ v = (1/8, ..., 1/8, 0)`) on `InHildebrandCone`,
   together with a conditional deduction of `IsAS ρ` for abstract state predicates under explicit
   unit-trace, Hildebrand-cone, and Gurvits–Barnum `1 / 8`-purity-ball hypotheses.
3. Conditional equivalence reducing `IsAPPT ρ ⟹ IsAS ρ` to absolute separability of full-rank
   `APPT` density matrices (`InHildebrandCone (sp ρ)` with `0 < sp ρ 8`) whose purity lies strictly
   between `1 / 8` and `17 / 121`, under those bridge hypotheses plus the explicit
   peak-separability premise `hpeak`.
4. Extremality of `contactSpectrum u v` for `0 < v` and `v ≤ u ≤ 2 * v` (strictly three-level
   non-projector extreme rays for `v < u ≤ 2 * v`, with two-level affine-projector endpoint `u = v`).
5. Vector inequalities giving a quantitative `9 / 11` ceiling (under `spectrumPurity r =
   spectrumPurity v` and `1 / 3 ≤ r 0`, refining Arunachalam–Johnston–Russo's qualitative
   realignment non-detection bound at the vector level) and a `> 17 / 32` witness-vector purity
   bound (under `spectrumTrace w = 1` and `spectrumPairing v w < 0`).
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

/-- **Singular-Cone Flat Collapse (`v 8 = 0 ⟹ flat8`) and Conditional Separability Deduction**:
every unit-trace singular vector (`v 8 = 0`) in `InHildebrandCone` collapses unconditionally to
`flat8Spectrum = (1/8, ..., 1/8, 0)` of purity `1 / 8`, and for any state predicates
`(IsDensity, IsAPPT, IsAS)` and spectrum map `sp` satisfying explicit unit-trace, Hildebrand-cone,
and `1 / 8`-purity-ball bridge hypotheses, every singular `IsAPPT` state satisfies `IsAS ρ`. -/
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

/-- **Conditional Full-Rank APPT Purity-Annulus Reduction**: under explicit hypotheses linking
abstract predicates `(IsDensity, IsAPPT, IsAS)` and `sp` to unit trace (`htrace`), Hildebrand's cone
(`hhild`), the Gurvits–Barnum `1 / 8` purity ball (`hball`), and absolute separability at
`peakSpectrum` (`hpeak`, which excludes the upper purity endpoint `17 / 121`), `IsAPPT ⟹ IsAS` is
equivalent to `IsAS` for all full-rank `APPT` density matrices (`InHildebrandCone (sp ρ)` with
`0 < sp ρ 8`) whose purity lies strictly between `1 / 8` and `17 / 121`. -/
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

/-- **Contact Extreme-Ray Family (`v < u ≤ 2v` Strictly Non-Projector, `u = v` Two-Level Endpoint)**:
for all `0 < v` and `v ≤ u ≤ 2 * v`, `contactSpectrum u v` generates an extreme ray of
`InHildebrandCone` (with three distinct positive levels for `v < u ≤ 2 * v`, excluding affine
functions of orthogonal projectors, and degenerating at `u = v` to a two-level endpoint). -/
theorem nonprojector_contact_extreme_rays (u v : ℝ)
    (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    IsExtremeRay (contactSpectrum u v) := by
  sorry

/-- **Vector-Level `9 / 11` Realignment Ceiling and `> 17 / 32` Witness Purity Filter**: for every
unit-trace `v` in `InHildebrandCone`, any vector `r` satisfying `spectrumPurity r = spectrumPurity v`
and `1 / 3 ≤ r 0` satisfies `∑ k, r k ≤ 9 / 11` (a quantitative two-qutrit vector ceiling relative
to Arunachalam–Johnston–Russo's realignment non-detection result), and any unit-trace vector `w`
satisfying `spectrumPairing v w < 0` satisfies `17 / 32 < spectrumPurity w`. -/
theorem ccnr_and_entanglement_witness_purity_filter
    (v : Fin 9 → ℝ) (hv : InHildebrandCone v) (ht : spectrumTrace v = 1) :
    (∀ r : Fin 9 → ℝ, spectrumPurity r = spectrumPurity v → 1 / 3 ≤ r 0 →
      spectrumTrace r ≤ 9 / 11) ∧
    (∀ w : Fin 9 → ℝ, spectrumTrace w = 1 → spectrumPairing v w < 0 →
      17 / 32 < spectrumPurity w) := by
  sorry

end Oqp15TwoQutritAppt
