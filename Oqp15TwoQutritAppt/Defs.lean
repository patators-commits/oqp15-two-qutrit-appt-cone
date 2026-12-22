module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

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

end Oqp15TwoQutritAppt
