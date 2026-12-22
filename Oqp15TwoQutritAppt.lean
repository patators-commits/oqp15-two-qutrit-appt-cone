module

public import Oqp15TwoQutritAppt.Defs
public import Oqp15TwoQutritAppt.Core

@[expose] public section

namespace Oqp15TwoQutritAppt

open scoped BigOperators

private def toCoreS (v : Fin 9 → ℝ) : Core.S :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩

private def ofCoreS (s : Core.S) : Fin 9 → ℝ :=
  ![s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h, s.i]

private lemma ofCore_toCore (v : Fin 9 → ℝ) : ofCoreS (toCoreS v) = v := by
  funext k
  fin_cases k <;> rfl

private lemma toCore_ofCore (s : Core.S) : toCoreS (ofCoreS s) = s := by
  cases s
  rfl

private lemma trace_eq_core (v : Fin 9 → ℝ) : spectrumTrace v = Core.mass (toCoreS v) := by
  unfold spectrumTrace Core.mass toCoreS
  simp [Fin.sum_univ_succ]
  ring

private lemma purity_eq_core (v : Fin 9 → ℝ) : spectrumPurity v = Core.purity (toCoreS v) := by
  unfold spectrumPurity Core.purity toCoreS
  simp [Fin.sum_univ_succ]
  ring

private lemma pairing_eq_core (v w : Fin 9 → ℝ) :
    spectrumPairing v w = Core.pairing (toCoreS v) (toCoreS w) := by
  unfold spectrumPairing Core.pairing toCoreS
  simp [Fin.sum_univ_succ]
  ring

private lemma cone_iff_core (v : Fin 9 → ℝ) : InHildebrandCone v ↔ Core.H (toCoreS v) := by
  rfl

private lemma peak_eq_core : toCoreS peakSpectrum = Core.peak := by
  ext <;> rfl

private lemma flat8_eq_core : toCoreS flat8Spectrum = Core.flat8 := by
  ext <;> rfl

private lemma contact_eq_core (u v : ℝ) : toCoreS (contactSpectrum u v) = Core.contactRay u v := by
  ext <;> rfl

theorem appt_sharp_purity_bound_and_unique_peak :
    InHildebrandCone peakSpectrum ∧
    spectrumTrace peakSpectrum = 1 ∧
    spectrumPurity peakSpectrum = 17 / 121 ∧
    ∀ v : Fin 9 → ℝ, InHildebrandCone v → spectrumTrace v = 1 →
      spectrumPurity v ≤ 17 / 121 ∧
      (spectrumPurity v = 17 / 121 ↔ v = peakSpectrum) := by
  have hp := Core.peak_feasible
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cone_iff_core, peak_eq_core]
    exact hp.1
  · rw [trace_eq_core, peak_eq_core]
    exact hp.2.1
  · rw [purity_eq_core, peak_eq_core]
    exact hp.2.2
  · intro v hv ht
    rw [cone_iff_core] at hv
    rw [trace_eq_core] at ht
    refine ⟨?_, ?_⟩
    · rw [purity_eq_core]
      exact Core.purity_bound (toCoreS v) hv ht
    · rw [purity_eq_core]
      rw [Core.unique_peak (toCoreS v) hv ht]
      constructor
      · intro h
        calc v = ofCoreS (toCoreS v) := (ofCore_toCore v).symm
          _ = ofCoreS Core.peak := by rw [h]
          _ = ofCoreS (toCoreS peakSpectrum) := by rw [peak_eq_core]
          _ = peakSpectrum := ofCore_toCore peakSpectrum
      · rintro rfl
        exact peak_eq_core

theorem singular_boundary_forced_flat8_and_separable :
    (∀ v : Fin 9 → ℝ, InHildebrandCone v → spectrumTrace v = 1 → v 8 = 0 →
      v = flat8Spectrum ∧ spectrumPurity v = 1 / 8) ∧
    (∀ (IsDensity IsAPPT IsAS : QutritMatrix → Prop) (sp : QutritMatrix → Fin 9 → ℝ),
      (∀ ρ, IsDensity ρ → spectrumTrace (sp ρ) = 1) →
      (∀ ρ, IsDensity ρ → (IsAPPT ρ ↔ InHildebrandCone (sp ρ))) →
      (∀ ρ, IsDensity ρ → spectrumPurity (sp ρ) ≤ 1 / 8 → IsAS ρ) →
      ∀ ρ, IsDensity ρ → IsAPPT ρ → sp ρ 8 = 0 →
        sp ρ = flat8Spectrum ∧ IsAS ρ) := by
  have hf8 : spectrumPurity flat8Spectrum = 1 / 8 := by
    rw [purity_eq_core, flat8_eq_core]
    exact Core.flat8_feasible.2.2
  have h1 : ∀ v : Fin 9 → ℝ, InHildebrandCone v → spectrumTrace v = 1 → v 8 = 0 →
      v = flat8Spectrum ∧ spectrumPurity v = 1 / 8 := by
    intro v hv ht hz
    rw [cone_iff_core] at hv
    rw [trace_eq_core] at ht
    have hs := Core.singular_qutrit (toCoreS v) hv ht hz
    have hv_eq : v = flat8Spectrum := by
      calc v = ofCoreS (toCoreS v) := (ofCore_toCore v).symm
        _ = ofCoreS Core.flat8 := by rw [hs]
        _ = ofCoreS (toCoreS flat8Spectrum) := by rw [flat8_eq_core]
        _ = flat8Spectrum := ofCore_toCore flat8Spectrum
    exact ⟨hv_eq, by rw [hv_eq, hf8]⟩
  refine ⟨h1, ?_⟩
  intro IsDensity IsAPPT IsAS sp htr hhild hball ρ hd hap hz
  have hc := (hhild ρ hd).mp hap
  obtain ⟨heq, hpur⟩ := h1 (sp ρ) hc (htr ρ hd) hz
  exact ⟨heq, hball ρ hd hpur.le⟩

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
  let F : Core.MatrixFacts IsDensity IsAPPT IsAS (fun ρ => toCoreS (sp ρ)) := {
    traceOne := fun ρ hd => by rw [← trace_eq_core]; exact htrace ρ hd
    hildebrand := fun ρ hd => by rw [← cone_iff_core]; exact hhild ρ hd
    purityBall := fun ρ hd hp => by rw [← purity_eq_core] at hp; exact hball ρ hd hp
    peakSeparable := fun ρ hd hp => by
      apply hpeak ρ hd
      calc sp ρ = ofCoreS (toCoreS (sp ρ)) := (ofCore_toCore (sp ρ)).symm
        _ = ofCoreS Core.peak := by rw [hp]
        _ = ofCoreS (toCoreS peakSpectrum) := by rw [peak_eq_core]
        _ = peakSpectrum := ofCore_toCore peakSpectrum
  }
  have hred := Core.reduce_to_interior F
  refine hred.trans ⟨?_, ?_⟩
  · intro hi ρ hd hc hpos hlo hhi
    rw [cone_iff_core] at hc
    rw [purity_eq_core] at hlo hhi
    exact hi ρ hd hc hpos hlo hhi
  · intro hi ρ hd hc hpos hlo hhi
    rw [← cone_iff_core] at hc
    rw [← purity_eq_core] at hlo hhi
    exact hi ρ hd hc hpos hlo hhi

theorem nonprojector_contact_extreme_rays (u v : ℝ)
    (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    IsExtremeRay (contactSpectrum u v) := by
  have hex := Core.contact_extreme u v hv hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · rw [cone_iff_core, contact_eq_core]
    exact hex.1
  · rw [trace_eq_core, contact_eq_core]
    exact hex.2.1
  · intro y z hy hz hsum
    rw [cone_iff_core] at hy hz
    have hplus : Core.plus (toCoreS y) (toCoreS z) = Core.scale 2 (Core.contactRay u v) := by
      rw [← contact_eq_core]
      ext <;> simp [Core.plus, Core.scale, toCoreS, hsum]
    obtain ⟨t, ht0, hty⟩ := hex.2.2 (toCoreS y) (toCoreS z) hy hz hplus
    rw [← contact_eq_core] at hty
    refine ⟨t, ht0, ?_⟩
    intro k
    fin_cases k
    · exact congrArg Core.S.a hty
    · exact congrArg Core.S.b hty
    · exact congrArg Core.S.c hty
    · exact congrArg Core.S.d hty
    · exact congrArg Core.S.e hty
    · exact congrArg Core.S.f hty
    · exact congrArg Core.S.g hty
    · exact congrArg Core.S.h hty
    · exact congrArg Core.S.i hty

theorem ccnr_and_entanglement_witness_purity_filter
    (v : Fin 9 → ℝ) (hv : InHildebrandCone v) (ht : spectrumTrace v = 1) :
    (∀ r : Fin 9 → ℝ, spectrumPurity r = spectrumPurity v → 1 / 3 ≤ r 0 →
      spectrumTrace r ≤ 9 / 11) ∧
    (∀ w : Fin 9 → ℝ, spectrumTrace w = 1 → spectrumPairing v w < 0 →
      17 / 32 < spectrumPurity w) := by
  rw [cone_iff_core] at hv
  rw [trace_eq_core] at ht
  refine ⟨?_, ?_⟩
  · intro r hpur hmax
    rw [purity_eq_core, purity_eq_core] at hpur
    rw [trace_eq_core]
    exact Core.ccnr_bound (toCoreS v) (toCoreS r) hv ht hpur hmax
  · intro w htw hneg
    rw [trace_eq_core] at htw
    rw [pairing_eq_core] at hneg
    rw [purity_eq_core]
    exact Core.normalized_witness_filter (toCoreS v) (toCoreS w) hv ht htw hneg

end Oqp15TwoQutritAppt
