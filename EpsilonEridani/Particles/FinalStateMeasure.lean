/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import EpsilonEridani.Mathematics.MeasureTheory.Measure.WithDensityExtensions

/-!
# Final states weighted by a squared amplitude

A sum over hadronic final states is an integral over a measure space `(Ω, μ)`, which allows
phase-space integrals and discrete sums. For an amplitude `a : Ω → E`, with `E` the space of the
spin and colour components, `finalStateMeasure μ a` weights the final states by `‖a‖²`. Its images
under kinematic variables are the spectra of the inclusive and diffractive parton densities
(`EpsilonEridani.Particles.Parton.PDF.FinalStateSum`,
`EpsilonEridani.Particles.Parton.Diffractive.Correlator`).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles

open MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- The final states weighted by the squared amplitude, summed over spin and colour. -/
def finalStateMeasure (μ : Measure Ω) (a : Ω → E) : Measure Ω := μ.withDensity fun ω => ‖a ω‖ₑ ^ 2

theorem finalStateMeasure_def (μ : Measure Ω) (a : Ω → E) :
    finalStateMeasure μ a = μ.withDensity fun ω => ‖a ω‖ₑ ^ 2 := (rfl)

theorem finalStateMeasure_absolutelyContinuous (μ : Measure Ω) (a : Ω → E) :
    finalStateMeasure μ a ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- On any set of final states, the weighted final states are absolutely continuous with respect to
the unweighted ones. -/
theorem restrict_finalStateMeasure_absolutelyContinuous (μ : Measure Ω) (a : Ω → E) (S : Set Ω) :
    (finalStateMeasure μ a).restrict S ≪ μ.restrict S :=
  (finalStateMeasure_absolutelyContinuous μ a).restrict S

/-- The weighted final states have finite total weight exactly when the summed squared amplitude is
finite. -/
theorem isFiniteMeasure_finalStateMeasure_iff (μ : Measure Ω) (a : Ω → E) :
    IsFiniteMeasure (finalStateMeasure μ a) ↔ ∫⁻ ω, ‖a ω‖ₑ ^ 2 ∂μ < ∞ := by
  rw [finalStateMeasure_def, isFiniteMeasure_withDensity_iff, lt_top_iff_ne_top]

/-- Restricting the weighted final states to a set is weighting the restricted final states. -/
theorem restrict_finalStateMeasure {μ : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S μ)
    (a : Ω → E) : (finalStateMeasure μ a).restrict S = finalStateMeasure (μ.restrict S) a :=
  restrict_withDensity₀ hS _

section Map

variable {β : Type*} [MeasurableSpace β] {μ : Measure Ω} {a : Ω → E} {v : Ω → β}

/-- The spectrum of a kinematic variable `v` gives a set the summed weight of the final states with
the variable in the set. -/
theorem map_finalStateMeasure_apply (hv : AEMeasurable v μ) {s : Set β} (hs : MeasurableSet s) :
    (finalStateMeasure μ a).map v s = ∫⁻ ω in v ⁻¹' s, ‖a ω‖ₑ ^ 2 ∂μ := by
  rw [Measure.map_apply_of_aemeasurable
      (hv.mono_ac (finalStateMeasure_absolutelyContinuous μ a)) hs, finalStateMeasure_def,
    withDensity_apply₀ _ (hv.nullMeasurable hs)]

/-- The lower integral over the spectrum of `v` is the weighted sum over the final states. -/
theorem lintegral_map_finalStateMeasure (hv : AEMeasurable v μ)
    (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) μ) {f : β → ℝ≥0∞}
    (hf : AEMeasurable f ((finalStateMeasure μ a).map v)) :
    ∫⁻ x, f x ∂(finalStateMeasure μ a).map v = ∫⁻ ω, ‖a ω‖ₑ ^ 2 * f (v ω) ∂μ := by
  have hv' := hv.mono_ac (finalStateMeasure_absolutelyContinuous μ a)
  rw [lintegral_map' hf hv', finalStateMeasure_def]
  exact lintegral_withDensity_eq_lintegral_mul₀' (ha.pow_const 2) (hf.comp_aemeasurable hv')

/-- The integral over the spectrum of `v` is the weighted sum over the final states. -/
theorem integral_map_finalStateMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hv : AEMeasurable v μ) (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) μ) {f : β → F}
    (hf : AEStronglyMeasurable f ((finalStateMeasure μ a).map v)) :
    ∫ x, f x ∂(finalStateMeasure μ a).map v = ∫ ω, ‖a ω‖ ^ 2 • f (v ω) ∂μ := by
  rw [integral_map (hv.mono_ac (finalStateMeasure_absolutelyContinuous μ a)) hf,
    finalStateMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ (ha.pow_const 2)
      (.of_forall fun ω => ENNReal.pow_lt_top eNorm_lt_top)]
  simp

end Map

end EpsilonEridani.Particles
