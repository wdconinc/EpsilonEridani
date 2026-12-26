/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.Basic
public import EpsilonEridani.QFT.Scattering.Kinematics.TwoBody
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.GeneralizedExtensions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Measurability
import EpsilonEridani.Relativity.Poincare.CausalityExtensions
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.ContinuousAction

/-!
# Two-body phase space

## The rest frame

For nonnegative masses and total energy `M > m₁ + m₂` the two spatial momenta are opposite
and have common norm `√(λ(M²,m₁²,m₂²)) / (2M)`. The remaining variable is a direction
on the unit sphere. The two-body measure is the pushforward of the solid-angle measure scaled by
`|p| / (16π² M)`. The energy disintegration theorem derives this coefficient from the two
one-body weights after eliminating the second spatial momentum by momentum conservation.
The factors of `2π` follow the convention in which each leg contributes `(2π)⁻³` and the
four-momentum constraint contributes `(2π)⁴`.

## A moving frame

For a time-like total momentum `P` of positive energy the two-body measure is the rest-frame measure
at energy `√(P²)`, carried along by the boost from rest to the four-velocity of `P`. The rest-frame
measure is invariant under rotations and spatial reflections, so any other orthochronous
transformation taking `(√(P²), 0)` to `P` gives the same measure. Lorentz covariance follows:
an orthochronous `Λ` carries the measure at `P` to the measure at `Λ P`. The measure depends
measurably on `P` and on the two masses, so it can be integrated over the momentum of an
intermediate state that decays to two bodies, and over the invariant mass of a decay product.

## Main results

* `twoBodyRestMomenta` parametrizes the pair of final momenta by direction.
* `twoBodyRestMeasure` transports the scaled solid-angle measure to the momentum pair.
* `lintegral_twoBodyRestMeasure` expresses integration against the measure as an angular integral.
* `ae_add_eq_and_onShell_twoBodyRestMeasure` gives momentum conservation and both
  nonnegative-energy mass-shell conditions almost everywhere.
* `setLIntegral_Ioi_lintegral_twoBodyRestMeasure` recovers the product of the one-body weights
  on the chart `(p,-p)` by integrating over the total rest energy.
* `twoBodyRestMeasure_apply_univ` and `twoBodyRestMeasure_zero_zero_apply_univ` give the
  total mass above threshold and its value for two massless particles.
* `twoBodyMeasure P m₁ m₂` is the two-body measure at total momentum `P`, and
  `twoBodyMeasure_eq_map_smul_of_isOrthochronous` computes it from any orthochronous transformation
  from the rest frame.
* `measurePreserving_smul_twoBodyMeasure_of_isOrthochronous` is its covariance under orthochronous
  Lorentz transformations.
* `ae_add_eq_and_onShell_twoBodyMeasure` gives momentum conservation and both nonnegative-energy
  mass-shell conditions almost everywhere, and `twoBodyMeasure_apply_univ` the total mass.
* `twoBodyMeasure_eq_smul_map` is the solid-angle form of the measure above threshold, and
  `lintegral_twoBodyMeasure` expresses integration against the measure as an angular integral.
* `measurable_twoBodyMeasure` is joint measurability in the total momentum and the two masses.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics* (1973), for the two-body phase-space formula.
* TauCeti's polar integration theorem `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`
  and square-root derivative `Real.hasDerivAt_sqrt_sq_add`.
* TauCeti's `LinearIsometryEquiv.map_toSphere`, by which a linear isometry preserves the solid-angle
  measure, for the rotation invariance in the rest frame.
* TauCeti's `TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry`, for measurability in the
  total momentum and the masses.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.Kinematics

/-- The momentum formula is jointly measurable in the rest energy and the two masses. -/
@[fun_prop]
theorem measurable_twoBodyMomentum :
    Measurable fun x : ℝ × ℝ × ℝ => twoBodyMomentum x.1 x.2.1 x.2.2 := by
  simp only [twoBodyMomentum_def, kallen_def]
  fun_prop

namespace PhaseSpace

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev Direction := sphere (0 : Spatial) 1

private theorem sqrt_sq_add_sq_pos (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 < √(m ^ 2 + r ^ 2) := by
  positivity

private theorem hasDerivAt_sqrt_sq_add_sq (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => √(m ^ 2 + r ^ 2)) (r / √(m ^ 2 + r ^ 2)) r := by
  simpa only [add_comm] using
    Real.hasDerivAt_sqrt_sq_add (p := m ^ 2) r (by positivity)

/-- The on-shell pair for a rest energy `M` above threshold. The first spatial momentum
points along `u` and the second points in the opposite direction. -/
def twoBodyRestMomenta (M m₁ m₂ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Lorentz.Vector 3 × Lorentz.Vector 3 :=
  let p := twoBodyMomentum M m₁ m₂ • u.val
  (onShellMomentum m₁ p, onShellMomentum m₂ (-p))

/-- The on-shell pair in terms of its common spatial momentum magnitude and direction. -/
theorem twoBodyRestMomenta_def (M m₁ m₂ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twoBodyRestMomenta M m₁ m₂ u =
      (onShellMomentum m₁ (twoBodyMomentum M m₁ m₂ • u.val),
        onShellMomentum m₂ (-(twoBodyMomentum M m₁ m₂ • u.val))) := (rfl)

/-- The pair parametrization is jointly measurable in the rest energy, the two masses and the
direction. -/
@[fun_prop]
theorem measurable_twoBodyRestMomenta :
    Measurable fun x : ℝ × ℝ × ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      twoBodyRestMomenta x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [twoBodyRestMomenta_def, onShellMomentum_def, onShellEnergy_def]
  fun_prop

/-- At fixed rest energy the pair parametrization is measurable in the direction. -/
@[fun_prop]
theorem measurable_twoBodyRestMomenta_left (M m₁ m₂ : ℝ) :
    Measurable (twoBodyRestMomenta M m₁ m₂) := by
  fun_prop

/-- At rest energy `M`, scale the solid-angle measure by `|p| / (16π² M)` and transport
it to the pair of final four-momenta. The measure vanishes at and below threshold. -/
def twoBodyRestMeasure (M m₁ m₂ : ℝ) : Measure (Lorentz.Vector 3 × Lorentz.Vector 3) :=
  if m₁ + m₂ < M then
    ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) •
      (volume : Measure Spatial).toSphere.map (twoBodyRestMomenta M m₁ m₂)
  else 0

/-- The solid-angle representation of the two-body rest-frame measure above threshold. -/
theorem twoBodyRestMeasure_eq_smul_map {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M) :
    twoBodyRestMeasure M m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map (twoBodyRestMomenta M m₁ m₂) :=
  ite_eq_left hM

/-- The phase-space measure is zero at or below threshold. -/
@[simp]
theorem twoBodyRestMeasure_eq_zero_of_le {M m₁ m₂ : ℝ} (hM : M ≤ m₁ + m₂) :
    twoBodyRestMeasure M m₁ m₂ = 0 :=
  ite_eq_right (not_lt.mpr hM)

/-- The phase-space measure is zero at zero rest energy. -/
@[simp]
theorem twoBodyRestMeasure_zero_left (m₁ m₂ : ℝ) : twoBodyRestMeasure 0 m₁ m₂ = 0 := by
  by_cases hM : m₁ + m₂ < 0
  · simp [twoBodyRestMeasure_eq_smul_map hM]
  · exact twoBodyRestMeasure_eq_zero_of_le (not_lt.1 hM)

instance (M m₁ m₂ : ℝ) : IsFiniteMeasure (twoBodyRestMeasure M m₁ m₂) := by
  by_cases hM : m₁ + m₂ < M
  · rw [twoBodyRestMeasure_eq_smul_map hM]
    have := Measure.isFiniteMeasure_map ((volume : Measure Spatial).toSphere)
      (twoBodyRestMomenta M m₁ m₂)
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    infer_instance

/-- The integral of an observable in two-body phase space is its angular integral
at the corresponding momentum magnitude, times the phase-space coefficient. -/
theorem lintegral_twoBodyRestMeasure {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
        ∫⁻ u, F (twoBodyRestMomenta M m₁ m₂ u) ∂(volume : Measure
          (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [twoBodyRestMeasure_eq_smul_map hM, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hF (measurable_twoBodyRestMomenta_left M m₁ m₂)]

/-- Every angular direction gives an on-shell pair whose sum is the prescribed rest momentum. -/
theorem twoBodyRestMomenta_fst_add_snd {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (twoBodyRestMomenta M m₁ m₂ u).1 + (twoBodyRestMomenta M m₁ m₂ u).2 =
      Lorentz.Vector.ofTimeAndSpatial M 0 := by
  have hM' := (add_nonneg h₁ h₂).trans_lt hM
  rw [twoBodyRestMomenta_def]
  simp only [onShellMomentum_def, ← Lorentz.Vector.ofTimeAndSpatial_add, add_neg_cancel,
    onShellEnergy_def, norm_neg,
    TauCeti.norm_smul_of_mem_sphere (twoBodyMomentum_nonneg hM'.le m₁ m₂) u]
  exact congrArg (fun E => Lorentz.Vector.ofTimeAndSpatial E 0)
    (sqrt_add_sqrt_twoBodyMomentum_eq_of_lt h₁ h₂ hM)

/-- The momentum pairs conserving a total momentum `P` and lying on both nonnegative-energy
mass shells form a measurable set. -/
private theorem measurableSet_add_eq_and_onShell (P : Lorentz.Vector 3) (m₁ m₂ : ℝ) :
    MeasurableSet {q : Lorentz.Vector 3 × Lorentz.Vector 3 |
      q.1 + q.2 = P ∧ ⟪q.1, q.1⟫ₘ = m₁ ^ 2 ∧ 0 ≤ q.1.timeComponent ∧
        ⟪q.2, q.2⟫ₘ = m₂ ^ 2 ∧ 0 ≤ q.2.timeComponent} := by
  have hsq : Measurable (fun p : Lorentz.Vector 3 => ⟪p, p⟫ₘ) := by fun_prop
  have htime : Measurable (fun p : Lorentz.Vector 3 => p.timeComponent) := by fun_prop
  exact (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).inter
    ((measurableSet_eq_fun (hsq.comp measurable_fst) measurable_const).inter
      ((measurableSet_le measurable_const (htime.comp measurable_fst)).inter
        ((measurableSet_eq_fun (hsq.comp measurable_snd) measurable_const).inter
          (measurableSet_le measurable_const (htime.comp measurable_snd)))))

/-- Almost every momentum pair in the rest-frame measure conserves momentum and lies on both
nonnegative-energy mass shells. -/
theorem ae_add_eq_and_onShell_twoBodyRestMeasure {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    ∀ᵐ q ∂twoBodyRestMeasure M m₁ m₂,
      q.1 + q.2 = Lorentz.Vector.ofTimeAndSpatial M 0 ∧
        ⟪q.1, q.1⟫ₘ = m₁ ^ 2 ∧ 0 ≤ q.1.timeComponent ∧
        ⟪q.2, q.2⟫ₘ = m₂ ^ 2 ∧ 0 ≤ q.2.timeComponent := by
  by_cases hM : m₁ + m₂ < M
  · rw [twoBodyRestMeasure_eq_smul_map hM]
    refine Measure.ae_smul_measure ((ae_map_iff
      (measurable_twoBodyRestMomenta_left M m₁ m₂).aemeasurable
      (measurableSet_add_eq_and_onShell _ m₁ m₂)).2 ?_) _
    · exact Filter.Eventually.of_forall fun u => ⟨twoBodyRestMomenta_fst_add_snd h₁ h₂ hM u,
        by simp [twoBodyRestMomenta_def, onShellEnergy_nonneg]⟩
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    simp

private theorem lintegral_radialWeight {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal
        (r ^ 2 / (16 * π ^ 2 * √(m₁ ^ 2 + r ^ 2) * √(m₂ ^ 2 + r ^ 2))) * f r) =
      ∫⁻ M in Ioi (m₁ + m₂),
        ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
          f (twoBodyMomentum M m₁ m₂) := by
  rw [← image_sqrt_add_sqrt_sq_Ioi h₁ h₂, lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun r => √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2))
    measurableSet_Ioi (fun r hr =>
      ((hasDerivAt_sqrt_sq_add_sq m₁ hr).add (hasDerivAt_sqrt_sq_add_sq m₂ hr)).hasDerivWithinAt)
    ((strictMonoOn_sqrt_add_sqrt_sq m₁ m₂).mono Ioi_subset_Ici_self).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hE₁ := sqrt_sq_add_sq_pos m₁ hr
  have hE₂ := sqrt_sq_add_sq_pos m₂ hr
  have hr' : 0 < r := hr
  have hd : 0 < r / √(m₁ ^ 2 + r ^ 2) + r / √(m₂ ^ 2 + r ^ 2) := by positivity
  rw [twoBodyMomentum_sqrt_add_sqrt hr, ← mul_assoc, abs_of_pos hd,
    ← ENNReal.ofReal_mul hd.le]
  congr 2
  field_simp [Real.pi_ne_zero, hE₁.ne', hE₂.ne', (add_pos hE₁ hE₂).ne']
  ring

/-- Integrating in the total rest energy gives the weight `d³p / (2E₁) · (2π)⁻² / (2E₂)`
on the chart `(p,-p)` obtained by spatial momentum conservation. -/
theorem setLIntegral_Ioi_lintegral_twoBodyRestMeasure {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ M in Ioi (m₁ + m₂), (∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂)) =
      ∫⁻ p, ENNReal.ofReal (((2 * π) ^ 2 * (2 * onShellEnergy m₂ (-p)))⁻¹) *
        F (onShellMomentum m₁ p, onShellMomentum m₂ (-p))
          ∂(oneBodyMeasure (d := 3) m₁) := by
  let G (M : ℝ) (u : Direction) :=
    ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
      F (twoBodyRestMomenta M m₁ m₂ u)
  have hG : Measurable (fun x : ℝ × Direction => G x.1 x.2) := by
    have hcoeff : Measurable (fun M => ENNReal.ofReal
        (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M))) := by fun_prop
    exact (hcoeff.comp measurable_fst).mul (hF.comp (by fun_prop))
  have hangular (M : ℝ) (hM : M ∈ Ioi (m₁ + m₂)) :
      ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ = ∫⁻ u, G M u ∂(volume : Measure Spatial).toSphere := by
    rw [lintegral_twoBodyRestMeasure hM hF]
    exact (lintegral_const_mul _ (hF.comp (measurable_twoBodyRestMomenta_left M m₁ m₂))).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi hangular, ← lintegral_prod _ hG.aemeasurable,
    lintegral_prod_symm _ hG.aemeasurable, lintegral_oneBodyMeasure,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure Spatial))
      (by fun_prop)]
  refine lintegral_congr fun u => ?_
  simp only [G, twoBodyRestMomenta_def]
  rw [← lintegral_radialWeight h₁ h₂
    (fun r => F (onShellMomentum m₁ (r • u.val), onShellMomentum m₂ (-(r • u.val))))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, onShellEnergy_def, norm_neg,
    TauCeti.norm_smul_of_mem_sphere hr.le u]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_mul (by
      have := sqrt_sq_add_sq_pos m₁ hr
      positivity)]
  congr 2
  field_simp [Real.pi_ne_zero, (sqrt_sq_add_sq_pos m₁ hr).ne', (sqrt_sq_add_sq_pos m₂ hr).ne']
  ring

/-- The total two-body phase space above threshold is the angular weight times `4π`. -/
theorem twoBodyRestMeasure_apply_univ {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M) :
    twoBodyRestMeasure M m₁ m₂ univ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (4 * π * M)) := by
  rw [twoBodyRestMeasure_eq_smul_map hM, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_twoBodyRestMomenta_left M m₁ m₂) MeasurableSet.univ,
    preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3),
    ← ENNReal.ofReal_mul' (by positivity)]
  congr 1
  by_cases h : M = 0
  · simp [h]
  · field_simp
    ring

/-- In the massless case the integrated two-body phase space is `1 / (8π)`. -/
theorem twoBodyRestMeasure_zero_zero_apply_univ {M : ℝ} (hM : 0 < M) :
    twoBodyRestMeasure M 0 0 univ = ENNReal.ofReal (1 / (8 * π)) := by
  rw [twoBodyRestMeasure_apply_univ (by simpa using hM), twoBodyMomentum_zero_zero]
  congr 1
  field_simp
  norm_num

/-! ### Rotation invariance in the rest frame -/

/-- A Lorentz transformation with time-time entry `1`, a rotation or a spatial reflection, preserves
the two-body measure in the rest frame. -/
theorem measurePreserving_smul_twoBodyRestMeasure_of_timeComponent_eq_one {Λ : LorentzGroup 3}
    (hΛ : Λ.val (Sum.inl 0) (Sum.inl 0) = 1) (M m₁ m₂ : ℝ) :
    MeasurePreserving (fun q : Lorentz.Vector 3 × Lorentz.Vector 3 => Λ • q)
      (twoBodyRestMeasure M m₁ m₂) (twoBodyRestMeasure M m₁ m₂) := by
  by_cases hM : m₁ + m₂ < M
  swap
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    exact ⟨measurable_const_smul Λ, Measure.map_zero _⟩
  let L := LorentzGroup.spatialLinearIsometryEquiv hΛ
  let g : Direction → Direction := Subtype.map L fun x hx => by simpa using hx
  have hg : Measurable g := L.continuous.measurable.subtype_map _
  have hsemi : Function.Semiconj (twoBodyRestMomenta M m₁ m₂) g (Λ • ·) := by
    intro u
    simp only [twoBodyRestMomenta_def, Prod.smul_mk,
      smul_onShellMomentum_of_timeComponent_eq_one hΛ, map_neg, map_smul, g, L, Subtype.map_coe]
  have hsphere : (volume : Measure Spatial).toSphere.map g =
      (volume : Measure Spatial).toSphere := by
    rw [L.map_toSphere, L.measurePreserving.map_eq]
  rw [twoBodyRestMeasure_eq_smul_map hM]
  exact (((measurable_twoBodyRestMomenta_left M m₁ m₂).measurePreserving _).of_semiconj
    ⟨hg, hsphere⟩ hsemi (measurable_const_smul Λ)).smul_measure _

/-! ### The two-body measure at a time-like total momentum -/

/-- The two-body phase-space measure at total momentum `P`, for final masses `m₁` and `m₂`: the
rest-frame measure at energy `√(P²)`, carried by the boost from rest to the four-velocity of `P`.
It is zero unless `P` is time-like with positive energy. -/
def twoBodyMeasure (P : Lorentz.Vector 3) (m₁ m₂ : ℝ) :
    Measure (Lorentz.Vector 3 × Lorentz.Vector 3) :=
  if 0 < ⟪P, P⟫ₘ ∧ 0 < P.timeComponent then
    (twoBodyRestMeasure √⟪P, P⟫ₘ m₁ m₂).map (LorentzGroup.generalizedBoost 0 P.velocity • ·)
  else 0

/-- The two-body measure of a total momentum of positive energy is the boosted rest-frame measure.
Both are zero when the total momentum is not time-like. -/
theorem twoBodyMeasure_eq_map_generalizedBoost {P : Lorentz.Vector 3}
    (hP0 : 0 < P.timeComponent) (m₁ m₂ : ℝ) :
    twoBodyMeasure P m₁ m₂ = (twoBodyRestMeasure √⟪P, P⟫ₘ m₁ m₂).map
      (LorentzGroup.generalizedBoost 0 P.velocity • ·) := by
  by_cases hPP : 0 < ⟪P, P⟫ₘ
  · exact ite_eq_left ⟨hPP, hP0⟩
  · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hPP), twoBodyRestMeasure_zero_left, Measure.map_zero]
    exact ite_eq_right fun h => hPP h.1

/-- The solid-angle representation of the two-body measure above threshold: the scaled solid-angle
measure, transported along the boosted rest-frame pairs. -/
theorem twoBodyMeasure_eq_smul_map {P : Lorentz.Vector 3} (hP0 : 0 < P.timeComponent)
    {m₁ m₂ : ℝ} (hP : m₁ + m₂ < √⟪P, P⟫ₘ) :
    twoBodyMeasure P m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (16 * π ^ 2 * √⟪P, P⟫ₘ)) •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map fun u =>
          LorentzGroup.generalizedBoost 0 P.velocity • twoBodyRestMomenta √⟪P, P⟫ₘ m₁ m₂ u := by
  rw [twoBodyMeasure_eq_map_generalizedBoost hP0, twoBodyRestMeasure_eq_smul_map hP,
    Measure.map_smul _ (measurable_const_smul _).aemeasurable,
    Measure.map_map (measurable_const_smul _) (measurable_twoBodyRestMomenta_left ..),
    Function.comp_def]

/-- The two-body measure vanishes unless the total momentum is time-like with positive energy. -/
@[simp]
theorem twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone {P : Lorentz.Vector 3}
    (hP : P ∉ Lorentz.Vector.interiorFutureLightCone 0) (m₁ m₂ : ℝ) : twoBodyMeasure P m₁ m₂ = 0 :=
  ite_eq_right (mt Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.2 hP)

/-- The two-body measure vanishes at and below the threshold `√(P²) = m₁ + m₂`. -/
@[simp]
theorem twoBodyMeasure_eq_zero_of_le {P : Lorentz.Vector 3} {m₁ m₂ : ℝ}
    (hP : √⟪P, P⟫ₘ ≤ m₁ + m₂) : twoBodyMeasure P m₁ m₂ = 0 := by
  by_cases h : P ∈ Lorentz.Vector.interiorFutureLightCone 0
  · replace h := Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 h
    rw [twoBodyMeasure_eq_map_generalizedBoost h.2, twoBodyRestMeasure_eq_zero_of_le hP,
      Measure.map_zero]
  · exact twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone h m₁ m₂

instance (P : Lorentz.Vector 3) (m₁ m₂ : ℝ) : IsFiniteMeasure (twoBodyMeasure P m₁ m₂) := by
  by_cases h : P ∈ Lorentz.Vector.interiorFutureLightCone 0
  · replace h := Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 h
    rw [twoBodyMeasure_eq_map_generalizedBoost h.2]
    infer_instance
  · rw [twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone h]
    infer_instance

/-- Two Lorentz transformations that agree on a rest vector `(M, 0)` with `M ≠ 0` carry the
rest-frame measure to the same measure: they differ by a rotation or reflection. -/
private theorem map_smul_twoBodyRestMeasure_congr {A B : LorentzGroup 3} {M : ℝ} (hM : M ≠ 0)
    (h : A • (Lorentz.Vector.ofTimeAndSpatial M 0 : Lorentz.Vector 3) =
      B • Lorentz.Vector.ofTimeAndSpatial M 0) (m₁ m₂ : ℝ) :
    (twoBodyRestMeasure M m₁ m₂).map (A • ·) = (twoBodyRestMeasure M m₁ m₂).map (B • ·) := by
  have hR : (B⁻¹ * A).val (Sum.inl 0) (Sum.inl 0) = 1 := by
    rw [← LorentzGroup.toVector_eq_basis_iff_timeComponent_eq_one, LorentzGroup.toVector, mul_smul,
      inv_smul_eq_iff]
    rw [Lorentz.Vector.ofTimeAndSpatial_zero_right, smul_comm A, smul_comm B] at h
    exact (smul_right_inj hM).1 h
  have hcomp : (fun q : Lorentz.Vector 3 × Lorentz.Vector 3 => A • q) =
      (B • ·) ∘ ((B⁻¹ * A) • ·) := by
    funext q
    simp [← mul_smul]
  rw [hcomp, ← Measure.map_map (measurable_const_smul B) (measurable_const_smul _),
    (measurePreserving_smul_twoBodyRestMeasure_of_timeComponent_eq_one hR M m₁ m₂).map_eq]

/-- The two-body measure at `P = Λ (M, 0)`, with `M > 0` and `Λ` orthochronous, is the image under
`Λ` of the rest-frame measure at energy `M`. The choice of `Λ` does not matter. -/
theorem twoBodyMeasure_eq_map_smul_of_isOrthochronous {Λ : LorentzGroup 3}
    (hΛ : LorentzGroup.IsOrthochronous Λ) {M : ℝ} (hM : 0 < M) (m₁ m₂ : ℝ) :
    twoBodyMeasure (Λ • Lorentz.Vector.ofTimeAndSpatial M 0) m₁ m₂ =
      (twoBodyRestMeasure M m₁ m₂).map (Λ • ·) := by
  have hsq : ⟪(Lorentz.Vector.ofTimeAndSpatial M 0 : Lorentz.Vector 3),
      Lorentz.Vector.ofTimeAndSpatial M 0⟫ₘ = M ^ 2 := by
    simp [Lorentz.Vector.minkowskiProduct_self_eq_sq_sub]
  have hP := Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 <|
    (Lorentz.Vector.smul_mem_interiorFutureLightCone_zero_iff hΛ).2 <|
      Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.2
        ⟨by rw [hsq]; positivity, by simpa using hM⟩
  have hboost := LorentzGroup.generalizedBoost_zero_velocity_smul hP.1 hP.2
  have hroot : √⟪Λ • (Lorentz.Vector.ofTimeAndSpatial M 0 : Lorentz.Vector 3),
      Λ • Lorentz.Vector.ofTimeAndSpatial M 0⟫ₘ = M := by
    rw [Lorentz.Vector.minkowskiProduct_invariant, hsq, Real.sqrt_sq hM.le]
  rw [twoBodyMeasure_eq_map_generalizedBoost hP.2, hroot]
  rw [hroot] at hboost
  exact map_smul_twoBodyRestMeasure_congr hM.ne' hboost m₁ m₂

/-- For total momentum `(M, 0)` with `M > 0` the two-body measure is the rest-frame measure. -/
@[simp]
theorem twoBodyMeasure_ofTimeAndSpatial_zero {M : ℝ} (hM : 0 < M) (m₁ m₂ : ℝ) :
    twoBodyMeasure (Lorentz.Vector.ofTimeAndSpatial M 0) m₁ m₂ = twoBodyRestMeasure M m₁ m₂ := by
  simpa using twoBodyMeasure_eq_map_smul_of_isOrthochronous LorentzGroup.id_isOrthochronous hM m₁ m₂

/-- **Lorentz covariance.** An orthochronous Lorentz transformation `Λ` carries the two-body
measure at total momentum `P` to the two-body measure at total momentum `Λ P`. -/
theorem measurePreserving_smul_twoBodyMeasure_of_isOrthochronous {Λ : LorentzGroup 3}
    (hΛ : LorentzGroup.IsOrthochronous Λ) (P : Lorentz.Vector 3) (m₁ m₂ : ℝ) :
    MeasurePreserving (fun q : Lorentz.Vector 3 × Lorentz.Vector 3 => Λ • q)
      (twoBodyMeasure P m₁ m₂) (twoBodyMeasure (Λ • P) m₁ m₂) := by
  refine ⟨measurable_const_smul Λ, ?_⟩
  by_cases h : P ∈ Lorentz.Vector.interiorFutureLightCone 0
  · replace h := Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 h
    have hB := LorentzGroup.generalizedBoost_isOrthochronous 0 P.velocity
    have hP : Λ • P = (Λ * LorentzGroup.generalizedBoost 0 P.velocity) •
        Lorentz.Vector.ofTimeAndSpatial √⟪P, P⟫ₘ 0 := by
      rw [mul_smul, LorentzGroup.generalizedBoost_zero_velocity_smul h.1 h.2]
    rw [hP, twoBodyMeasure_eq_map_smul_of_isOrthochronous (LorentzGroup.isOrthochronous_mul hΛ hB)
      (Real.sqrt_pos.2 h.1), twoBodyMeasure_eq_map_generalizedBoost h.2,
      Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
    congr 1
    funext q
    exact (mul_smul _ _ q).symm
  · have h' := mt (Lorentz.Vector.smul_mem_interiorFutureLightCone_zero_iff hΛ).1 h
    rw [twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone h,
      twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone h', Measure.map_zero]

/-- Almost every pair of momenta in the two-body measure adds up to the total momentum and lies
on both nonnegative-energy mass shells. -/
theorem ae_add_eq_and_onShell_twoBodyMeasure {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (P : Lorentz.Vector 3) :
    ∀ᵐ q ∂twoBodyMeasure P m₁ m₂,
      q.1 + q.2 = P ∧ ⟪q.1, q.1⟫ₘ = m₁ ^ 2 ∧ 0 ≤ q.1.timeComponent ∧
        ⟪q.2, q.2⟫ₘ = m₂ ^ 2 ∧ 0 ≤ q.2.timeComponent := by
  by_cases h : P ∈ Lorentz.Vector.interiorFutureLightCone 0
  · replace h := Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 h
    rw [twoBodyMeasure_eq_map_generalizedBoost h.2]
    refine (ae_map_iff (measurable_const_smul _).aemeasurable
      (measurableSet_add_eq_and_onShell P m₁ m₂)).2 ?_
    · filter_upwards [ae_add_eq_and_onShell_twoBodyRestMeasure (M := √⟪P, P⟫ₘ) h₁ h₂] with q hq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, hq.1,
          LorentzGroup.generalizedBoost_zero_velocity_smul h.1 h.2]
      · rw [Prod.smul_fst, Lorentz.Vector.minkowskiProduct_invariant, hq.2.1]
      · rw [Prod.smul_fst]
        exact Lorentz.Vector.timeComponent_smul_nonneg_of_isOrthochronous_of_causallyFollows_zero
          (LorentzGroup.generalizedBoost_isOrthochronous 0 P.velocity)
          (Lorentz.Vector.causallyFollows_zero_iff.2 ⟨by rw [hq.2.1]; positivity, hq.2.2.1⟩)
      · rw [Prod.smul_snd, Lorentz.Vector.minkowskiProduct_invariant, hq.2.2.2.1]
      · rw [Prod.smul_snd]
        exact Lorentz.Vector.timeComponent_smul_nonneg_of_isOrthochronous_of_causallyFollows_zero
          (LorentzGroup.generalizedBoost_isOrthochronous 0 P.velocity)
          (Lorentz.Vector.causallyFollows_zero_iff.2
            ⟨by rw [hq.2.2.2.1]; positivity, hq.2.2.2.2⟩)
  · simp [h]

/-- The total mass of the two-body measure above threshold, `p / (4π √(P²))` with `p` the
rest-frame momentum `twoBodyMomentum`, depends on the total momentum only through its invariant
mass. -/
theorem twoBodyMeasure_apply_univ {P : Lorentz.Vector 3} (hP0 : 0 < P.timeComponent)
    {m₁ m₂ : ℝ} (hP : m₁ + m₂ < √⟪P, P⟫ₘ) :
    twoBodyMeasure P m₁ m₂ univ =
      ENNReal.ofReal (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (4 * π * √⟪P, P⟫ₘ)) := by
  rw [twoBodyMeasure_eq_map_generalizedBoost hP0,
    Measure.map_apply (measurable_const_smul _) MeasurableSet.univ, preimage_univ,
    twoBodyRestMeasure_apply_univ hP]

/-- The integral of an observable against the two-body measure at a total momentum of positive
energy above threshold is its angular integral over the boosted rest-frame pairs, times the
phase-space coefficient. -/
theorem lintegral_twoBodyMeasure {P : Lorentz.Vector 3} (hP0 : 0 < P.timeComponent)
    {m₁ m₂ : ℝ} (hP : m₁ + m₂ < √⟪P, P⟫ₘ)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyMeasure P m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (16 * π ^ 2 * √⟪P, P⟫ₘ)) *
        ∫⁻ u, F (LorentzGroup.generalizedBoost 0 P.velocity •
          twoBodyRestMomenta √⟪P, P⟫ₘ m₁ m₂ u) ∂(volume : Measure
            (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [twoBodyMeasure_eq_map_generalizedBoost hP0, lintegral_map hF (measurable_const_smul _)]
  exact lintegral_twoBodyRestMeasure hP (hF.comp (measurable_const_smul _))

/-- The two-body measure depends measurably on the total momentum and the two masses, jointly. -/
@[fun_prop]
theorem measurable_twoBodyMeasure :
    Measurable fun x : Lorentz.Vector 3 × ℝ × ℝ => twoBodyMeasure x.1 x.2.1 x.2.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hsq : Measurable fun x : Lorentz.Vector 3 × ℝ × ℝ => ⟪x.1, x.1⟫ₘ := by fun_prop
  have htime : Measurable fun x : Lorentz.Vector 3 × ℝ × ℝ => x.1.timeComponent := by fun_prop
  have hmass : Measurable fun x : Lorentz.Vector 3 × ℝ × ℝ => x.2.1 + x.2.2 := by fun_prop
  let F (x : Lorentz.Vector 3 × ℝ × ℝ) (u : Direction) : Lorentz.Vector 3 × Lorentz.Vector 3 :=
    LorentzGroup.generalizedBoost 0 x.1.velocity • twoBodyRestMomenta √⟪x.1, x.1⟫ₘ x.2.1 x.2.2 u
  have hF : Measurable (Function.uncurry F) := by
    have hq : Measurable fun y : (Lorentz.Vector 3 × ℝ × ℝ) × Direction =>
        twoBodyRestMomenta √⟪y.1.1, y.1.1⟫ₘ y.1.2.1 y.1.2.2 y.2 := by fun_prop
    have hv : Measurable fun y : (Lorentz.Vector 3 × ℝ × ℝ) × Direction => y.1.1.velocity := by
      fun_prop
    exact (measurable_const.generalizedBoost_smul hv hq.fst).prodMk
      (measurable_const.generalizedBoost_smul hv hq.snd)
  have hvalue (x : Lorentz.Vector 3 × ℝ × ℝ) : twoBodyMeasure x.1 x.2.1 x.2.2 s =
      if (0 < ⟪x.1, x.1⟫ₘ ∧ 0 < x.1.timeComponent) ∧ x.2.1 + x.2.2 < √⟪x.1, x.1⟫ₘ then
        ENNReal.ofReal
            (twoBodyMomentum √⟪x.1, x.1⟫ₘ x.2.1 x.2.2 / (16 * π ^ 2 * √⟪x.1, x.1⟫ₘ)) *
          (volume : Measure Spatial).toSphere.map (F x) s else 0 := by
    split_ifs with h
    · rw [twoBodyMeasure_eq_smul_map h.1.2 h.2, smul_apply, smul_eq_mul]
    · by_cases hP : x.1 ∈ Lorentz.Vector.interiorFutureLightCone 0
      · rw [twoBodyMeasure_eq_zero_of_le (not_lt.1 fun hm =>
          h ⟨Lorentz.Vector.mem_interiorFutureLightCone_zero_iff.1 hP, hm⟩), zero_apply]
      · rw [twoBodyMeasure_eq_zero_of_notMem_interiorFutureLightCone hP, zero_apply]
  simp only [hvalue]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((measurableSet_lt measurable_const hsq).inter
      (measurableSet_lt measurable_const htime)).inter (measurableSet_lt hmass hsq.sqrt)
  · exact Measurable.mul (by fun_prop) ((Measure.measurable_coe hs).comp
      (TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hF))

end PhaseSpace
end EpsilonEridani.QFT.Scattering.Kinematics
