/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Claude Code
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform from light-cone separation to momentum fraction

A two-field light-cone correlator is the Fourier transform of a bilocal matrix element `P(s)` in
the light-cone separation `s`, with the phase `exp(i x s)` and the measure `ds/(4π)`:

`F(x) = (4π)⁻¹ ∫ ds exp(i x s) P(s)`.

This file defines this transform for an arbitrary profile `P : ℝ → ℂ`, and proves its linearity
and its behaviour under conjugation. The correlators of the individual operators, such as
`GPD.regularQuarkCorrelator`, are its values on their profiles, so that they share one
normalisation and one set of laws.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton

open MeasureTheory
open scoped ComplexConjugate FourierTransform

/-- The Fourier transform of a light-cone profile `P` at the momentum fraction `x`, with the phase
`exp(i x s)` and the measure `ds/(4π)` (`momentumFractionFourier_eq_integral`). It is `(4π)⁻¹` times
the inverse Fourier transform of `P` at `x/(2π)`. -/
def momentumFractionFourier (P : ℝ → ℂ) (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ P (x / (2 * Real.pi))

theorem momentumFractionFourier_def (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier P x = (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ P (x / (2 * Real.pi)) := (rfl)

/-- The transform to momentum fraction as an integral over the light-cone separation. -/
theorem momentumFractionFourier_eq_integral (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier P x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) * P s := by
  rw [momentumFractionFourier_def, Real.fourierInv_div_two_pi]
  simp only [smul_eq_mul, mul_comm x]

/-- The transform of the zero profile vanishes. -/
@[simp]
theorem momentumFractionFourier_zero (x : ℝ) : momentumFractionFourier 0 x = 0 := by
  simp [momentumFractionFourier_eq_integral]

/-- The transform is additive on integrable profiles. -/
theorem momentumFractionFourier_add {P Q : ℝ → ℂ} (hP : Integrable P) (hQ : Integrable Q) (x : ℝ) :
    momentumFractionFourier (P + Q) x =
      momentumFractionFourier P x + momentumFractionFourier Q x := by
  simp only [momentumFractionFourier_def, hP.fourierInv_add hQ, Pi.add_apply, mul_add]

/-- Rescaling a profile rescales its transform. -/
@[simp]
theorem momentumFractionFourier_smul (c : ℂ) (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier (c • P) x = c * momentumFractionFourier P x := by
  simp only [momentumFractionFourier_def, Real.fourierInv_const_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm c]

/-- The transform of the negative of a profile. -/
@[simp]
theorem momentumFractionFourier_neg (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier (-P) x = -momentumFractionFourier P x := by
  simp only [momentumFractionFourier_def, Real.fourierInv_neg, Pi.neg_apply, mul_neg]

/-- The transform of a difference of integrable profiles. -/
theorem momentumFractionFourier_sub {P Q : ℝ → ℂ} (hP : Integrable P) (hQ : Integrable Q) (x : ℝ) :
    momentumFractionFourier (P - Q) x =
      momentumFractionFourier P x - momentumFractionFourier Q x := by
  simp only [momentumFractionFourier_def, hP.fourierInv_sub hQ, Pi.sub_apply, mul_sub]

/-- Conjugating a profile and reflecting the light-cone separation conjugates the transform, at the
same momentum fraction. -/
theorem momentumFractionFourier_eq_conj_of_eq_conj_neg {P Q : ℝ → ℂ}
    (h : ∀ s, Q s = conj (P (-s))) (x : ℝ) :
    momentumFractionFourier Q x = conj (momentumFractionFourier P x) := by
  simp only [momentumFractionFourier_eq_integral, h, map_mul]
  congr 1
  · simp [map_ofNat]
  · apply integral_mul_conj_neg
    intro s
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj,
      Complex.ofReal_neg, neg_mul]

end EpsilonEridani.Particles.Parton
