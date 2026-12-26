/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions

/-!
# Angular frequency for Schwartz Fourier transforms

Mathlib's Fourier transform uses frequency in cycles per unit. These formulas express the
transform and the inverse-transform pairing with the phase in radians. In this normalisation the
derivative of the inverse-transform pairing is `i` times the pairing of `x φ(x)`, and the pairing is
again a test function.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform SchwartzMap

/-- Composing a Schwartz function with multiplication by `2π` expresses its inverse
Fourier transform with the phase `exp(i x s)` and the Jacobian `1/(2π)`. -/
theorem _root_.SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply
    (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ)) s =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [Real.inner_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_mk0, smul_eq_mul]
  let g (x : ℝ) := Complex.exp (↑(x * s) * Complex.I) * φ x
  convert Measure.integral_comp_mul_left g (2 * Real.pi) using 1
  · simp [g, mul_assoc]
  · simp [g]

/-- At the angular frequency `x₀`, the Fourier transform has phase `exp(-i x₀ s)`. -/
theorem _root_.SchwartzMap.fourier_apply_div_two_pi (φ : 𝓢(ℝ, ℂ)) (x₀ : ℝ) :
    (𝓕 φ) (x₀ / (2 * Real.pi)) =
      ∫ s : ℝ, φ s * Complex.exp (↑(-(x₀ * s)) * Complex.I) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.inner_apply, smul_eq_mul]
  have hfreq : -2 * Real.pi * (s * (x₀ / (2 * Real.pi))) = -(x₀ * s) := by
    field_simp [Real.pi_ne_zero]
  rw [hfreq, mul_comm]

/-- Differentiating the Fourier integral of a Schwartz function with phase `exp(i x s)` multiplies
the function by `i x`. -/
theorem _root_.SchwartzMap.hasDerivAt_integral_cexp_mul_I_mul (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x)
      (Complex.I * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) s := by
  have hxφ : Integrable fun x : ℝ => x • φ x :=
    (φ.integrable_pow_mul volume 1).mono (by fun_prop) (.of_forall fun x => by simp)
  simpa only [smul_eq_mul, Complex.real_smul] using
    Real.hasDerivAt_integral_cexp_mul_I_smul φ.integrable hxφ s

/-- The Fourier integral of a Schwartz function with phase `exp(i x s)` is again a test function in
`s`: its product with any function integrable against all Schwartz functions is integrable. -/
theorem _root_.SchwartzMap.integrable_integral_cexp_mul_I_mul_mul (φ : 𝓢(ℝ, ℂ)) {μ : Measure ℝ}
    {q : ℝ → ℂ} (hq : ∀ χ : 𝓢(ℝ, ℂ), Integrable (fun s => χ s * q s) μ) :
    Integrable (fun s : ℝ => (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) * q s) μ := by
  refine ((hq (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi) (by positivity))) φ))).const_mul (2 * (Real.pi : ℂ))).congr
    (.of_forall fun s => ?_)
  simp only [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_assoc (2 * (Real.pi : ℂ))⁻¹, mul_inv_cancel_left₀ hpi]

end EpsilonEridani
