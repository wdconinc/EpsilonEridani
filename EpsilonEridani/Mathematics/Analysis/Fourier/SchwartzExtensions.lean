/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Angular frequency for Schwartz Fourier transforms

Mathlib's Fourier transform uses frequency in cycles per unit. These formulas express the
transform and the inverse-transform pairing with the phase in radians. In this normalization
`-i d/ds` acts on the transform `∫ x, exp(i x s) φ x` as multiplication of `φ` by `x`
(`SchwartzMap.hasDerivAt_integral_exp_mul`), and integration by parts moves the derivative to a
function `S` paired with the transform
(`SchwartzMap.integral_integral_exp_mul_smulLeftCLM_mul_eq_mul_deriv`).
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

/-- The transform with phase `exp(i x s)` of a Schwartz function is a Schwartz function. -/
theorem _root_.SchwartzMap.exists_forall_integral_exp_mul_eq (φ : 𝓢(ℝ, ℂ)) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ s : ℝ, ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x = g s :=
  ⟨(2 * (Real.pi : ℂ)) • 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ), fun s => by
      rw [smul_apply, SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply,
        smul_eq_mul, mul_inv_cancel_left₀ (by simp [Real.pi_ne_zero])]⟩

/-- The derivative of the transform with phase `exp(i x s)` is `i` times the transform of
`x φ(x)`. -/
theorem _root_.SchwartzMap.hasDerivAt_integral_exp_mul (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x)
      (Complex.I * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ x) s := by
  have hg : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hx (x : ℝ) : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ x = x • φ x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, Complex.coe_smul]
  have hF (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
      ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x = 𝓕 (φ : ℝ → ℂ) (-s / (2 * Real.pi)) := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_apply_div_two_pi]
    simp only [neg_mul, neg_neg, mul_comm s, mul_comm (φ _)]
  have hd := (Real.hasDerivAt_fourier φ.integrable
    (((SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ).integrable (μ := volume)).congr
      (Filter.Eventually.of_forall hx)) (-s / (2 * Real.pi))).scomp s
    ((hasDerivAt_neg s).div_const (2 * Real.pi))
  simp only [hF]
  refine hd.congr_deriv ?_
  simp only [Real.fourier_eq', smul_eq_mul, Complex.real_smul, ← integral_const_mul, hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Integration by parts against the transform with phase `exp(i x s)`: multiplying the test
function by `x` is `i` times differentiating the function paired with its transform. -/
theorem _root_.SchwartzMap.integral_integral_exp_mul_smulLeftCLM_mul_eq_mul_deriv
    (φ : 𝓢(ℝ, ℂ)) {S S' : ℝ → ℂ}
    (hS : ∀ s, HasDerivAt S (S' s) s)
    (hi : ∀ φ : 𝓢(ℝ, ℂ), Integrable fun s => φ s * S s)
    (hi' : ∀ φ : 𝓢(ℝ, ℂ), Integrable fun s => φ s * S' s) :
    ∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ x) * S s =
      Complex.I * ∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) * S' s := by
  obtain ⟨g, hg⟩ := φ.exists_forall_integral_exp_mul_eq
  obtain ⟨g', hg'⟩ := (SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ => (x : ℂ)) φ).exists_forall_integral_exp_mul_eq
  have hd (s : ℝ) : HasDerivAt g (Complex.I * g' s) s := by
    simpa only [hg, hg'] using φ.hasDerivAt_integral_exp_mul s
  simp only [hg, hg']
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun s _ => hd s) (fun s _ => hS s)
    (hi' g) (by simpa [Pi.mul_def, mul_assoc] using (hi g').const_mul Complex.I) (hi g)
  rw [h]
  simp only [mul_assoc, integral_const_mul]
  rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

end EpsilonEridani
