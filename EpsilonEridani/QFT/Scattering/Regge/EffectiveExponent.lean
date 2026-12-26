/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The effective exponent of a function of the momentum loss

The dependence of a diffractive cross section on the momentum loss `ξ` of the target is reported as
a power of `1/ξ`. A function that is not an exact power still has a local exponent at each `ξ`: the
derivative of its logarithm with respect to `log (1/ξ)`, where the function is differentiable and
does not vanish. This file defines it as `effectiveExponent f ξ = -(ξ f'(ξ) / f(ξ))`, which by the
conventions for `deriv` and division is zero where `f` vanishes or is not differentiable, and proves
that

* the exact power `(1/ξ) ^ p` has effective exponent `p` at every `ξ > 0`
  (`effectiveExponent_inv_rpow`);
* where `f` is differentiable and non-zero at `ξ > 0`, it is the derivative of `L ↦ log f(e^{-L})`
  at `L = log (1/ξ)` (`hasDerivAt_log_comp_exp_neg`);
* a non-zero constant factor does not change it (`effectiveExponent_const_mul`,
  `effectiveExponent_mul_const`).
-/

public section

noncomputable section

open Filter Topology

namespace EpsilonEridani.QFT.Scattering.Regge

/-- The effective exponent of `f` at `ξ`, as a power of `1/ξ`: the number `-(ξ f'(ξ) / f(ξ))`. Where
`f` is differentiable and non-zero at `ξ > 0`, it is the logarithmic derivative of `f` with respect
to `log (1/ξ)` (`hasDerivAt_log_comp_exp_neg`); where `f` vanishes or is not differentiable, it is
zero. -/
def effectiveExponent (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(ξ * logDeriv f ξ)

variable {f g : ℝ → ℝ} {ξ : ℝ}

theorem effectiveExponent_def (f : ℝ → ℝ) (ξ : ℝ) :
    effectiveExponent f ξ = -(ξ * logDeriv f ξ) := (rfl)

/-- The effective exponent at `ξ` read off from the derivative of `f` at `ξ`. -/
theorem _root_.HasDerivAt.effectiveExponent_eq {f' : ℝ} (hf : HasDerivAt f f' ξ) :
    effectiveExponent f ξ = -(ξ * (f' / f ξ)) := by
  rw [effectiveExponent_def, logDeriv_apply, hf.deriv]

/-- The effective exponent at `ξ` depends only on the function near `ξ`. -/
theorem effectiveExponent_congr (h : f =ᶠ[𝓝 ξ] g) :
    effectiveExponent f ξ = effectiveExponent g ξ := by
  rw [effectiveExponent_def, effectiveExponent_def, (logDeriv_congr_nhds h).eq_of_nhds]

/-- A constant has effective exponent zero. -/
@[simp]
theorem effectiveExponent_const (c ξ : ℝ) : effectiveExponent (fun _ => c) ξ = 0 := by
  simp [effectiveExponent_def]

/-- A non-zero constant factor on the left does not change the effective exponent. -/
@[simp]
theorem effectiveExponent_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (ξ : ℝ) :
    effectiveExponent (fun ξ => c * f ξ) ξ = effectiveExponent f ξ := by
  rw [effectiveExponent_def, logDeriv_const_mul ξ c hc, ← effectiveExponent_def]

/-- A non-zero constant factor on the right does not change the effective exponent. -/
@[simp]
theorem effectiveExponent_mul_const {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (ξ : ℝ) :
    effectiveExponent (fun ξ => f ξ * c) ξ = effectiveExponent f ξ := by
  simp only [mul_comm _ c, effectiveExponent_const_mul hc]

/-- The effective exponent of a product is the sum of the effective exponents, where both factors
are differentiable and non-zero. -/
theorem effectiveExponent_mul (hf : f ξ ≠ 0) (hg : g ξ ≠ 0) (hdf : DifferentiableAt ℝ f ξ)
    (hdg : DifferentiableAt ℝ g ξ) :
    effectiveExponent (fun ξ => f ξ * g ξ) ξ = effectiveExponent f ξ + effectiveExponent g ξ := by
  simp only [effectiveExponent_def, logDeriv_fun_mul ξ hf hg hdf hdg]
  ring

/-- The power `ξ ^ p` has effective exponent `-p`. -/
@[simp]
theorem effectiveExponent_rpow (hξ : 0 < ξ) (p : ℝ) :
    effectiveExponent (fun ξ => ξ ^ p) ξ = -p := by
  rw [(Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).effectiveExponent_eq, Real.rpow_sub_one hξ.ne']
  have := (Real.rpow_pos_of_pos hξ p).ne'
  field_simp

/-- The power `(1/ξ) ^ p` has effective exponent `p`. -/
@[simp]
theorem effectiveExponent_inv_rpow (hξ : 0 < ξ) (p : ℝ) :
    effectiveExponent (fun ξ => ξ⁻¹ ^ p) ξ = p := by
  have h : (fun ξ : ℝ => ξ⁻¹ ^ p) =ᶠ[𝓝 ξ] fun ξ => ξ ^ (-p) := by
    filter_upwards [lt_mem_nhds hξ] with x hx
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  rw [effectiveExponent_congr h, effectiveExponent_rpow hξ, neg_neg]

/-- Where `f` is differentiable and non-zero at `ξ > 0`, its effective exponent is the derivative of
`log f` with respect to `L = log (1/ξ)`. -/
theorem hasDerivAt_log_comp_exp_neg (hξ : 0 < ξ) (hf : DifferentiableAt ℝ f ξ) (h₀ : f ξ ≠ 0) :
    HasDerivAt (fun L => Real.log (f (Real.exp (-L)))) (effectiveExponent f ξ) (Real.log ξ⁻¹) := by
  have hexp : Real.exp (-Real.log ξ⁻¹) = ξ := by rw [Real.log_inv, neg_neg, Real.exp_log hξ]
  have hinner : HasDerivAt (fun L => Real.exp (-L)) (-ξ) (Real.log ξ⁻¹) := by
    simpa [Real.exp_log hξ] using (hasDerivAt_neg (Real.log ξ⁻¹)).exp
  have hf' : HasDerivAt f (deriv f ξ) (Real.exp (-Real.log ξ⁻¹)) := by
    simpa only [hexp] using hf.hasDerivAt
  have hcomp : HasDerivAt (fun L => f (Real.exp (-L))) (deriv f ξ * -ξ) (Real.log ξ⁻¹) :=
    hf'.comp (Real.log ξ⁻¹) hinner
  convert hcomp.log (by simpa only [hexp] using h₀) using 1
  rw [effectiveExponent_def, logDeriv_apply, hexp]
  ring

end EpsilonEridani.QFT.Scattering.Regge
