/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Regge.EffectiveExponent

/-!
# The Regge trajectory and the flux

In Regge theory a hadronic scattering amplitude with squared momentum transfer `t ≤ 0` and large
energy is governed by the exchange of a trajectory `α(t)`. When the target survives a diffractive
scattering having lost a fraction `ξ` of its momentum, the exchange of `α` contributes a flux
`f(ξ, t) = N R(t) ξ ^ (1 - 2 α(t))`. The residue `R` is the square of the coupling of the exchange
to the target, and `N` is a normalisation. Neither the trajectory nor the residue is derived here:
both are data, and no numerical value is attached to any parameter.

* `linearTrajectory α₀ α'` is the trajectory `t ↦ α₀ + α' t` with intercept `α₀` and slope `α'`.
* `reggeFlux N R α` is the flux, for an arbitrary residue and an arbitrary trajectory. It is
  positive when `N` and `R` are (`reggeFlux_pos`).
* At fixed `t` the flux is the power `2 α(t) - 1` of `1/ξ` (`reggeFlux_eq_mul_inv_rpow`,
  `effectiveExponent_reggeFlux`), so for `N > 0` and `R(t) > 0` it grows as `ξ` decreases exactly
  when `2 α(t) > 1` (`strictAntiOn_reggeFlux_iff`).
* At fixed `ξ` the logarithmic `t`-slope of the flux is that of the residue plus
  `2 α'(t) log (1/ξ)` (`logDeriv_reggeFlux`). For a linear trajectory this is the shrinkage of the
  diffractive peak, `B(ξ) = B_R + 2 α' log (1/ξ)` (`logDeriv_reggeFlux_linearTrajectory`). Where
  `α'(t) > 0` the slope strictly increases as `ξ` decreases (`strictAntiOn_logDeriv_reggeFlux`). The
  one-sided form `hasDerivWithinAt_log_reggeFlux` applies at the edge `t = 0` of the physical
  region.

## References

* G. Ingelman and P. E. Schlein, *Jet structure in high mass diffractive scattering*, Phys. Lett. B
  **152** (1985) 256, for the flux of the exchange.
* A. Donnachie and P. V. Landshoff, *Total cross sections*, Phys. Lett. B **296** (1992) 227, for
  the linear trajectory.
* P. D. B. Collins, *An Introduction to Regge Theory and High Energy Physics*, Cambridge University
  Press, 1977.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, for the flux in the form used here.
-/

public section

noncomputable section

open Set

namespace EpsilonEridani.QFT.Scattering.Regge

/-! ## The linear trajectory -/

/-- The linear Regge trajectory `α(t) = α₀ + α' t` with intercept `α₀` and slope `α'`. -/
def linearTrajectory (α₀ α' t : ℝ) : ℝ :=
  α₀ + α' * t

/-- The value of the linear trajectory at `t`. -/
@[simp]
theorem linearTrajectory_apply (α₀ α' t : ℝ) : linearTrajectory α₀ α' t = α₀ + α' * t := (rfl)

/-- The intercept is the value of the trajectory at `t = 0`. -/
theorem linearTrajectory_apply_zero (α₀ α' : ℝ) : linearTrajectory α₀ α' 0 = α₀ := by
  simp [linearTrajectory_apply]

theorem hasDerivAt_linearTrajectory (α₀ α' t : ℝ) :
    HasDerivAt (linearTrajectory α₀ α') α' t := by
  have h : HasDerivAt (fun t => α₀ + α' * t) α' t := by
    simpa using ((hasDerivAt_id' t).const_mul α').const_add α₀
  exact h.congr_of_eventuallyEq (.of_forall (linearTrajectory_apply α₀ α'))

@[simp]
theorem deriv_linearTrajectory (α₀ α' t : ℝ) : deriv (linearTrajectory α₀ α') t = α' :=
  (hasDerivAt_linearTrajectory α₀ α' t).deriv

@[fun_prop]
theorem differentiable_linearTrajectory (α₀ α' : ℝ) :
    Differentiable ℝ (linearTrajectory α₀ α') :=
  fun t => (hasDerivAt_linearTrajectory α₀ α' t).differentiableAt

@[fun_prop]
theorem continuous_linearTrajectory (α₀ α' : ℝ) : Continuous (linearTrajectory α₀ α') :=
  (differentiable_linearTrajectory α₀ α').continuous

theorem strictMono_linearTrajectory (α₀ : ℝ) {α' : ℝ} (h : 0 < α') :
    StrictMono (linearTrajectory α₀ α') := fun a b hab => by
  simp only [linearTrajectory_apply]
  gcongr

/-! ## The flux -/

/-- The flux `f(ξ, t) = N R(t) ξ ^ (1 - 2 α(t))` of the exchange of a trajectory `α`, with
normalisation `N` and residue function `R`. -/
def reggeFlux (N : ℝ) (R α : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  N * R t * ξ ^ (1 - 2 * α t)

variable {N : ℝ} {R α : ℝ → ℝ} {ξ t : ℝ}

theorem reggeFlux_def (N : ℝ) (R α : ℝ → ℝ) (ξ t : ℝ) :
    reggeFlux N R α ξ t = N * R t * ξ ^ (1 - 2 * α t) := (rfl)

/-- At `ξ = 1` the flux is the normalised residue. -/
@[simp]
theorem reggeFlux_one (N : ℝ) (R α : ℝ → ℝ) (t : ℝ) : reggeFlux N R α 1 t = N * R t := by
  simp [reggeFlux_def]

/-- At fixed `t` the flux is homogeneous in `ξ`, of degree `1 - 2 α(t)`. -/
theorem reggeFlux_mul {r : ℝ} (hξ : 0 ≤ ξ) (hr : 0 ≤ r) :
    reggeFlux N R α (ξ * r) t = reggeFlux N R α ξ t * r ^ (1 - 2 * α t) := by
  rw [reggeFlux_def, reggeFlux_def, Real.mul_rpow hξ hr, mul_assoc _ (ξ ^ _)]

/-- At fixed `t` the flux is a power of `1/ξ` with exponent `2 α(t) - 1`. -/
theorem reggeFlux_eq_mul_inv_rpow (hξ : 0 ≤ ξ) :
    reggeFlux N R α ξ t = N * R t * ξ⁻¹ ^ (2 * α t - 1) := by
  rw [reggeFlux_def, Real.inv_rpow hξ, ← Real.rpow_neg hξ, neg_sub]

/-- The flux at `ξ > 0` is positive when the normalisation and the residue at `t` are. -/
theorem reggeFlux_pos (hN : 0 < N) (hR : 0 < R t) (hξ : 0 < ξ) : 0 < reggeFlux N R α ξ t := by
  rw [reggeFlux_def]
  positivity

theorem reggeFlux_ne_zero (hN : N ≠ 0) (hR : R t ≠ 0) (hξ : 0 < ξ) : reggeFlux N R α ξ t ≠ 0 := by
  rw [reggeFlux_def]
  exact mul_ne_zero (mul_ne_zero hN hR) (Real.rpow_pos_of_pos hξ _).ne'

/-- The derivative of the flux in `ξ` at fixed `t`. -/
theorem hasDerivAt_reggeFlux (hξ : 0 < ξ) :
    HasDerivAt (fun ξ => reggeFlux N R α ξ t)
      (-(ξ⁻¹ * ((2 * α t - 1) * reggeFlux N R α ξ t))) ξ := by
  simp only [reggeFlux_def]
  have hpow := Real.hasDerivAt_rpow_const (p := 1 - 2 * α t) (Or.inl hξ.ne')
  convert hpow.const_mul (N * R t) using 1
  rw [Real.rpow_sub_one hξ.ne']
  ring

/-- The exponent of the energy dependence at fixed `t`: as a power of `1/ξ`, the flux has exponent
`2 α(t) - 1`. -/
@[simp]
theorem effectiveExponent_reggeFlux (hN : N ≠ 0) (hR : R t ≠ 0) (hξ : 0 < ξ) :
    effectiveExponent (fun ξ => reggeFlux N R α ξ t) ξ = 2 * α t - 1 := by
  simp only [reggeFlux_def, effectiveExponent_const_mul (mul_ne_zero hN hR),
    effectiveExponent_rpow hξ, neg_sub]

/-- At fixed `t`, for `N > 0` and `R(t) > 0`, the flux at the smaller of two momentum losses is the
larger exactly when `2 α(t) > 1`. -/
theorem reggeFlux_lt_reggeFlux_iff {ξ₁ ξ₂ : ℝ} (hN : 0 < N) (hR : 0 < R t) (h₁ : 0 < ξ₁)
    (h₁₂ : ξ₁ < ξ₂) :
    reggeFlux N R α ξ₂ t < reggeFlux N R α ξ₁ t ↔ 1 < 2 * α t := by
  rw [reggeFlux_def, reggeFlux_def, mul_lt_mul_iff_right₀ (mul_pos hN hR)]
  refine ⟨fun h => ?_, fun h => Real.rpow_lt_rpow_of_neg h₁ h₁₂ (by linarith)⟩
  by_contra! hα
  exact h.not_ge (Real.rpow_le_rpow h₁.le h₁₂.le (by linarith))

/-- At fixed `t`, for `N > 0` and `R(t) > 0`, the flux on any set of at least two positive momentum
losses strictly increases as `ξ` decreases, that is, as `1/ξ` increases, exactly when
`2 α(t) > 1`. -/
theorem strictAntiOn_reggeFlux_iff {s : Set ℝ} (hN : 0 < N) (hR : 0 < R t) (hs : s ⊆ Ioi 0)
    (hs' : s.Nontrivial) :
    StrictAntiOn (fun ξ => reggeFlux N R α ξ t) s ↔ 1 < 2 * α t := by
  refine ⟨fun h => ?_, fun h a ha b _ hab => (reggeFlux_lt_reggeFlux_iff hN hR (hs ha) hab).2 h⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hs'.exists_lt
  exact (reggeFlux_lt_reggeFlux_iff hN hR (hs ha) hab).1 (h ha hb hab)

/-! ## Shrinkage of the diffractive peak -/

/-- The logarithmic `t`-derivative of the flux at fixed `ξ`, within a set `s` of momentum transfers.
With `s = Iic 0` it gives the forward slope at the edge `t = 0` of the physical region. -/
theorem hasDerivWithinAt_log_reggeFlux {s : Set ℝ} {R' α' : ℝ} (hN : N ≠ 0) (hR₀ : R t ≠ 0)
    (hR : HasDerivWithinAt R R' s t) (hα : HasDerivWithinAt α α' s t) (hξ : 0 < ξ) :
    HasDerivWithinAt (fun t => Real.log (reggeFlux N R α ξ t))
      (R' / R t + 2 * α' * Real.log ξ⁻¹) s t := by
  have hpow := ((hα.const_mul 2).const_sub 1).const_rpow hξ
  have hne : ξ ^ (1 - 2 * α t) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  have hflux := reggeFlux_ne_zero (α := α) hN hR₀ hξ
  simp only [reggeFlux_def] at hflux ⊢
  convert ((hR.const_mul N).fun_mul hpow).log hflux using 1
  rw [Real.log_inv]
  field_simp

/-- The logarithmic `t`-slope of the flux at fixed `ξ` is that of the residue plus
`2 α'(t) log (1/ξ)`. -/
theorem logDeriv_reggeFlux (hN : N ≠ 0) (hR₀ : R t ≠ 0) (hR : DifferentiableAt ℝ R t)
    (hα : DifferentiableAt ℝ α t) (hξ : 0 < ξ) :
    logDeriv (reggeFlux N R α ξ) t = logDeriv R t + 2 * deriv α t * Real.log ξ⁻¹ := by
  have hpow := (((hα.hasDerivAt.const_mul 2).const_sub 1).const_rpow hξ).differentiableAt
  have hdiff : DifferentiableAt ℝ (reggeFlux N R α ξ) t :=
    ((hR.const_mul N).fun_mul hpow).congr_of_eventuallyEq (.of_forall (reggeFlux_def N R α ξ))
  rw [← Real.deriv_log_comp_eq_logDeriv hdiff (reggeFlux_ne_zero hN hR₀ hξ)]
  exact (hasDerivWithinAt_univ.1 (hasDerivWithinAt_log_reggeFlux hN hR₀
    hR.hasDerivAt.hasDerivWithinAt hα.hasDerivAt.hasDerivWithinAt hξ)).deriv

/-- Where the trajectory has positive slope, the logarithmic `t`-slope of the flux strictly
increases as `ξ` decreases. -/
theorem strictAntiOn_logDeriv_reggeFlux (hN : N ≠ 0) (hR₀ : R t ≠ 0)
    (hR : DifferentiableAt ℝ R t) (hα' : 0 < deriv α t) :
    StrictAntiOn (fun ξ => logDeriv (reggeFlux N R α ξ) t) (Ioi 0) := by
  have hα := differentiableAt_of_deriv_ne_zero hα'.ne'
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only [logDeriv_reggeFlux hN hR₀ hR hα ha, logDeriv_reggeFlux hN hR₀ hR hα hb]
  gcongr

/-- **Shrinkage of the diffractive peak.** For a linear trajectory of slope `α'`, the logarithmic
`t`-slope of the flux at fixed `ξ` is `B(ξ) = B_R + 2 α' log (1/ξ)`, where `B_R` is the logarithmic
`t`-slope of the residue. -/
theorem logDeriv_reggeFlux_linearTrajectory {α₀ α' : ℝ} (hN : N ≠ 0) (hR₀ : R t ≠ 0)
    (hR : DifferentiableAt ℝ R t) (hξ : 0 < ξ) :
    logDeriv (reggeFlux N R (linearTrajectory α₀ α') ξ) t =
      logDeriv R t + 2 * α' * Real.log ξ⁻¹ := by
  rw [logDeriv_reggeFlux hN hR₀ hR (by fun_prop) hξ, deriv_linearTrajectory]

/-- For a linear trajectory with `α' > 0`, the logarithmic `t`-slope of the flux strictly increases
as `ξ` decreases. -/
theorem strictAntiOn_logDeriv_reggeFlux_linearTrajectory {α₀ α' : ℝ} (hN : N ≠ 0) (hR₀ : R t ≠ 0)
    (hR : DifferentiableAt ℝ R t) (hα' : 0 < α') :
    StrictAntiOn (fun ξ => logDeriv (reggeFlux N R (linearTrajectory α₀ α') ξ) t) (Ioi 0) :=
  strictAntiOn_logDeriv_reggeFlux hN hR₀ hR (by rwa [deriv_linearTrajectory])

end EpsilonEridani.QFT.Scattering.Regge
