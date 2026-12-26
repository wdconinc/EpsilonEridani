/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!

# Integration over the momentum transfer `t`

A diffractive structure function differential in the momentum transfer, `F₂^{D(4)}(β, Q², ξ, t)`,
is turned into the `t`-integrated `F₂^{D(3)}(β, Q², ξ)` by integrating over a range of `t`. The
range is part of the measurement, so here it is explicit data: `tIntegrate tLo tHi f` is the
integral of a `t`-profile `f` over `[tLo, tHi]`. At fixed `β`, `Q²` and `ξ` the profile is a real
function of `t`, and that is all this file needs.

The file proves two things about this integration.

* It loses information. Two normalised exponentials with different slopes both integrate to one,
  so their difference integrates to zero, yet it vanishes only where `|t|` takes one value
  (`abs_eq_log_div_of_mul_expProfile_eq`), so it is not almost everywhere zero on the range
  (`not_ae_eq_zero_mul_expProfile_sub`, `not_ae_eq_zero_normalizedExpProfile_sub`). So a
  `t`-integrated quantity does not determine the `t`-differential one: two profiles that differ on
  the range can share an integral (`exists_not_ae_eq_tIntegrate_eq`), there is a continuous profile
  that is not almost everywhere zero on the range yet integrates to zero
  (`exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero`), and `tIntegrate` is not injective
  (`tIntegrate_not_injective`).
* A slope measurement restores what integration lost. Suppose the profile is a single exponential
  `A e^{-B |t|}`. If `B` is known, `A` and hence the profile follow from the integral
  (`const_eq_tIntegrate_div_tIntegrate`, `eqOn_of_expProfile_of_tIntegrate_eq`). If `B` is not
  known and `A ≠ 0`, it is the logarithm of the integral over the shifted window divided by the
  integral over the unshifted window, two windows of equal width, all divided by their non-zero
  offset (`expProfile_slope_eq_log_div`). Two such windows therefore fix both `A` and `B` for a
  profile with non-zero normalisation (`const_eq_and_slope_eq_of_expProfile_of_tIntegrate_eq`).

In line with the sign convention `t ≤ 0`, the exponential is written in `|t|`, which is `-t` on the
physical region (`expProfile_of_nonpos`). The closed form of its integral and the slope recovery
assume that the range, or the windows, lie in `t ≤ 0`.

## Main definitions

* `tIntegrate tLo tHi f`: the integral of `f` over `[tLo, tHi]`.
* `expProfile B`: the single-exponential profile `t ↦ e^{-B |t|}` with slope `B`.
* `tNormalize tLo tHi φ`: the profile `φ` divided by its integral over `[tLo, tHi]`.
* `normalizedExpProfile tLo tHi B`: `expProfile B` divided by its integral over `[tLo, tHi]`.

## References

* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2–3, for `F₂^{D(4)}`, `F₂^{D(3)}`
  and the `t`-range of the integration.
* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §3, for the exponential `t`-dependence and its
  slope.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Diffractive

open MeasureTheory Set

/-! ## The `t`-integration over an explicit range -/

/-- The integral of a `t`-profile `f` over the range `[tLo, tHi]`. Applied to `F₂^{D(4)}` at fixed
`β`, `Q²` and `ξ`, it gives `F₂^{D(3)}` over that range. -/
def tIntegrate (tLo tHi : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Icc tLo tHi, f t

variable {tLo tHi : ℝ} {f g : ℝ → ℝ}

theorem tIntegrate_def (tLo tHi : ℝ) (f : ℝ → ℝ) :
    tIntegrate tLo tHi f = ∫ t in Icc tLo tHi, f t := (rfl)

/-- On a non-empty range, `tIntegrate` is the interval integral. -/
theorem tIntegrate_eq_intervalIntegral (h : tLo ≤ tHi) (f : ℝ → ℝ) :
    tIntegrate tLo tHi f = ∫ t in tLo..tHi, f t := by
  rw [tIntegrate_def, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

/-- On an empty or one-point range, `tIntegrate` is zero. -/
@[simp]
theorem tIntegrate_eq_zero_of_ge (h : tHi ≤ tLo) (f : ℝ → ℝ) : tIntegrate tLo tHi f = 0 :=
  setIntegral_measure_zero f (by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]; exact h)

/-- The integral of a constant profile is the width of the range times the constant. -/
@[simp]
theorem tIntegrate_const (h : tLo ≤ tHi) (c : ℝ) :
    tIntegrate tLo tHi (fun _ => c) = (tHi - tLo) * c := by
  rw [tIntegrate_eq_intervalIntegral h, intervalIntegral.integral_const, smul_eq_mul]

/-- `tIntegrate` only sees the profile on the range. -/
theorem tIntegrate_congr (h : EqOn f g (Icc tLo tHi)) :
    tIntegrate tLo tHi f = tIntegrate tLo tHi g :=
  setIntegral_congr_fun measurableSet_Icc h

/-- Profiles that agree almost everywhere on the range have the same integral. -/
theorem tIntegrate_congr_ae (h : f =ᵐ[volume.restrict (Icc tLo tHi)] g) :
    tIntegrate tLo tHi f = tIntegrate tLo tHi g :=
  integral_congr_ae h

/-- The integral over a range is the sum of the integrals over two adjacent subranges, provided
the profile is integrable on the full range. -/
theorem tIntegrate_eq_add_adjacent {tMid : ℝ} (hLo : tLo ≤ tMid) (hHi : tMid ≤ tHi)
    (hf : IntegrableOn f (Icc tLo tHi)) :
    tIntegrate tLo tHi f = tIntegrate tLo tMid f + tIntegrate tMid tHi f := by
  have h₁ := hf.mono_set (Icc_subset_Icc le_rfl hHi)
  have h₂ := hf.mono_set (Icc_subset_Icc hLo le_rfl)
  simp only [tIntegrate_eq_intervalIntegral hLo, tIntegrate_eq_intervalIntegral hHi,
    tIntegrate_eq_intervalIntegral (hLo.trans hHi)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hLo).2 h₁)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hHi).2 h₂)).symm

@[simp]
theorem tIntegrate_zero (tLo tHi : ℝ) : tIntegrate tLo tHi 0 = 0 :=
  integral_zero _ _

@[simp]
theorem tIntegrate_neg (f : ℝ → ℝ) : tIntegrate tLo tHi (fun t => -f t) = -tIntegrate tLo tHi f :=
  integral_neg f

theorem tIntegrate_add (hf : IntegrableOn f (Icc tLo tHi)) (hg : IntegrableOn g (Icc tLo tHi)) :
    tIntegrate tLo tHi (fun t => f t + g t) = tIntegrate tLo tHi f + tIntegrate tLo tHi g :=
  integral_add hf hg

theorem tIntegrate_sub (hf : IntegrableOn f (Icc tLo tHi)) (hg : IntegrableOn g (Icc tLo tHi)) :
    tIntegrate tLo tHi (fun t => f t - g t) = tIntegrate tLo tHi f - tIntegrate tLo tHi g :=
  integral_sub hf hg

@[simp]
theorem tIntegrate_const_mul (c : ℝ) (f : ℝ → ℝ) :
    tIntegrate tLo tHi (fun t => c * f t) = c * tIntegrate tLo tHi f :=
  integral_const_mul c f

/-- If the profile is `A φ` on the range, its integral is `A` times that of `φ`. -/
theorem tIntegrate_eq_const_mul_of_eqOn {A : ℝ} {φ : ℝ → ℝ}
    (hf : EqOn f (fun t => A * φ t) (Icc tLo tHi)) :
    tIntegrate tLo tHi f = A * tIntegrate tLo tHi φ := by
  rw [tIntegrate_congr hf, tIntegrate_const_mul]

@[simp]
theorem tIntegrate_div_const (f : ℝ → ℝ) (c : ℝ) :
    tIntegrate tLo tHi (fun t => f t / c) = tIntegrate tLo tHi f / c :=
  integral_div c f

theorem tIntegrate_nonneg (h : ∀ t ∈ Icc tLo tHi, 0 ≤ f t) : 0 ≤ tIntegrate tLo tHi f :=
  setIntegral_nonneg measurableSet_Icc h

/-- A profile that is integrable on a range of positive length and positive almost everywhere there
has positive integral. -/
theorem tIntegrate_pos (hf : IntegrableOn f (Icc tLo tHi))
    (hpos : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), 0 < f t) (h : tLo < tHi) :
    0 < tIntegrate tLo tHi f :=
  TauCeti.setIntegral_pos_of_ae_pos (by simpa using h) hf hpos

/-- Monotonicity in the profile. -/
@[gcongr]
theorem tIntegrate_mono (hf : IntegrableOn f (Icc tLo tHi)) (hg : IntegrableOn g (Icc tLo tHi))
    (h : ∀ t ∈ Icc tLo tHi, f t ≤ g t) : tIntegrate tLo tHi f ≤ tIntegrate tLo tHi g :=
  setIntegral_mono_on hf hg measurableSet_Icc h

/-- Strict monotonicity in the profile, for profiles that are ordered almost everywhere on the range
and not almost everywhere equal there. -/
theorem tIntegrate_lt_tIntegrate (hf : IntegrableOn f (Icc tLo tHi))
    (hg : IntegrableOn g (Icc tLo tHi)) (hle : f ≤ᵐ[volume.restrict (Icc tLo tHi)] g)
    (hne : ¬f =ᵐ[volume.restrict (Icc tLo tHi)] g) :
    tIntegrate tLo tHi f < tIntegrate tLo tHi g :=
  (integral_mono_ae hf hg hle).lt_of_ne (mt (integral_eq_iff_of_ae_le hf hg hle).1 hne)

/-- Monotonicity in the range, for a non-negative profile. -/
@[gcongr]
theorem tIntegrate_mono_set {tLo' tHi' : ℝ} (hf : IntegrableOn f (Icc tLo' tHi'))
    (hf₀ : ∀ t ∈ Icc tLo' tHi', 0 ≤ f t) (hLo : tLo' ≤ tLo) (hHi : tHi ≤ tHi') :
    tIntegrate tLo tHi f ≤ tIntegrate tLo' tHi' f :=
  setIntegral_mono_set hf ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hf₀))
    (Icc_subset_Icc hLo hHi).eventuallySubset

/-- Shifting the profile by `s` is shifting the range by `s`. -/
theorem tIntegrate_comp_add_right (s : ℝ) (f : ℝ → ℝ) :
    tIntegrate tLo tHi (fun t => f (t + s)) = tIntegrate (tLo + s) (tHi + s) f := by
  rcases le_or_gt tLo tHi with h | h
  · rw [tIntegrate_eq_intervalIntegral h, tIntegrate_eq_intervalIntegral (by linarith),
      intervalIntegral.integral_comp_add_right]
  · rw [tIntegrate_eq_zero_of_ge h.le, tIntegrate_eq_zero_of_ge (by linarith)]

/-! ## The single-exponential profile -/

/-- The single-exponential `t`-profile `e^{-B |t|}` with slope `B`. On the physical region `t ≤ 0`,
`|t|` is `-t` (`expProfile_of_nonpos`). -/
def expProfile (B t : ℝ) : ℝ :=
  Real.exp (-(B * |t|))

variable {B : ℝ}

theorem expProfile_def (B t : ℝ) : expProfile B t = Real.exp (-(B * |t|)) := (rfl)

theorem expProfile_pos (B t : ℝ) : 0 < expProfile B t :=
  Real.exp_pos _

theorem expProfile_of_nonpos {t : ℝ} (ht : t ≤ 0) : expProfile B t = Real.exp (B * t) := by
  simp [expProfile_def, abs_of_nonpos ht]

@[fun_prop]
theorem continuous_expProfile (B : ℝ) : Continuous (expProfile B) := by
  unfold expProfile
  fun_prop

@[simp]
theorem expProfile_zero : expProfile 0 = fun _ => 1 := by
  funext t
  simp [expProfile_def]

/-- The profile takes the value one at `t = 0`. -/
@[simp]
theorem expProfile_apply_zero (B : ℝ) : expProfile B 0 = 1 := by
  simp [expProfile_def]

theorem tIntegrate_expProfile_pos (B : ℝ) (h : tLo < tHi) :
    0 < tIntegrate tLo tHi (expProfile B) :=
  tIntegrate_pos (continuous_expProfile B).integrableOn_Icc (.of_forall (expProfile_pos B)) h

/-- The closed form of the integral of the exponential profile over a range in `t ≤ 0`. -/
theorem tIntegrate_expProfile (hB : B ≠ 0) (h : tLo ≤ tHi) (hHi : tHi ≤ 0) :
    tIntegrate tLo tHi (expProfile B) = (Real.exp (B * tHi) - Real.exp (B * tLo)) / B := by
  have hexp : EqOn (expProfile B) (fun t => Real.exp (B * t)) (uIcc tLo tHi) := by
    rw [uIcc_of_le h]
    exact fun t ht => expProfile_of_nonpos (ht.2.trans hHi)
  rw [tIntegrate_eq_intervalIntegral h, intervalIntegral.integral_congr hexp,
    intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hB, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

/-- Shifting a range in `t ≤ 0` by `s` multiplies the integral of the exponential profile by
`e^{B s}`. -/
theorem tIntegrate_add_right_expProfile_eq_exp_mul {a b s : ℝ} (hb : b ≤ 0) (hbs : b + s ≤ 0) :
    tIntegrate (a + s) (b + s) (expProfile B) =
      Real.exp (B * s) * tIntegrate a b (expProfile B) := by
  rw [← tIntegrate_comp_add_right, ← tIntegrate_const_mul]
  refine tIntegrate_congr fun t ht => ?_
  rw [expProfile_of_nonpos (by linarith [ht.2]), expProfile_of_nonpos (ht.2.trans hb),
    ← Real.exp_add]
  congr 1
  ring

/-! ## Integration loses the `t`-dependence -/

/-- A profile divided by its integral over `[tLo, tHi]`. On a range where the integral is
non-zero the normalised profile integrates to one (`tIntegrate_tNormalize_eq_one`); on a range
where it is zero, so is the normalised profile. -/
def tNormalize (tLo tHi : ℝ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  fun t => φ t / tIntegrate tLo tHi φ

theorem tNormalize_def (tLo tHi : ℝ) (φ : ℝ → ℝ) :
    tNormalize tLo tHi φ = fun t => φ t / tIntegrate tLo tHi φ := (rfl)

@[simp]
theorem tNormalize_apply (tLo tHi : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    tNormalize tLo tHi φ t = φ t / tIntegrate tLo tHi φ := (rfl)

/-- On a range where the profile has non-zero integral, the normalised profile integrates to
one. -/
theorem tIntegrate_tNormalize_eq_one (tLo tHi : ℝ) (φ : ℝ → ℝ)
    (hφ : tIntegrate tLo tHi φ ≠ 0) : tIntegrate tLo tHi (tNormalize tLo tHi φ) = 1 := by
  rw [tNormalize_def, tIntegrate_div_const, div_self hφ]

/-- On a range where the profile has zero integral, the normalised profile is zero. -/
theorem tNormalize_eq_zero_of_tIntegrate_eq_zero {φ : ℝ → ℝ} (hφ : tIntegrate tLo tHi φ = 0) :
    tNormalize tLo tHi φ = 0 := by
  rw [tNormalize_def, hφ]
  funext t
  exact div_zero (φ t)

@[fun_prop]
theorem continuous_tNormalize {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (tNormalize tLo tHi φ) := by
  rw [tNormalize_def]
  exact hφ.div_const _

/-- The normalised profile is integrable wherever the profile is. -/
theorem integrableOn_tNormalize {φ : ℝ → ℝ} {s : Set ℝ} (hφ : IntegrableOn φ s) :
    IntegrableOn (tNormalize tLo tHi φ) s := by
  rw [tNormalize_def]
  exact hφ.div_const _

/-- The exponential profile with slope `B`, divided by its integral over `[tLo, tHi]`. On a range of
positive length it integrates to one (`tIntegrate_normalizedExpProfile_eq_one`); on a degenerate
range the divisor is zero and so is the profile. -/
def normalizedExpProfile (tLo tHi B : ℝ) : ℝ → ℝ :=
  tNormalize tLo tHi (expProfile B)

theorem normalizedExpProfile_def (tLo tHi B : ℝ) :
    normalizedExpProfile tLo tHi B = tNormalize tLo tHi (expProfile B) := (rfl)

@[simp]
theorem normalizedExpProfile_apply (tLo tHi B t : ℝ) :
    normalizedExpProfile tLo tHi B t = expProfile B t / tIntegrate tLo tHi (expProfile B) := (rfl)

@[fun_prop]
theorem continuous_normalizedExpProfile (tLo tHi B : ℝ) :
    Continuous (normalizedExpProfile tLo tHi B) := by
  rw [normalizedExpProfile_def]
  exact continuous_tNormalize (continuous_expProfile B)

/-- On a range of positive length, the normalised exponential integrates to one. -/
@[simp]
theorem tIntegrate_normalizedExpProfile_eq_one (B : ℝ) (h : tLo < tHi) :
    tIntegrate tLo tHi (normalizedExpProfile tLo tHi B) = 1 :=
  tIntegrate_tNormalize_eq_one _ _ _ (tIntegrate_expProfile_pos B h).ne'

/-- Two normalised exponentials integrate to the same value, so their difference is in the kernel
of `tIntegrate`. -/
theorem tIntegrate_normalizedExpProfile_sub_eq_zero (B₁ B₂ : ℝ) :
    tIntegrate tLo tHi (fun t => normalizedExpProfile tLo tHi B₁ t -
      normalizedExpProfile tLo tHi B₂ t) = 0 := by
  rcases lt_or_ge tLo tHi with h | h
  · exact (tIntegrate_sub (continuous_normalizedExpProfile _ _ _).integrableOn_Icc
        (continuous_normalizedExpProfile _ _ _).integrableOn_Icc).trans
      (sub_eq_zero.mpr ((tIntegrate_normalizedExpProfile_eq_one B₁ h).trans
        (tIntegrate_normalizedExpProfile_eq_one B₂ h).symm))
  · exact tIntegrate_eq_zero_of_ge h _

/-- Multiples of exponential profiles with different slopes, the second multiple non-zero, agree
only where `|t|` takes one value, so at no more than two points. -/
theorem abs_eq_log_div_of_mul_expProfile_eq {B₁ B₂ c₁ c₂ t : ℝ} (hc₂ : c₂ ≠ 0) (hB : B₁ ≠ B₂)
    (heq : c₁ * expProfile B₁ t = c₂ * expProfile B₂ t) :
    |t| = Real.log (c₁ / c₂) / (B₁ - B₂) := by
  have hexp : Real.exp ((B₁ - B₂) * |t|) = c₁ / c₂ := by
    rw [expProfile_def, expProfile_def] at heq
    have hsplit : Real.exp ((B₁ - B₂) * |t|) =
        Real.exp (-(B₂ * |t|)) / Real.exp (-(B₁ * |t|)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    -- cross-multiplied, the goal is `e^{-B₂|t|} c₂ = c₁ e^{-B₁|t|}`, which is `heq` reversed
    rw [hsplit, div_eq_div_iff (Real.exp_pos _).ne' hc₂]
    linear_combination -heq
  rw [← hexp, Real.log_exp, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hB)]

/-- On a range of positive length, the difference of multiples of two exponential profiles with
different slopes, the second multiple non-zero, is not almost everywhere zero on the range. -/
theorem not_ae_eq_zero_mul_expProfile_sub {B₁ B₂ c₁ c₂ : ℝ} (h : tLo < tHi) (hB : B₁ ≠ B₂)
    (hc₂ : c₂ ≠ 0) :
    ¬(fun t => c₁ * expProfile B₁ t - c₂ * expProfile B₂ t)
      =ᵐ[volume.restrict (Icc tLo tHi)] 0 := by
  intro h0
  -- almost everywhere zero on the range, the continuous difference is zero on the whole range
  have hEqOn : EqOn (fun t => c₁ * expProfile B₁ t - c₂ * expProfile B₂ t) 0 (Icc tLo tHi) :=
    Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) h.ne h0
      (Continuous.continuousOn (by fun_prop)) continuousOn_const
  -- the two multiples agree at no more than the two points where `|t|` takes one value
  set x := Real.log (c₁ / c₂) / (B₁ - B₂)
  have hsub : Icc tLo tHi ⊆ {x, -x} := by
    intro t ht
    have hagree : c₁ * expProfile B₁ t = c₂ * expProfile B₂ t :=
      sub_eq_zero.mp (hEqOn ht)
    have hx : |t| = x := abs_eq_log_div_of_mul_expProfile_eq hc₂ hB hagree
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases abs_choice t with ht' | ht'
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  -- but a range of positive length has more than two points
  exact absurd ((Set.toFinite ({x, -x} : Set ℝ)).subset hsub) (Set.Icc_infinite h)

/-- On a range of positive length, the difference of two normalised exponentials with different
slopes is not almost everywhere zero on the range. -/
theorem not_ae_eq_zero_normalizedExpProfile_sub {B₁ B₂ : ℝ} (h : tLo < tHi) (hB : B₁ ≠ B₂) :
    ¬(fun t => normalizedExpProfile tLo tHi B₁ t - normalizedExpProfile tLo tHi B₂ t)
      =ᵐ[volume.restrict (Icc tLo tHi)] 0 := by
  simpa only [normalizedExpProfile_apply, div_eq_inv_mul] using
    not_ae_eq_zero_mul_expProfile_sub (c₁ := (tIntegrate tLo tHi (expProfile B₁))⁻¹) h hB
      (inv_ne_zero (tIntegrate_expProfile_pos B₂ h).ne')

/-- On a range of positive length there is a continuous profile that is not almost everywhere zero
on the range, yet integrates to zero over it: a non-zero element of the kernel of `tIntegrate`. The
difference of two normalised exponentials with different slopes is one
(`not_ae_eq_zero_normalizedExpProfile_sub`, `tIntegrate_normalizedExpProfile_sub_eq_zero`). -/
theorem exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero (h : tLo < tHi) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬f =ᵐ[volume.restrict (Icc tLo tHi)] 0 ∧
      tIntegrate tLo tHi f = 0 :=
  ⟨fun t => normalizedExpProfile tLo tHi 0 t - normalizedExpProfile tLo tHi 1 t, by fun_prop,
    not_ae_eq_zero_normalizedExpProfile_sub h zero_ne_one,
    tIntegrate_normalizedExpProfile_sub_eq_zero 0 1⟩

/-- `F₂^{D(3)}` does not determine `F₂^{D(4)}`: on a range of positive length, every integrable
profile shares its integral with a second integrable profile that is not almost everywhere equal
to it on the range. The second profile is the first plus a continuous element of the kernel of
`tIntegrate` (`exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero`). -/
theorem exists_not_ae_eq_tIntegrate_eq (hf : IntegrableOn f (Icc tLo tHi)) (h : tLo < tHi) :
    ∃ g, IntegrableOn g (Icc tLo tHi) ∧ ¬ g =ᵐ[volume.restrict (Icc tLo tHi)] f ∧
      tIntegrate tLo tHi g = tIntegrate tLo tHi f := by
  obtain ⟨k, hk_cont, hk, hk₀⟩ := exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero h
  refine ⟨fun t => f t + k t, hf.add hk_cont.integrableOn_Icc, ?_, ?_⟩
  · intro hgeq
    have hsub : (fun t => f t + k t) - f = k := by
      funext t
      simp
    refine hk ?_
    rw [← hsub]
    exact hgeq.sub_eq
  · rw [tIntegrate_add hf hk_cont.integrableOn_Icc, hk₀, add_zero]

/-- `tIntegrate` is not injective: on a range of positive length the witness is a continuous
profile that is not almost everywhere zero on the range
(`exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero`), and on an empty or one-point range every
profile integrates to zero (`tIntegrate_eq_zero_of_ge`). -/
theorem tIntegrate_not_injective (tLo tHi : ℝ) : ¬Function.Injective (tIntegrate tLo tHi) := by
  rcases lt_or_ge tLo tHi with h | h
  · obtain ⟨f, -, hf, hf₀⟩ := exists_continuous_not_ae_eq_zero_tIntegrate_eq_zero h
    intro hinj
    exact hf (Filter.EventuallyEq.of_eq (hinj (hf₀.trans (tIntegrate_zero tLo tHi).symm)))
  · intro hinj
    have h01 : (0 : ℝ → ℝ) = fun _ => 1 := hinj (by simp [tIntegrate_eq_zero_of_ge h])
    exact zero_ne_one (congrFun h01 0)

/-! ## Recovery under the single-exponential hypothesis -/

/-- If the profile is `A φ` on the range and `φ` has non-zero integral, then `A` is the integral of
the profile divided by that of `φ`. -/
theorem const_eq_tIntegrate_div_tIntegrate {A : ℝ} {φ : ℝ → ℝ} (hφ : tIntegrate tLo tHi φ ≠ 0)
    (hf : EqOn f (fun t => A * φ t) (Icc tLo tHi)) :
    A = tIntegrate tLo tHi f / tIntegrate tLo tHi φ := by
  rw [tIntegrate_eq_const_mul_of_eqOn hf, mul_div_cancel_right₀ _ hφ]

/-- Two multiples `A φ` and `A' φ` of a profile `φ` with non-zero integral that have the same
integral have the same coefficient. -/
theorem const_eq_of_eqOn_const_mul_of_tIntegrate_eq {A A' : ℝ} {φ : ℝ → ℝ}
    (hφ : tIntegrate tLo tHi φ ≠ 0) (hf : EqOn f (fun t => A * φ t) (Icc tLo tHi))
    (hg : EqOn g (fun t => A' * φ t) (Icc tLo tHi))
    (hfg : tIntegrate tLo tHi f = tIntegrate tLo tHi g) : A = A' := by
  rw [const_eq_tIntegrate_div_tIntegrate hφ hf, const_eq_tIntegrate_div_tIntegrate hφ hg, hfg]

/-- With the shape `φ` known and of non-zero integral, the `t`-integrated quantity determines the
`t`-differential one: two multiples of `φ` with the same integral agree on the range. -/
theorem eqOn_of_eqOn_const_mul_of_tIntegrate_eq {A A' : ℝ} {φ : ℝ → ℝ}
    (hφ : tIntegrate tLo tHi φ ≠ 0) (hf : EqOn f (fun t => A * φ t) (Icc tLo tHi))
    (hg : EqOn g (fun t => A' * φ t) (Icc tLo tHi))
    (hfg : tIntegrate tLo tHi f = tIntegrate tLo tHi g) : EqOn f g (Icc tLo tHi) := by
  intro t ht
  rw [hf ht, hg ht, const_eq_of_eqOn_const_mul_of_tIntegrate_eq hφ hf hg hfg]

/-- With the slope known, the `t`-integrated quantity determines the `t`-differential one: two
single-exponential profiles with the same slope and the same integral over a range of positive
length agree on the range. -/
theorem eqOn_of_expProfile_of_tIntegrate_eq {A A' : ℝ} (h : tLo < tHi)
    (hf : EqOn f (fun t => A * expProfile B t) (Icc tLo tHi))
    (hg : EqOn g (fun t => A' * expProfile B t) (Icc tLo tHi))
    (hfg : tIntegrate tLo tHi f = tIntegrate tLo tHi g) : EqOn f g (Icc tLo tHi) :=
  eqOn_of_eqOn_const_mul_of_tIntegrate_eq (tIntegrate_expProfile_pos B h).ne' hf hg hfg

/-- The slope of a single-exponential profile with non-zero normalisation is fixed by its integrals
over two windows `[a, b]` and `[a + s, b + s]` of equal width in `t ≤ 0`, offset by a non-zero `s`:
it is the logarithm of the integral over the shifted window `[a + s, b + s]` divided by the
integral over `[a, b]`, all divided by the offset `s`. -/
theorem expProfile_slope_eq_log_div {A a b s : ℝ} (hA : A ≠ 0) (hab : a < b) (hb : b ≤ 0)
    (hbs : b + s ≤ 0) (hs : s ≠ 0)
    (hf : EqOn f (fun t => A * expProfile B t) (Icc a b ∪ Icc (a + s) (b + s))) :
    B = Real.log (tIntegrate (a + s) (b + s) f / tIntegrate a b f) / s := by
  have h₁ : tIntegrate a b f = A * tIntegrate a b (expProfile B) :=
    tIntegrate_eq_const_mul_of_eqOn (hf.mono subset_union_left)
  have h₂ : tIntegrate (a + s) (b + s) f =
      Real.exp (B * s) * (A * tIntegrate a b (expProfile B)) := by
    rw [tIntegrate_eq_const_mul_of_eqOn (hf.mono subset_union_right),
      tIntegrate_add_right_expProfile_eq_exp_mul hb hbs]
    ring
  have hI : A * tIntegrate a b (expProfile B) ≠ 0 :=
    mul_ne_zero hA (tIntegrate_expProfile_pos B hab).ne'
  rw [h₁, h₂, mul_div_cancel_right₀ _ hI, Real.log_exp, mul_div_cancel_right₀ _ hs]

/-- Integrals over two windows `[a, b]` and `[a + s, b + s]` of equal width in `t ≤ 0`, offset by a
non-zero `s`, determine both the normalisation and the slope of a single-exponential profile with
non-zero normalisation. -/
theorem const_eq_and_slope_eq_of_expProfile_of_tIntegrate_eq {A A' B' a b s : ℝ} (hA : A ≠ 0)
    (hab : a < b) (hb : b ≤ 0) (hbs : b + s ≤ 0) (hs : s ≠ 0)
    (hf : EqOn f (fun t => A * expProfile B t) (Icc a b ∪ Icc (a + s) (b + s)))
    (hg : EqOn g (fun t => A' * expProfile B' t) (Icc a b ∪ Icc (a + s) (b + s)))
    (h₁ : tIntegrate a b f = tIntegrate a b g)
    (h₂ : tIntegrate (a + s) (b + s) f = tIntegrate (a + s) (b + s) g) :
    A = A' ∧ B = B' := by
  have hA' : A' ≠ 0 := by
    rintro rfl
    have := tIntegrate_eq_const_mul_of_eqOn (hf.mono subset_union_left)
    rw [h₁, tIntegrate_eq_const_mul_of_eqOn (hg.mono subset_union_left), zero_mul] at this
    exact mul_ne_zero hA (tIntegrate_expProfile_pos B hab).ne' this.symm
  have hB : B = B' := by
    rw [expProfile_slope_eq_log_div hA hab hb hbs hs hf,
      expProfile_slope_eq_log_div hA' hab hb hbs hs hg, h₁, h₂]
  subst hB
  exact ⟨const_eq_of_eqOn_const_mul_of_tIntegrate_eq (tIntegrate_expProfile_pos B hab).ne'
    (hf.mono subset_union_left) (hg.mono subset_union_left) h₁, rfl⟩

end Diffractive
end Scattering
end QFT
end EpsilonEridani
