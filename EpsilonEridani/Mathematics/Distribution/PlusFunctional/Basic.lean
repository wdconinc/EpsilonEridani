/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.NumberTheory.Harmonic.Defs
public import EpsilonEridani.Mathematics.HarmonicSum.Continuation
import EpsilonEridani.Mathematics.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Plus functionals on the unit interval

For a function `K` on `[0, 1]` that may be singular at `1`, the *plus functional*
`[K]₊` is the functional on test functions

  `⟨[K]₊, φ⟩ = ∫₀¹ K z * (φ z - φ 1) dz`.

Subtracting `φ 1` is what makes the integral converge when `K` has a non-integrable
singularity at `z = 1`, such as `K z = 1 / (1 - z)`. The standard example is the plus
distribution `[1 / (1 - z)]₊`, which appears in the diagonal splitting kernels and in the
coefficient functions of perturbative QCD. The functional is defined directly on functions of
the momentum fraction rather than on Schwartz space, in which `[1 / (1 - z)]₊` is not an
object.

## Main definitions

* `EpsilonEridani.plusFunctional K φ`: the pairing `∫₀¹ K z * (φ z - φ 1) dz`.
* `EpsilonEridani.plusOneMinus φ`: the plus distribution `[1 / (1 - z)]₊` paired with `φ`.

## Main results

* `EpsilonEridani.intervalIntegrable_plusFunctional_integrand`: the integral defining
  `⟨[K]₊, φ⟩` converges when `K z * (1 - z)` is integrable on `(0, 1]`, `φ` is
  a.e.-strongly-measurable there, and `φ z - φ 1 = O(1 - z)` uniformly for almost every
  `z ∈ (0, 1]`.
* `EpsilonEridani.abs_plusFunctional_le`: the absolute pairing is bounded by the endpoint
  Lipschitz constant times the integral of `|K z| * (1 - z)`.
* `EpsilonEridani.intervalIntegrable_plusOneMinus_integrand_of_lipschitzOnWith`,
  `EpsilonEridani.intervalIntegrable_plusOneMinus_integrand_of_contDiffOn`: the pairing with
  `[1 / (1 - z)]₊` converges for test functions Lipschitz on `(0, 1]`, in particular for functions
  `C¹` on `[0, 1]`.
* `EpsilonEridani.intervalIntegrable_of_plusOneMinus_integrand`: conversely, a test function whose
  integrand against `[1 / (1 - z)]₊` is integrable is itself integrable on `[0, 1]`.
* `EpsilonEridani.plusFunctional_congr_ae_left`, `EpsilonEridani.plusFunctional_congr_ae_right`:
  `⟨[K]₊, φ⟩` depends only on the a.e. class of `K` on `(0, 1]`, and on the a.e. class of `φ`
  there together with the value `φ 1`. `EpsilonEridani.dependsOn_plusFunctional`,
  `EpsilonEridani.dependsOn_plusOneMinus`: in particular it depends only on the values of `φ` on
  `(0, 1]`.
* `EpsilonEridani.plusFunctional_const_right`: a plus functional annihilates constants.
* `EpsilonEridani.plusFunctional_const_mul_left`, `EpsilonEridani.plusFunctional_const_mul_right`,
  `EpsilonEridani.plusFunctional_add_left`, `EpsilonEridani.plusFunctional_add_right`: the plus
  functional is linear in each slot, additivity holding when the integrands converge.
  `EpsilonEridani.plusFunctional_apply_smul`, `EpsilonEridani.plusOneMinus_apply_smul` state the
  homogeneity in the test function in the form `D (c • φ) = c * D φ`.
  `EpsilonEridani.plusFunctional_finsetSum_right` gives the corresponding finite-sum rule.
* `EpsilonEridani.plusFunctional_mul_right`: the multiplication identity
  `⟨[K]₊, g φ⟩ = g 1 ⟨[K]₊, φ⟩ + ∫₀¹ K z (g z - g 1) φ z dz`, which for `K z = 1 / (1 - z)`
  (`EpsilonEridani.plusOneMinus_mul`) is the distributional identity
  `g z [1 / (1 - z)]₊ = g 1 [1 / (1 - z)]₊ + (g z - g 1) / (1 - z)`.
* `EpsilonEridani.plusOneMinus_id_mul`: the case `g z = z` of `EpsilonEridani.plusOneMinus_mul`,
  `z [1 / (1 - z)]₊ = [1 / (1 - z)]₊ - 1`.
* `EpsilonEridani.plusFunctional_eq_sub_of_intervalIntegrable`: for an integrable kernel,
  `⟨[K]₊, φ⟩ = ∫₀¹ K z φ z dz - φ 1 ∫₀¹ K z dz`.
* `EpsilonEridani.plusOneMinus_pow`: the moments of the plus distribution are harmonic numbers,
  `⟨[1 / (1 - z)]₊, z ^ n⟩ = -H_n`.
* `EpsilonEridani.ofReal_plusFunctional_rpow_sub_one`: the moment `⟨[K]₊, z ^ (σ - 1)⟩` at a real
  index is the complex integral `∫₀¹ K z (z ^ (σ - 1) - 1) dz` at `N = σ`;
  `EpsilonEridani.ofReal_plusOneMinus_rpow_sub_one` is its case `∫₀¹ (z ^ (σ - 1) - 1) / (1 - z) dz`
  for `[1 / (1 - z)]₊`.
* `EpsilonEridani.ofReal_plusOneMinus_rpow_sub_one_eq_neg_complexHarmonic`: at every real index
  `σ > 0` the moment of `[1 / (1 - z)]₊` is the continued harmonic sum,
  `⟨[1 / (1 - z)]₊, z ^ (σ - 1)⟩ = -S₁(σ - 1)`, extending `plusOneMinus_pow` off the integers.
* `EpsilonEridani.plusOneMinus_one_sub_rpow`: its pairing with `(1 - z) ^ t` is `1 / t` for every
  real `t > 0`, unbounded as `t → 0⁺` although `0 ≤ (1 - z) ^ t ≤ 1` on `[0, 1]`;
  `EpsilonEridani.plusOneMinus_one_sub_pow_succ` is the case of the shifted monomial moments,
  `⟨[1 / (1 - z)]₊, (1 - z) ^ (j + 1)⟩ = 1 / (j + 1)`.

## The hypothesis on the test function

The convergence hypothesis on `K` is integrability of `K z * (1 - z)`, which covers both
`1 / (1 - z)` and the kernels `log ^ k (1 - z) / (1 - z)` of higher orders, for which
`K z * (1 - z)` is integrable but unbounded. Continuity of `φ` on `[0, 1]` alone does not
suffice for convergence even for `K z = 1 / (1 - z)`: the function `φ z = 1 / log (e / (1 - z))`,
extended by `φ 1 = 0`, is continuous on `[0, 1]`, but `(φ z - φ 1) / (1 - z)` is not integrable
near `1`. The test functions are therefore required to be a.e.-strongly-measurable and to
satisfy the one-sided Lipschitz bound `|φ z - φ 1| ≤ L * (1 - z)` almost everywhere, which
holds for every function continuous on `[0, 1]` and differentiable on `(0, 1)` with bounded
derivative, in particular for the polynomials `z ^ n` used for moments.

## References

* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006),
  ch. 4.
* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set intervalIntegral
open scoped Interval

/-- The plus functional `[K]₊` attached to a function `K` which may be singular at `1`, paired
with a test function `φ`: `⟨[K]₊, φ⟩ = ∫₀¹ K z * (φ z - φ 1) dz`.

The integral converges under the hypotheses of `intervalIntegrable_plusFunctional_integrand`;
outside
them it takes the junk value of the Bochner integral. -/
noncomputable def plusFunctional (K φ : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, K z * (φ z - φ 1)

/-- The plus distribution `[1 / (1 - z)]₊` paired with a test function `φ`,
`∫₀¹ (φ z - φ 1) / (1 - z) dz`. -/
noncomputable def plusOneMinus (φ : ℝ → ℝ) : ℝ :=
  plusFunctional (fun z => (1 - z)⁻¹) φ

/-- Unfolding lemma for `plusFunctional`, whose body is not exposed. -/
theorem plusFunctional_def (K φ : ℝ → ℝ) :
    plusFunctional K φ = ∫ z in (0 : ℝ)..1, K z * (φ z - φ 1) :=
  (rfl)

/-- Unfolding lemma for `plusOneMinus`, whose body is not exposed. -/
theorem plusOneMinus_def (φ : ℝ → ℝ) :
    plusOneMinus φ = plusFunctional (fun z => (1 - z)⁻¹) φ :=
  (rfl)

private theorem ae_norm_plusFunctional_integrand_le {K φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    ∀ᵐ z ∂volume.restrict (Ioc 0 1), ‖K z * (φ z - φ 1)‖ ≤ L * ‖K z * (1 - z)‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hφ] with z hz hφz
  have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1z]
  nlinarith [mul_le_mul_of_nonneg_left hφz (abs_nonneg (K z))]

/-- **Convergence of the plus functional.** If `K z * (1 - z)` is integrable on `(0, 1]`,
`φ` is a.e.-strongly-measurable there, and the test function satisfies `|φ z - φ 1| ≤ L * (1 - z)`
for almost every `z` there, then the integrand `K z * (φ z - φ 1)` of `⟨[K]₊, φ⟩` is integrable
on `[0, 1]`, even though `K` itself need not be. -/
theorem intervalIntegrable_plusFunctional_integrand {K φ : ℝ → ℝ} {L : ℝ}
    (hK : IntervalIntegrable (fun z => K z * (1 - z)) volume 0 1)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)))
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    IntervalIntegrable (fun z => K z * (φ z - φ 1)) volume 0 1 := by
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  -- `K` is measurable on `(0, 1]`: it agrees with `(K z * (1 - z)) * (1 - z)⁻¹` off `z = 1`.
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) := by
    have hinv : Measurable fun z : ℝ => (1 - z)⁻¹ := (measurable_const.sub measurable_id).inv
    refine (hK.aestronglyMeasurable.mul hinv.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
    have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    simp [mul_assoc, mul_inv_cancel₀ h1z]
  refine (hK.norm.const_mul L).mono_fun' ?_ ?_
  · rw [hIoc]
    exact hKm.mul (hφm.sub aestronglyMeasurable_const)
  · rw [hIoc]
    exact ae_norm_plusFunctional_integrand_le hφ

/-- The endpoint Lipschitz bound controls the plus functional by the integral of the absolute
weighted kernel. The estimate needs only the endpoint bound on the test function, since the
interval integral of a nonintegrable function is zero. -/
theorem abs_plusFunctional_le {K φ : ℝ → ℝ} {L : ℝ}
    (hK : IntervalIntegrable (fun z => K z * (1 - z)) volume 0 1)
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    |plusFunctional K φ| ≤ L * ∫ z in (0 : ℝ)..1, |K z| * (1 - z) := by
  rw [plusFunctional_def, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    ((ae_restrict_iff' measurableSet_Ioc).mp (ae_norm_plusFunctional_integrand_le hφ))
    (hK.norm.const_mul L)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  simp [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.2)]

/-- The integrand of the plus distribution `[1 / (1 - z)]₊` is integrable on `[0, 1]` for every
a.e.-strongly-measurable test function with `|φ z - φ 1| ≤ L * (1 - z)` for almost every
`z ∈ (0, 1]`. -/
theorem intervalIntegrable_plusOneMinus_integrand {φ : ℝ → ℝ} {L : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)))
    (hφ : ∀ᵐ z ∂volume.restrict (Ioc 0 1), |φ z - φ 1| ≤ L * (1 - z)) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 := by
  refine intervalIntegrable_plusFunctional_integrand ?_ hφm hφ
  refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
  rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hz))]

/-- The integrand of the plus distribution `[1 / (1 - z)]₊` is integrable on `[0, 1]` for every
test function that is Lipschitz on `(0, 1]`. -/
theorem intervalIntegrable_plusOneMinus_integrand_of_lipschitzOnWith {φ : ℝ → ℝ} {L : NNReal}
    (hφ : LipschitzOnWith L φ (Ioc 0 1)) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 := by
  refine intervalIntegrable_plusOneMinus_integrand (L := L)
    (hφ.continuousOn.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have h := hφ.dist_le_mul z hz 1 ⟨zero_lt_one, le_rfl⟩
  simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hz.2)] using h

/-- The integrand of the plus distribution `[1 / (1 - z)]₊` is integrable on `[0, 1]` for every
test function that is `Cⁿ` on `[0, 1]` for some `n ≠ 0`, such as the monomials `z ^ n` and the
smooth compactly supported test functions. -/
theorem intervalIntegrable_plusOneMinus_integrand_of_contDiffOn {φ : ℝ → ℝ}
    {n : WithTop ℕ∞} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) (hn : n ≠ 0) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 := by
  obtain ⟨L, hL⟩ := hφ.exists_lipschitzOnWith hn (convex_Icc 0 1) isCompact_Icc
  exact intervalIntegrable_plusOneMinus_integrand_of_lipschitzOnWith (hL.mono Ioc_subset_Icc_self)

/-- A test function whose integrand against `[1 / (1 - z)]₊` is integrable on `[0, 1]` is itself
integrable there: `φ z - φ 1` is that integrand times the bounded factor `1 - z`. Convergence of
`⟨[1 / (1 - z)]₊, φ⟩` therefore needs no separate integrability hypothesis on `φ`. -/
theorem intervalIntegrable_of_plusOneMinus_integrand {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1) :
    IntervalIntegrable φ volume 0 1 := by
  have hsub : IntervalIntegrable (fun z => φ z - φ 1) volume 0 1 :=
    (hφ.congr fun z _ => inv_mul_eq_div _ _).of_div (g := fun z => 1 - z) (by fun_prop)
      (ae_restrict_of_ae <| (Measure.ae_ne volume (1 : ℝ)).mono fun z hz =>
        sub_ne_zero.2 (Ne.symm hz))
  exact (hsub.add (intervalIntegrable_const (c := φ 1))).congr fun z _ => sub_add_cancel _ _

/-- A plus functional depends only on the almost-everywhere class of its kernel on `(0, 1]`. -/
theorem plusFunctional_congr_ae_left {K K' : ℝ → ℝ} (φ : ℝ → ℝ)
    (h : K =ᵐ[volume.restrict (Ioc 0 1)] K') : plusFunctional K φ = plusFunctional K' φ := by
  refine integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  exact h.mono fun z hz => by simp [hz]

/-- A plus functional depends only on the almost-everywhere class of the test function on
`(0, 1]` together with its value at `1`. -/
theorem plusFunctional_congr_ae_right (K : ℝ → ℝ) {φ ψ : ℝ → ℝ}
    (h : φ =ᵐ[volume.restrict (Ioc 0 1)] ψ) (h1 : φ 1 = ψ 1) :
    plusFunctional K φ = plusFunctional K ψ := by
  refine integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  exact h.mono fun z hz => by simp [hz, h1]

/-- A plus functional depends only on the values of the test function on `(0, 1]`. -/
theorem dependsOn_plusFunctional (K : ℝ → ℝ) : DependsOn (plusFunctional K) (Ioc 0 1) :=
  fun _ _ h => plusFunctional_congr_ae_right K
    ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => h z hz) (h 1 ⟨one_pos, le_rfl⟩)

/-- `[1 / (1 - z)]₊` depends only on the values of the test function on `(0, 1]`. -/
theorem dependsOn_plusOneMinus : DependsOn plusOneMinus (Ioc 0 1) := fun _ _ h => by
  rw [plusOneMinus_def, plusOneMinus_def]
  exact dependsOn_plusFunctional _ h

/-- The plus distribution `[1 / (1 - z)]₊` depends only on the almost-everywhere class of the
test function on `(0, 1]` together with its value at `1`. -/
theorem plusOneMinus_congr_ae {φ ψ : ℝ → ℝ}
    (h : φ =ᵐ[volume.restrict (Ioc 0 1)] ψ) (h1 : φ 1 = ψ 1) :
    plusOneMinus φ = plusOneMinus ψ :=
  plusFunctional_congr_ae_right _ h h1

/-- A plus functional annihilates constant test functions. -/
@[simp]
theorem plusFunctional_const_right (K : ℝ → ℝ) (c : ℝ) :
    plusFunctional K (fun _ => c) = 0 := by
  simp [plusFunctional]

/-- The plus distribution `[1 / (1 - z)]₊` annihilates constant test functions. -/
@[simp]
theorem plusOneMinus_const (c : ℝ) : plusOneMinus (fun _ => c) = 0 :=
  plusFunctional_const_right _ c

/-- Scaling the kernel scales the plus functional. Unlike additivity, this needs no
integrability hypothesis: the interval integral commutes with scalar multiplication even when
the integrand is not integrable, both sides then taking the junk value `0`. -/
@[simp]
theorem plusFunctional_const_mul_left (c : ℝ) (K φ : ℝ → ℝ) :
    plusFunctional (fun z => c * K z) φ = c * plusFunctional K φ := by
  simp only [plusFunctional, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Scaling the test function scales the plus functional, with no integrability hypothesis
(see `plusFunctional_const_mul_left`). -/
@[simp]
theorem plusFunctional_const_mul_right (K : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    plusFunctional K (fun z => c * φ z) = c * plusFunctional K φ := by
  simp only [plusFunctional, ← intervalIntegral.integral_const_mul]
  congr 1 with z
  ring

/-- A plus functional is homogeneous on arbitrary test functions, in the scalar-multiplication
form of `plusFunctional_const_mul_right`. -/
@[simp]
theorem plusFunctional_apply_smul (K : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    plusFunctional K (c • φ) = c * plusFunctional K φ := by
  have hφ : c • φ = fun z => c * φ z := funext fun z => by rw [Pi.smul_apply, smul_eq_mul]
  rw [hφ, plusFunctional_const_mul_right]

/-- Scaling the test function scales the pairing with `[1 / (1 - z)]₊`. -/
@[simp]
theorem plusOneMinus_const_mul (c : ℝ) (φ : ℝ → ℝ) :
    plusOneMinus (fun z => c * φ z) = c * plusOneMinus φ :=
  plusFunctional_const_mul_right _ c φ

/-- `[1 / (1 - z)]₊` is homogeneous on arbitrary test functions, in the scalar-multiplication
form of `plusOneMinus_const_mul`. -/
@[simp]
theorem plusOneMinus_apply_smul (c : ℝ) (φ : ℝ → ℝ) :
    plusOneMinus (c • φ) = c * plusOneMinus φ :=
  plusFunctional_apply_smul _ c φ

/-- A plus functional is additive in the kernel. The integrability hypotheses are needed
because the interval integral is additive only on integrable functions: if one integrand
diverges, its integral takes the junk value `0` while the integral of the sum need not. -/
theorem plusFunctional_add_left {K K' φ : ℝ → ℝ}
    (hK : IntervalIntegrable (fun z => K z * (φ z - φ 1)) volume 0 1)
    (hK' : IntervalIntegrable (fun z => K' z * (φ z - φ 1)) volume 0 1) :
    plusFunctional (fun z => K z + K' z) φ = plusFunctional K φ + plusFunctional K' φ := by
  simp only [plusFunctional, add_mul]
  exact intervalIntegral.integral_add hK hK'

/-- A plus functional is additive in the test function, provided both integrands converge
(see `plusFunctional_add_left` for why this is needed). -/
theorem plusFunctional_add_right {K φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => K z * (φ z - φ 1)) volume 0 1)
    (hψ : IntervalIntegrable (fun z => K z * (ψ z - ψ 1)) volume 0 1) :
    plusFunctional K (fun z => φ z + ψ z) = plusFunctional K φ + plusFunctional K ψ := by
  simp only [plusFunctional]
  rw [← intervalIntegral.integral_add hφ hψ]
  congr 1
  ext z
  ring

/-- A plus functional is subtractive in the test function, provided both integrands converge. -/
theorem plusFunctional_sub_right {K φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => K z * (φ z - φ 1)) volume 0 1)
    (hψ : IntervalIntegrable (fun z => K z * (ψ z - ψ 1)) volume 0 1) :
    plusFunctional K (φ - ψ) = plusFunctional K φ - plusFunctional K ψ := by
  simp only [plusFunctional, ← intervalIntegral.integral_sub hφ hψ, Pi.sub_apply]
  congr 1 with z
  ring

/-- The plus functional commutes with finite sums of test functions whose subtracted
integrands are integrable. -/
theorem plusFunctional_finsetSum_right {ι : Type*} {s : Finset ι} {K : ℝ → ℝ}
    {φ : ι → ℝ → ℝ}
    (hφ : ∀ i ∈ s, IntervalIntegrable (fun z => K z * (φ i z - φ i 1)) volume 0 1) :
    plusFunctional K (fun z => ∑ i ∈ s, φ i z) = ∑ i ∈ s, plusFunctional K (φ i) := by
  simp only [plusFunctional_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum hφ

/-- **The plus functional of an integrable kernel splits.** If `K` and `K φ` are integrable on
`[0, 1]`, the subtraction at `z = 1` can be carried out term by term:
`⟨[K]₊, φ⟩ = ∫₀¹ K z φ z dz - φ 1 ∫₀¹ K z dz`. -/
theorem plusFunctional_eq_sub_of_intervalIntegrable {K φ : ℝ → ℝ}
    (hKφ : IntervalIntegrable (fun z => K z * φ z) volume 0 1)
    (hK : IntervalIntegrable K volume 0 1) :
    plusFunctional K φ = (∫ z in (0 : ℝ)..1, K z * φ z) - φ 1 * ∫ z in (0 : ℝ)..1, K z := by
  rw [plusFunctional_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hKφ (hK.const_mul (φ 1))]
  congr 1 with z
  ring

/-- The pairing with `[1 / (1 - z)]₊` is additive in the test function, provided both
integrands converge (for instance under `intervalIntegrable_plusOneMinus_integrand`). -/
theorem plusOneMinus_add {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hψ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    plusOneMinus (fun z => φ z + ψ z) = plusOneMinus φ + plusOneMinus ψ :=
  plusFunctional_add_right hφ hψ

/-- The pairing with `[1 / (1 - z)]₊` is subtractive in the test function, provided both
integrands converge. -/
theorem plusOneMinus_sub {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hψ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    plusOneMinus (φ - ψ) = plusOneMinus φ - plusOneMinus ψ :=
  plusFunctional_sub_right hφ hψ

/-- **The multiplication identity.** Multiplying the test function by `g` moves the plus
prescription onto `g 1` and leaves an ordinary integral:
`⟨[K]₊, g φ⟩ = g 1 ⟨[K]₊, φ⟩ + ∫₀¹ K z (g z - g 1) φ z dz`. For `K z = 1 / (1 - z)` this is the
identity `g z [1 / (1 - z)]₊ = g 1 [1 / (1 - z)]₊ + (g z - g 1) / (1 - z)` of distributions,
whose last term is an ordinary function when `g z - g 1 = O(1 - z)`. -/
theorem plusFunctional_mul_right {K g φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => K z * (φ z - φ 1)) volume 0 1)
    (hg : IntervalIntegrable (fun z => K z * (g z - g 1) * φ z) volume 0 1) :
    plusFunctional K (fun z => g z * φ z) =
      g 1 * plusFunctional K φ + ∫ z in (0 : ℝ)..1, K z * (g z - g 1) * φ z := by
  simp only [plusFunctional, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hφ.const_mul (g 1)) hg]
  congr 1 with z
  ring

/-- The multiplication identity for the plus distribution `[1 / (1 - z)]₊`:
`g z [1 / (1 - z)]₊ = g 1 [1 / (1 - z)]₊ + (g z - g 1) / (1 - z)`, paired with `φ`. -/
theorem plusOneMinus_mul {g φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hg : IntervalIntegrable (fun z => (1 - z)⁻¹ * (g z - g 1) * φ z) volume 0 1) :
    plusOneMinus (fun z => g z * φ z) =
      g 1 * plusOneMinus φ + ∫ z in (0 : ℝ)..1, (1 - z)⁻¹ * (g z - g 1) * φ z :=
  plusFunctional_mul_right hφ hg

/-- The multiplication identity at `g z = z`: `z [1 / (1 - z)]₊ = [1 / (1 - z)]₊ - 1` as
distributions, since `(z - 1) / (1 - z) = -1`. Paired with `φ`,
`⟨[1 / (1 - z)]₊, z φ⟩ = ⟨[1 / (1 - z)]₊, φ⟩ - ∫₀¹ φ z dz`. -/
theorem plusOneMinus_id_mul {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1) :
    plusOneMinus (fun z => z * φ z) = plusOneMinus φ - ∫ z in (0 : ℝ)..1, φ z := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand hφ₁
  have hneg : (fun z => (1 - z)⁻¹ * (z - 1) * φ z) =ᵐ[volume] fun z => -φ z := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz
    have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    field_simp
    ring
  rw [plusOneMinus_mul (g := fun z => z) hφ₁ (hφ.neg.congr_ae (ae_restrict_of_ae hneg.symm)),
    intervalIntegral.integral_congr_ae (hneg.mono fun z hz _ => hz),
    intervalIntegral.integral_neg]
  ring

/-- Ordinary monomial moments of a plus functional are binomial combinations of its shifted
monomial moments. Only the positive powers of `1 - z` contribute, since the constant term
vanishes under the plus prescription. -/
theorem plusFunctional_pow_eq_sum_one_sub_pow_succ {K : ℝ → ℝ} (n : ℕ)
    (hK : ∀ j ∈ Finset.range n,
      IntervalIntegrable (fun z => K z * (1 - z) ^ (j + 1)) volume 0 1) :
    plusFunctional K (fun z => z ^ n) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) *
        plusFunctional K (fun z => (1 - z) ^ (j + 1)) := by
  have hcancel : plusFunctional K (fun z => z ^ n) = plusFunctional K
      (fun z => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * n.choose (j + 1) *
        (1 - z) ^ (j + 1)) := by
    simp only [plusFunctional_def, one_pow, sub_self, zero_pow (Nat.succ_ne_zero _),
      mul_zero, Finset.sum_const_zero, sub_zero, pow_sub_one_eq_sum_one_sub_pow_succ]
  rw [hcancel, plusFunctional_finsetSum_right]
  · simp only [plusFunctional_const_mul_right]
  · intro j hj
    refine ((hK j hj).const_mul ((-1 : ℝ) ^ (j + 1) * n.choose (j + 1))).congr ?_
    intro z _
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
    ring

/-- **The moments of `[1 / (1 - z)]₊` are harmonic numbers**:
`⟨[1 / (1 - z)]₊, z ^ n⟩ = ∫₀¹ (z ^ n - 1) / (1 - z) dz = -H_n`. In the Mellin indexing
`M[f](N) = ∫₀¹ z ^ (N - 1) f z dz` this reads `M[[1 / (1 - z)]₊](N) = -S₁(N - 1)`. -/
@[simp]
theorem plusOneMinus_pow (n : ℕ) : plusOneMinus (fun z => z ^ n) = -(harmonic n : ℝ) := by
  simp only [plusOneMinus_def, plusFunctional_def]
  have hgeom : ∫ z in (0 : ℝ)..1, (1 - z)⁻¹ * (z ^ n - 1) =
      ∫ z in (0 : ℝ)..1, -∑ i ∈ Finset.range n, z ^ i := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
    have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    rw [← geom_sum_mul]
    field_simp
    ring
  simp [hgeom, intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_pow i).intervalIntegrable 0 1, integral_pow, harmonic]

/-- **The moments of a plus distribution at a real index.** The pairing of `[K]₊` with
`z ^ (σ - 1)` is the complex integral `∫₀¹ K z (z ^ (σ - 1) - 1) dz` at the real point `N = σ`.
This is the form in which the moment enters the Mellin transform of a convolution with `[K]₊`,
whose index is complex. -/
theorem ofReal_plusFunctional_rpow_sub_one (K : ℝ → ℝ) (σ : ℝ) :
    ((plusFunctional K fun z => z ^ (σ - 1) : ℝ) : ℂ) =
      ∫ z in (0 : ℝ)..1, (K z : ℂ) * ((z : ℂ) ^ ((σ : ℂ) - 1) - 1) := by
  rw [plusFunctional_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le zero_le_one] at hz
  simp only [Real.one_rpow, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow hz.1]

/-- **The moments of `[1 / (1 - z)]₊` at a real index.** The pairing with `z ^ (σ - 1)` is the
complex integral `∫₀¹ (z ^ (σ - 1) - 1) / (1 - z) dz` at the real point `N = σ`: the case
`K = (1 - z)⁻¹` of `ofReal_plusFunctional_rpow_sub_one`. -/
theorem ofReal_plusOneMinus_rpow_sub_one (σ : ℝ) :
    ((plusOneMinus fun z => z ^ (σ - 1) : ℝ) : ℂ) =
      ∫ z in (0 : ℝ)..1, ((z : ℂ) ^ ((σ : ℂ) - 1) - 1) / (1 - z) := by
  rw [plusOneMinus_def, ofReal_plusFunctional_rpow_sub_one]
  refine intervalIntegral.integral_congr fun z _ => ?_
  push_cast
  ring

/-- **The moments of `[1 / (1 - z)]₊` at a real index are harmonic sums.** For `σ > 0`, the
pairing with `z ^ (σ - 1)` is `-S₁(σ - 1)`, with `S₁` the first harmonic sum continued through the
digamma function (`EpsilonEridani.complexHarmonic`). At `σ = n + 1` this is `plusOneMinus_pow`. -/
theorem ofReal_plusOneMinus_rpow_sub_one_eq_neg_complexHarmonic {σ : ℝ} (hσ : 0 < σ) :
    ((plusOneMinus fun z => z ^ (σ - 1) : ℝ) : ℂ) = -complexHarmonic (σ - 1) := by
  rw [ofReal_plusOneMinus_rpow_sub_one, integral_cpow_sub_one_sub_one_div_one_sub (by simpa)]

/-- The pairing with `(1 - z) ^ t` at a real exponent `t > 0` is `1 / t`. These test functions
vanish at the subtraction point and lie between `0` and `1` on `[0, 1]`, so as `t → 0⁺` the
pairing of `[1 / (1 - z)]₊` with test functions bounded by `1` is unbounded. -/
@[simp]
theorem plusOneMinus_one_sub_rpow {t : ℝ} (ht : 0 < t) :
    plusOneMinus (fun z => (1 - z) ^ t) = 1 / t := by
  rw [plusOneMinus_def, plusFunctional_def]
  calc
    _ = ∫ z in (0 : ℝ)..1, (1 - z) ^ (t - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
      simp [Real.zero_rpow ht.ne', Real.rpow_sub_one (sub_ne_zero.mpr hz.symm), div_eq_inv_mul]
    _ = _ := by
      rw [integral_comp_sub_left (fun s : ℝ => s ^ (t - 1)) 1,
        integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow ht.ne']

/-- The pairing with `(1 - z)^(j + 1)` is `1 / (j + 1)`, the case of
`plusOneMinus_one_sub_rpow` at a positive integer exponent. These shifted monomials vanish
at the subtraction point. -/
@[simp]
theorem plusOneMinus_one_sub_pow_succ (j : ℕ) :
    plusOneMinus (fun z => (1 - z) ^ (j + 1)) = 1 / (j + 1 : ℝ) := by
  have h := plusOneMinus_one_sub_rpow (t := ((j + 1 : ℕ) : ℝ)) (by positivity)
  simp only [Real.rpow_natCast] at h
  exact_mod_cast h

end EpsilonEridani
