/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.Extensions
import EpsilonEridani.Mathematics.Probability.ConditionalProbabilityExtensions
import EpsilonEridani.Mathematics.Probability.Distributions.CompoundPoisson.MomentsExtensions
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant

/-!
# The compound Poisson broadening kernel and its fourth moment

In a medium with a finite total cross section, a parton scatters a random number of times. Let `ν`
be the *scattering intensity*: the density of the medium times the single-scattering differential
cross section, a finite measure on transverse momentum transfers `q`. Its total mass is the mean
number of scatterings per unit path length, the inverse of the mean free path. If the scatterings
are independent, then after a path length `ℓ ≥ 0` their number is Poisson distributed with mean
`ℓ ν(V)`, the momentum transfers are independent with law the normalisation of `ν`, and the
accumulated transverse momentum has the compound Poisson law `compoundPoissonKernel ν ℓ`. This is
the convolution semigroup in path length whose Lévy measure is `ν`, up to the mass of `ν` at zero,
which has no effect. The kernel is defined for every real `ℓ`, with a negative `ℓ` treated as `0`:
its Poisson mean is `ℓ.toNNReal * ν(V)`. The formulas in `ℓ` below are for `ℓ ≥ 0`.

The harmonic-oscillator approximation replaces this kernel by the Gaussian
`harmonicOscillatorKernel qhat ℓ` with `qhat = ∫ ‖q‖² ∂ν`. Let `ν` have a finite fourth moment
and be centred, `∫ q ∂ν = 0`, as it is for every azimuthally symmetric medium. Then the two kernels
have the same second moment, but the approximation is wrong about the fourth moment. The compound
Poisson kernel has

`⟨p⊥⁴⟩ = ℓ ∫ ‖q‖⁴ ∂ν + ℓ² ((∫ ‖q‖² ∂ν)² + 2 ∫∫ ⟪q, q'⟫² ∂ν ∂ν)`,

and on the transverse plane the double integral is at least `(∫ ‖q‖² ∂ν)² / 2`. At every path length
`ℓ ≥ 0` the fourth moment is therefore at least `2 ⟨p⊥²⟩² + ℓ ∫ ‖q‖⁴ ∂ν`, where `2 ⟨p⊥²⟩²` is its
value for the Gaussian kernel. The excess over the Gaussian value is thus at least `ℓ ∫ ‖q‖⁴ ∂ν`.
This lower bound is positive, and the inequality with the Gaussian value strict, when `ℓ > 0` and
`ν` has nonzero mass away from `q = 0`. No azimuthal symmetry beyond `∫ q ∂ν = 0` is needed.

Transverse sizes `r` are conjugate to transverse momenta through Mathlib's `MeasureTheory.charFun`,
`∫ exp (i ⟪p, r⟫)`, without the factor `2π` of `TauCeti.fourierAtom`.

## Main definitions

* `compoundPoissonKernel ν ℓ`: the broadening kernel at path length `ℓ` of a medium with finite
  scattering intensity `ν`.

## Main results

* `compoundPoissonKernel_eq_compoundPoissonMeasure_cond`: the kernel is the compound Poisson law
  with jump intensity `ℓ.toNNReal • ν`, which is `ℓ • ν` for `ℓ ≥ 0`.
* `isPathLengthSemigroup_compoundPoissonKernel`: the compound Poisson kernel is a convolution
  semigroup in path length.
* `charFun_compoundPoissonKernel`, `forall_charFun_compoundPoissonKernel`: its dipole S-matrix is
  `exp (ℓ ∫ (exp (i ⟪q, r⟫) - 1) ∂ν)`, which for an intensity invariant under `q ↦ -q` is
  `exp (-ℓ σDip r)` with the dipole cross section `σDip r = ∫ (1 - cos ⟪q, r⟫) ∂ν`.
* `memLp_id_compoundPoissonKernel`: its moments of order `p < ∞` are finite if those of `ν` are.
* `integral_id_compoundPoissonKernel`: the integral of the transverse momentum, which is its mean
  when the momentum space is complete and `ν` has a finite first moment.
* `integral_norm_sq_compoundPoissonKernel`,
  `integral_norm_pow_four_compoundPoissonKernel_of_integral_eq_zero`: its second moment and, for a
  centred intensity, its fourth moment, when the corresponding moments of `ν` are finite.
* `two_mul_sq_integral_norm_sq_add_le_integral_norm_pow_four_compoundPoissonKernel`: on the
  transverse plane, `2 ⟨p⊥²⟩² + ℓ ∫ ‖q‖⁴ ∂ν ≤ ⟨p⊥⁴⟩`.
* `integral_norm_pow_four_harmonicOscillatorKernel_lt_compoundPoissonKernel`: its fourth moment is
  strictly larger than that of the harmonic-oscillator kernel with the same second moment, for a
  centred intensity that is not concentrated at zero and `ℓ > 0`.

The compound Poisson laws are TauCeti's `TauCeti.Probability.compoundPoissonMeasure`.

## References

* B. G. Zakharov, *Fully quantum treatment of the Landau–Pomeranchuk–Migdal effect in QED and
  QCD*, JETP Lett. 63 (1996) 952.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, chapters 1–2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace EpsilonEridani.Nuclear.Medium

section AddMonoid

variable {V : Type*} [AddMonoid V] [MeasurableSpace V]

/-- The compound Poisson broadening kernel at path length `ℓ` of a medium with scattering intensity
`ν`, the density of the medium times the single-scattering differential cross section: the law of
the sum of a Poisson number, of mean `ℓ.toNNReal * ν(V)`, of independent momentum transfers whose
law is the normalisation of `ν`. The mean is `ℓ ν(V)` for `ℓ ≥ 0`, and a negative `ℓ` is treated as
`0`. For `ℓ ≤ 0`, and for `ν = 0`, the kernel is the point mass `δ₀`. It is meant for a finite
intensity `ν`; when `ν(V) = ∞` it is `δ₀`, by the convention `(∞ : ℝ≥0∞).toNNReal = 0`. -/
noncomputable def compoundPoissonKernel (ν : Measure V) (ℓ : ℝ) : Measure V :=
  compoundPoissonMeasure (ℓ.toNNReal * (ν Set.univ).toNNReal) (cond ν Set.univ)

theorem compoundPoissonKernel_def (ν : Measure V) (ℓ : ℝ) :
    compoundPoissonKernel ν ℓ =
      compoundPoissonMeasure (ℓ.toNNReal * (ν Set.univ).toNNReal) (cond ν Set.univ) :=
  (rfl)

/-- The compound Poisson kernel at path length `ℓ` is the compound Poisson law with jump intensity
`ℓ.toNNReal • ν`, which is `ℓ • ν` for `ℓ ≥ 0` and zero for `ℓ ≤ 0`: its rate is the total mass of
`ℓ.toNNReal • ν`, and its jump law the normalisation of `ℓ.toNNReal • ν`. This is the form in which
TauCeti states its results on laws with a given jump intensity. -/
theorem compoundPoissonKernel_eq_compoundPoissonMeasure_cond (ν : Measure V) (ℓ : ℝ) :
    compoundPoissonKernel ν ℓ =
      compoundPoissonMeasure ((ℓ.toNNReal • ν) Set.univ).toNNReal
        (cond (ℓ.toNNReal • ν) Set.univ) := by
  rcases eq_or_ne ℓ.toNNReal 0 with h | h
  · simp [compoundPoissonKernel_def, h]
  · rw [compoundPoissonKernel_def, ENNReal.smul_def,
      cond_smul (ENNReal.coe_ne_zero.2 h) ENNReal.coe_ne_top, _root_.smul_apply, smul_eq_mul,
      ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

/-- The compound Poisson kernel is a probability measure. -/
instance (ν : Measure V) (ℓ : ℝ) : IsProbabilityMeasure (compoundPoissonKernel ν ℓ) := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond]
  infer_instance

/-- The compound Poisson kernel is measurable in the path length, so that it can be averaged
against a path-length distribution with `MeasureTheory.Measure.bind`. -/
@[fun_prop]
theorem measurable_compoundPoissonKernel (ν : Measure V) :
    Measurable (compoundPoissonKernel ν) := by
  simp only [funext (compoundPoissonKernel_def ν)]
  fun_prop

/-- Without scatterers the compound Poisson kernel is the point mass `δ₀`. -/
@[simp]
theorem compoundPoissonKernel_zero_left (ℓ : ℝ) :
    compoundPoissonKernel (0 : Measure V) ℓ = Measure.dirac 0 := by
  simp [compoundPoissonKernel_def]

/-- At nonpositive path length the compound Poisson kernel is the point mass `δ₀`. -/
@[simp]
theorem compoundPoissonKernel_of_nonpos (ν : Measure V) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    compoundPoissonKernel ν ℓ = Measure.dirac 0 := by
  simp [compoundPoissonKernel_def, Real.toNNReal_of_nonpos hℓ]

/-- At zero path length the compound Poisson kernel is the point mass `δ₀`. -/
theorem compoundPoissonKernel_zero_right (ν : Measure V) :
    compoundPoissonKernel ν 0 = Measure.dirac 0 :=
  compoundPoissonKernel_of_nonpos ν le_rfl

/-- The compound Poisson kernel is a convolution semigroup in path length: the numbers of
scatterings on two consecutive segments of the path are independent Poisson variables, whose means
add. -/
theorem isPathLengthSemigroup_compoundPoissonKernel [MeasurableAdd₂ V] (ν : Measure V) :
    IsPathLengthSemigroup (compoundPoissonKernel ν) := by
  refine isPathLengthSemigroup_iff.2 ⟨compoundPoissonKernel_zero_right ν, fun s t hs ht ↦ ?_⟩
  simp only [compoundPoissonKernel_def]
  rw [compoundPoissonMeasure_conv_compoundPoissonMeasure, Real.toNNReal_add hs ht, add_mul]

end AddMonoid

section Normed

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
  [MeasurableAdd₂ V] {ν : Measure V} [IsFiniteMeasure ν] {ℓ : ℝ}

/-- If the scattering intensity `ν` has a finite moment of order `p < ∞`, then so does the compound
Poisson kernel, at every path length. -/
theorem memLp_id_compoundPoissonKernel {p : ℝ≥0∞} (hp : p ≠ ∞) (hν : MemLp id p ν) (ℓ : ℝ) :
    MemLp id p (compoundPoissonKernel ν ℓ) := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond]
  exact memLp_id_compoundPoissonMeasure_cond hp hν.smul_measure_nnreal

/-- The Bochner integral of the transverse momentum under the compound Poisson kernel at path
length `ℓ ≥ 0` is `ℓ ∫ q ∂ν`. This is an identity of Bochner integrals, with their conventional
values: if `V` is not complete, or if `ν` has no finite first moment, both sides are `0` by
convention and say nothing about a mean or about drag. If `V` is complete and `ν` has a finite
first moment, then so does the kernel (`memLp_id_compoundPoissonKernel` with `p = 1`), and the
integral is the mean transverse momentum; for a centred intensity it vanishes, and there is no
transverse drag. -/
@[simp]
theorem integral_id_compoundPoissonKernel [NormedSpace ℝ V] (hℓ : 0 ≤ ℓ) :
    ∫ p, p ∂compoundPoissonKernel ν ℓ = ℓ • ∫ q, q ∂ν := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond, integral_id_compoundPoissonMeasure_cond,
    integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal ℓ hℓ]

end Normed

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {ν : Measure V} [IsFiniteMeasure ν] {ℓ : ℝ}

/-- The dipole S-matrix of the compound Poisson kernel: its characteristic function at transverse
size `r` and path length `ℓ ≥ 0` is `exp (ℓ ∫ (exp (i ⟪q, r⟫) - 1) ∂ν)`, the Lévy–Khintchine formula
for the finite Lévy measure `ν` without Gaussian part or drift. -/
theorem charFun_compoundPoissonKernel (hℓ : 0 ≤ ℓ) (r : V) :
    charFun (compoundPoissonKernel ν ℓ) r =
      Complex.exp (ℓ * ∫ q, (Complex.exp (⟪q, r⟫ * Complex.I) - 1) ∂ν) := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond, charFun_compoundPoissonMeasure_cond,
    integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal ℓ hℓ, Complex.real_smul]

/-- For a scattering intensity invariant under `q ↦ -q`, the compound Poisson kernel is a
probability measure with dipole S-matrix `exp (-t σDip)` at every path length `t ≥ 0`, where the
dipole cross section is `σDip r = ∫ (1 - cos ⟪q, r⟫) ∂ν`. -/
theorem forall_charFun_compoundPoissonKernel [ν.IsNegInvariant] :
    ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (compoundPoissonKernel ν t) ∧
      charFun (compoundPoissonKernel ν t) =
        fun r => ((Real.exp (-t * ∫ q, (1 - Real.cos ⟪q, r⟫) ∂ν) : ℝ) : ℂ) := by
  refine fun t ht ↦ ⟨inferInstance, funext fun r ↦ ?_⟩
  -- `isNegInvariant_iff_forall_charFun_im_eq_zero` would need `[CompleteSpace V]`.
  have him : (charFun ν r).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← charFun_neg_measure, Measure.IsNegInvariant.neg_eq_self]
  have hre : charFun ν r = ((∫ q, Real.cos ⟪q, r⟫ ∂ν : ℝ) : ℂ) := by
    rw [TauCeti.integral_cos_inner_eq_re_charFun]
    exact Complex.ext rfl him
  have hcos : Integrable (fun q ↦ Real.cos ⟪q, r⟫) ν :=
    .of_bound (by fun_prop) 1 (.of_forall fun q ↦ Real.abs_cos_le_one _)
  rw [charFun_compoundPoissonKernel ht,
    integral_sub (TauCeti.integrable_exp_inner_mul_I r) (integrable_const _), ← charFun_apply, hre,
    integral_sub (integrable_const _) hcos]
  simp only [integral_const, smul_eq_mul, mul_one, Complex.real_smul]
  push_cast
  ring_nf

variable [CompleteSpace V]

/-- The second moment of the compound Poisson kernel at path length `ℓ ≥ 0` is
`⟨p⊥²⟩ = ℓ ∫ ‖q‖² ∂ν + ℓ² ‖∫ q ∂ν‖²`: diffusive broadening, linear in the path length, and
the square of the mean transverse momentum. -/
theorem integral_norm_sq_compoundPoissonKernel (hν : MemLp id 2 ν) (hℓ : 0 ≤ ℓ) :
    ∫ p, ‖p‖ ^ 2 ∂compoundPoissonKernel ν ℓ =
      ℓ * ∫ q, ‖q‖ ^ 2 ∂ν + ℓ ^ 2 * ‖∫ q, q ∂ν‖ ^ 2 := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond,
    integral_norm_sq_compoundPoissonMeasure_cond hν.smul_measure_nnreal]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal ℓ hℓ, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hℓ, mul_pow]

/-- The second moment of the compound Poisson kernel of a centred scattering intensity is
`⟨p⊥²⟩ = ℓ ∫ ‖q‖² ∂ν` for `ℓ ≥ 0`: broadening is linear in the path length, with
transport coefficient `qhat = ∫ ‖q‖² ∂ν`. -/
theorem integral_norm_sq_compoundPoissonKernel_of_integral_eq_zero (hν : MemLp id 2 ν)
    (hν0 : ∫ q, q ∂ν = 0) (hℓ : 0 ≤ ℓ) :
    ∫ p, ‖p‖ ^ 2 ∂compoundPoissonKernel ν ℓ = ℓ * ∫ q, ‖q‖ ^ 2 ∂ν := by
  simp [integral_norm_sq_compoundPoissonKernel hν hℓ, hν0]

/-- The fourth moment of the compound Poisson kernel of a centred scattering intensity is
`⟨p⊥⁴⟩ = ℓ ∫ ‖q‖⁴ ∂ν + ℓ² ((∫ ‖q‖² ∂ν)² + 2 ∫∫ ⟪q, q'⟫² ∂ν ∂ν)` for `ℓ ≥ 0`: a contribution of
single scatterings, linear in the path length, and one of pairs of distinct scatterings. -/
theorem integral_norm_pow_four_compoundPoissonKernel_of_integral_eq_zero (hν : MemLp id 4 ν)
    (hν0 : ∫ q, q ∂ν = 0) (hℓ : 0 ≤ ℓ) :
    ∫ p, ‖p‖ ^ 4 ∂compoundPoissonKernel ν ℓ = ℓ * ∫ q, ‖q‖ ^ 4 ∂ν +
      ℓ ^ 2 * ((∫ q, ‖q‖ ^ 2 ∂ν) ^ 2 + 2 * ∫ q, ∫ q', ⟪q, q'⟫ ^ 2 ∂ν ∂ν) := by
  rw [compoundPoissonKernel_eq_compoundPoissonMeasure_cond,
    integral_norm_pow_four_compoundPoissonMeasure_cond_of_integral_eq_zero
      hν.smul_measure_nnreal (by rw [integral_smul_nnreal_measure, hν0, smul_zero])]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal ℓ hℓ, smul_eq_mul,
    integral_const_mul]
  ring

end InnerProductSpace

variable {ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure ν] {ℓ : ℝ}

/-- On the transverse plane, the fourth moment of the compound Poisson kernel of a centred
scattering intensity exceeds `2 ⟨p⊥²⟩²`, its value for a harmonic-oscillator kernel, by at least the
single-scattering contribution `ℓ ∫ ‖q‖⁴ ∂ν`, for `ℓ ≥ 0`. -/
theorem two_mul_sq_integral_norm_sq_add_le_integral_norm_pow_four_compoundPoissonKernel
    (hν : MemLp id 4 ν) (hν0 : ∫ q, q ∂ν = 0) (hℓ : 0 ≤ ℓ) :
    2 * (∫ p, ‖p‖ ^ 2 ∂compoundPoissonKernel ν ℓ) ^ 2 + ℓ * ∫ q, ‖q‖ ^ 4 ∂ν ≤
      ∫ p, ‖p‖ ^ 4 ∂compoundPoissonKernel ν ℓ := by
  have hν2 : MemLp id 2 ν := hν.mono_exponent (by norm_num)
  have h := hν2.sq_integral_norm_sq_le_finrank_mul_integral_integral_norm_inner_sq (𝕜 := ℝ)
  rw [finrank_euclideanSpace_fin] at h
  rw [integral_norm_sq_compoundPoissonKernel_of_integral_eq_zero hν2 hν0 hℓ,
    integral_norm_pow_four_compoundPoissonKernel_of_integral_eq_zero hν hν0 hℓ]
  simp only [id_eq, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs] at h
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ℓ)]

/-- **The harmonic-oscillator approximation underestimates the fourth moment.** Let `ν` be a
centred finite scattering intensity on the transverse plane with finite fourth moment that is not
concentrated at zero momentum transfer. At every path length `ℓ > 0`, the compound Poisson kernel
has a strictly larger fourth moment than the harmonic-oscillator kernel with `qhat = ∫ ‖q‖² ∂ν`,
which has the same second moment (`integral_norm_sq_compoundPoissonKernel_of_integral_eq_zero`,
`integral_norm_sq_harmonicOscillatorKernel`). -/
theorem integral_norm_pow_four_harmonicOscillatorKernel_lt_compoundPoissonKernel
    (hν : MemLp id 4 ν) (hν0 : ∫ q, q ∂ν = 0) (hν_ne : ν {0}ᶜ ≠ 0) (hℓ : 0 < ℓ) :
    ∫ p, ‖p‖ ^ 4 ∂harmonicOscillatorKernel (∫ q, ‖q‖ ^ 2 ∂ν) ℓ <
      ∫ p, ‖p‖ ^ 4 ∂compoundPoissonKernel ν ℓ := by
  have hqhat : 0 ≤ (∫ q, ‖q‖ ^ 2 ∂ν) * ℓ :=
    mul_nonneg (integral_nonneg fun q ↦ by positivity) hℓ.le
  have hpos : 0 < ∫ q, ‖q‖ ^ 4 ∂ν := by
    have hsupp : Function.support (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q‖ ^ 4) = {0}ᶜ := by
      ext
      simp
    rw [integral_pos_iff_support_of_nonneg (fun q ↦ by positivity)
      (by exact hν.integrable_norm_pow'), hsupp]
    exact pos_iff_ne_zero.2 hν_ne
  have h := two_mul_sq_integral_norm_sq_add_le_integral_norm_pow_four_compoundPoissonKernel
    hν hν0 hℓ.le
  rw [integral_norm_sq_compoundPoissonKernel_of_integral_eq_zero (hν.mono_exponent (by norm_num))
    hν0 hℓ.le] at h
  rw [integral_norm_pow_four_harmonicOscillatorKernel hqhat, mul_comm _ ℓ]
  linarith [mul_pos hℓ hpos]

end EpsilonEridani.Nuclear.Medium
