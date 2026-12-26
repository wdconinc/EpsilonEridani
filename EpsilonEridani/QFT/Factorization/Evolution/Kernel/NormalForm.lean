/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Asymptotics.Inv
public import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Basic
public import EpsilonEridani.Mathematics.HarmonicSum.Asymptotics
public import EpsilonEridani.Mathematics.Topology.Algebra.Support
public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import Mathlib.Analysis.Distribution.TestFunction
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.NonIntegrableExtensions
import TauCeti.Logic.Function.DependsOn
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.Distribution

/-!
# Splitting kernels in distributional normal form

A collinear splitting kernel is not a function of the momentum fraction `z`. The diagonal
kernels have a non-integrable `1 / (1 - z)` singularity, regulated by the plus prescription,
and a `δ(1 - z)` term from virtual corrections. The momentum and quark-number sum rules are
identities between functionals, so they cannot be stated for a function with "the plus
prescription understood".

This file records a kernel in the normal form

  `P = r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)`,

with a regular part `r`, integrable on the unit interval against the test functions in use,
a coefficient `p` of the plus distribution `[1 / (1 - z)]₊` and a coefficient `d` of
`δ(1 - z)`. The kernel acts on a test function `φ` by

  `⟨P, φ⟩ = ∫₀¹ r z * φ z dz + p ⟨[1 / (1 - z)]₊, φ⟩ + d φ 1`.

Its Mellin moment is the pairing with `z ^ (N - 1)`, indexed so that quark number is the moment
at `N = 1` and the momentum fraction the moment at `N = 2`, as for `Convolution.mellinDis`. The
moment-space evolution of `Evolution/MomentSpace.lean` indexes by the power of `z` instead
(`momentumMomentIndex = 1`, `valenceMomentIndex = 0`), so `KernelForm.moment P (n + 1)` is its
index-`n` moment. At natural indices the moments of the plus part are harmonic numbers
(`EpsilonEridani.plusOneMinus_pow`).

The regular part is a function on `ℝ`. Only its almost-everywhere class on `(0, 1]` enters the
pairing (`KernelForm.pairing_congr_ae_left`), as for the densities on which kernels act, whose
support in `[0, 1]` is likewise a hypothesis and not part of their type.

Conversely, the normal form is unique: a kernel whose regular part is locally integrable on
`(0, 1]` is determined, up to that almost-everywhere class, by its action on the smooth compactly
supported test functions `𝓓((0, ∞), ℝ)` of `Mathlib.Analysis.Distribution.TestFunction`
(`KernelForm.forall_pairing_eq_iff`). Test functions supported in `(0, 1)` see the regular part
and the plus part only through the function `r(z) + p / (1 - z)`, which the du Bois-Reymond
lemma determines almost everywhere; local integrability of `r` at `z = 1` then separates `p`, and
a test function that does not vanish at `z = 1` recovers `d`. Without the restriction to test
functions vanishing near `z = 0` the pairing would not converge for regular parts such as that of
`P_gq`, which is not integrable at `z = 0`.

The pairing and the moments are total functions. Where the integral defining them does not
converge they take the junk value of the Bochner integral, as `EpsilonEridani.plusFunctional`
does, so a closed-form evaluation of a moment carries the hypothesis on `N` under which it
converges.

## Main definitions

* `EpsilonEridani.QFT.Factorization.Evolution.KernelForm`: a kernel in normal form.
* `KernelForm.pairing P φ`: the action `⟨P, φ⟩` of the kernel on a test function.
* `KernelForm.moment P N`: the Mellin moment `⟨P, z ^ (N - 1)⟩` at a real index `N`.

## Main results

* `KernelForm.pairing_pow`: the pairing with `z ^ n` is
  `∫₀¹ r z * z ^ n dz - p H_n + d`, with `H_n` the `n`-th harmonic number.
* `KernelForm.moment_natCast_add_one`: the moments at natural indices are pairings with natural
  powers.
* `KernelForm.mellinDis_regular_eq_moment`: for a kernel without plus and delta parts the moment
  is the Mellin transform `Convolution.mellinDis` of its regular part.
* `KernelForm.convolve_pairing_of_mem`: on `(0, 1]` the convolution of a kernel with a density
  is the Mellin convolution with its regular part, plus `p` times the convolution with
  `[1 / (1 - z)]₊`, plus `d` times the density.
* `KernelForm.mellinDis_convolve_pairing`, `KernelForm.mellinDisConvergent_convolve_pairing`: the
  convolution theorem `M[P ⊗ f](N) = (M[r](N) + p ∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz + d) M[f](N)`
  at a complex index for the convolution `CoefficientFunctional.convolve P.pairing f` of a kernel
  with a density, and the convergence of its transform, given the convergence of the transforms
  of the regular part and of the density and, unless the kernel has no plus part, the joint
  integrability required by `CoefficientFunctional.mellinDis_convolve_plusOneMinus`.
  `KernelForm.mellinDis_convolve_pairing_ofReal` is its form `M[P ⊗ f](σ) = M[P](σ) M[f](σ)` at a
  real index.
* `KernelForm.mellinDis_convolve_pairing_eq_sub_complexHarmonic_add_mul`: for `Re N > 0` the plus
  part contributes `-p S₁(N - 1)`, with `S₁` the continued harmonic sum, so that
  `M[P ⊗ f](N) = (M[r](N) - p S₁(N - 1) + d) M[f](N)` at every complex index of the half-plane.
* `KernelForm.ofReal_moment_eq_integral_sub_complexHarmonic_add`: the moment at a real index
  `σ > 0` is `∫₀¹ r z z ^ (σ - 1) dz - p S₁(σ - 1) + d`, the real-index form of
  `KernelForm.pairing_pow`.
* `KernelForm.pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne`: the pairing is the
  coefficient functional `ofRegular r + p • plusOneMinus + deltaAtOne d` of
  `EpsilonEridani.QFT.Factorization.Convolution.Functional`.
* `KernelForm.dependsOn_pairing`, `KernelForm.pairing_apply_smul`: the pairing depends only on
  the values of the test function on `(0, 1]` and is homogeneous in it, as the scheme-change
  theorems of `EpsilonEridani.QFT.Factorization.Theorems.Framework.SchemeChange` require.
* `KernelForm.pairing_apply_sub`: the pairing is subtractive in the test function where its
  integrals converge.
* `KernelForm.pairing_eq_plusFunctional_add`: a kernel with an integrable regular part `r` is the
  plus distribution `[p / (1 - z) + r]₊` plus `(d + ∫₀¹ r z dz) δ(1 - z)`.
* `KernelForm.pairing_eq_integral_of_apply_one_eq_zero`: on a test function vanishing at `z = 1`
  the kernel acts as the function `r(z) + p / (1 - z)`.
* `KernelForm.pairing_eq_integral_of_tsupport_subset`: on a continuous test function supported in
  `(0, 1)` the kernel acts as the function `r(z) + p / (1 - z)`, with no integrability hypothesis
  beyond local integrability of `r` on `(0, 1)`.
* `KernelForm.pairing_comp_one_sub_of_tsupport_subset`: if the reflection `z ↦ 1 - z` carries the
  function `r_P(z) + p_P / (1 - z)` of one kernel to that of another, then the reflection carries
  the first kernel to the second as distributions on `(0, 1)`.
* `KernelForm.pairing_congr_ae_left`, `KernelForm.pairing_congr_ae_right`,
  `KernelForm.moment_congr_ae`: the pairing sees only the almost-everywhere class of the regular
  part on `(0, 1]` and of the test function there together with its value `φ 1`.
* `KernelForm.forall_pairing_eq_iff`, with its components
  `KernelForm.regular_ae_eq_of_forall_pairing_eq`, `KernelForm.plusCoeff_eq_of_forall_pairing_eq`
  and `KernelForm.deltaCoeff_eq_of_forall_pairing_eq`: uniqueness of the normal form. Two kernels
  with locally integrable regular parts pair equally with every test function on `(0, ∞)` if and
  only if their regular parts agree almost everywhere on `(0, 1]` and their coefficients agree.
* `KernelForm.pairing_smul`, `KernelForm.moment_smul`: the pairing is homogeneous in the kernel, for
  the action of `ℝ` on kernels.
* `KernelForm.isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv`:
  if the natural moments of the regular part are `O(1/N)`, the moment is
  `-p (log N + γ_E) + d + O(1/N)` as `N → ∞` through the natural numbers, with `γ_E` the
  Euler–Mascheroni constant.
* `KernelForm.isBigO_moment_add_plusCoeff_mul_log_one`: an expansion
  `P.moment N = -p (log N + γ_E) + d + O(1)` has leading behaviour `P.moment N = -p log N + O(1)`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3.
* The test functions `𝓓((0, ∞), ℝ)` are the bundled test functions of
  `Mathlib.Analysis.Distribution.TestFunction` (Luigi Massacci, Anatole Dedecker), and the
  uniqueness argument is driven by the injectivity of locally integrable functions as
  distributions, `Distribution.ofFun_injective` of `Mathlib.Analysis.Distribution.Distribution`
  (Anatole Dedecker, Luigi Massacci), a form of the fundamental lemma of the calculus of
  variations `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (Sébastien Gouëzel).
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set

/-- A splitting kernel in the distributional normal form
`r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` on the momentum-fraction interval: a regular part `r`,
the coefficient `p` of the plus distribution `[1 / (1 - z)]₊`, and the coefficient `d` of
`δ(1 - z)`. -/
@[ext]
structure KernelForm where
  /-- The regular part, integrated against test functions over `[0, 1]`. -/
  regular : ℝ → ℝ
  /-- The coefficient of the plus distribution `[1 / (1 - z)]₊`. -/
  plusCoeff : ℝ
  /-- The coefficient of `δ(1 - z)`. -/
  deltaCoeff : ℝ

namespace KernelForm

/-- The action of a kernel in normal form on a test function `φ`:
`⟨P, φ⟩ = ∫₀¹ r z * φ z dz + p ⟨[1 / (1 - z)]₊, φ⟩ + d φ 1`.

Integrability of `r * φ` on `[0, 1]` together with the hypotheses of
`EpsilonEridani.intervalIntegrable_plusOneMinus_integrand` on `φ` is sufficient for both integrals
to converge. Where an integral does not converge, its term takes the junk value of the Bochner
integral. -/
noncomputable def pairing (P : KernelForm) (φ : ℝ → ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..1, P.regular z * φ z) + P.plusCoeff * plusOneMinus φ + P.deltaCoeff * φ 1

/-- Unfolding lemma for `KernelForm.pairing`, whose body is not exposed. -/
theorem pairing_def (P : KernelForm) (φ : ℝ → ℝ) :
    P.pairing φ =
      (∫ z in (0 : ℝ)..1, P.regular z * φ z) + P.plusCoeff * plusOneMinus φ +
        P.deltaCoeff * φ 1 :=
  (rfl)

/-- **A kernel in normal form is a coefficient functional.** Acting on test functions, the kernel
`r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` is the sum of the coefficient functionals
`CoefficientFunctional.ofRegular r`, `p • plusOneMinus` and `CoefficientFunctional.deltaAtOne d`.
-/
theorem pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne (P : KernelForm) :
    P.pairing = CoefficientFunctional.ofRegular P.regular + P.plusCoeff • plusOneMinus +
      CoefficientFunctional.deltaAtOne P.deltaCoeff := by
  ext φ
  simp only [pairing_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    CoefficientFunctional.ofRegular_apply, CoefficientFunctional.deltaAtOne_apply,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- A kernel in normal form depends only on the values of the test function on `(0, 1]`. -/
theorem dependsOn_pairing (P : KernelForm) : DependsOn P.pairing (Ioc 0 1) := by
  rw [pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne]
  exact (((CoefficientFunctional.dependsOn_ofRegular _).add (dependsOn_plusOneMinus.smul _)).add
    (CoefficientFunctional.dependsOn_deltaAtOne _)).mono
    (union_subset (union_subset subset_rfl subset_rfl) (singleton_subset_iff.mpr ⟨one_pos, le_rfl⟩))

/-- A kernel in normal form is homogeneous on arbitrary test functions. -/
@[simp]
theorem pairing_apply_smul (P : KernelForm) (c : ℝ) (φ : ℝ → ℝ) :
    P.pairing (c • φ) = c * P.pairing φ := by
  rw [pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CoefficientFunctional.ofRegular_apply_smul,
    plusOneMinus_apply_smul, CoefficientFunctional.deltaAtOne_apply_smul]
  ring

/-- A kernel in normal form is subtractive on test functions against which its regular part is
integrable, provided that it has no plus part or the integrands of both test functions against
`[1 / (1 - z)]₊` converge. -/
theorem pairing_apply_sub (P : KernelForm) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => P.regular z * φ z) volume 0 1)
    (hψ : IntervalIntegrable (fun z => P.regular z * ψ z) volume 0 1)
    (hplus : P.plusCoeff = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    P.pairing (φ - ψ) = P.pairing φ - P.pairing ψ := by
  have h : P.plusCoeff * plusOneMinus (φ - ψ) =
      P.plusCoeff * plusOneMinus φ - P.plusCoeff * plusOneMinus ψ := by
    rcases hplus with h0 | ⟨hφ', hψ'⟩
    · simp only [h0, zero_mul, sub_zero]
    · rw [plusOneMinus_sub hφ' hψ', mul_sub]
  simp only [pairing_def, h, Pi.sub_apply, mul_sub, intervalIntegral.integral_sub hφ hψ]
  ring

/-- The Mellin moment `M[P](N) = ⟨P, z ^ (N - 1)⟩` of a kernel, at a real index `N`. Quark
number is the moment at `N = 1` and the momentum fraction the moment at `N = 2`: this is the
literature's index convention, that of `Convolution.mellinDis`, the transform of functions it
extends (`mellinDis_regular_eq_moment`). It is shifted by one from the convention of
`EpsilonEridani.Particles.Parton.PDF.mellinMoment` (`∫ x ^ n * f`) used by the moment-space
evolution of `Evolution/MomentSpace.lean`: `P.moment (n + 1)` is the index-`n` moment there, so
the momentum moment `P.moment 2` sits at `momentumMomentIndex = 1` and the quark-number moment
`P.moment 1` at `valenceMomentIndex = 0`.

The regular part contributes `∫₀¹ z ^ (N - 1) r z dz`, whose convergence depends on `r`; every
statement that evaluates the moment in closed form carries the hypothesis on `N` under which it
converges. For a regular part integrable away from `z = 0`, as those of the leading-order kernels
are, it converges for `N` in a half-line determined by the singularity of `r` at `z = 0`. Where it
does not converge the moment takes the junk value of the Bochner integral, not a value of the
analytic continuation of the moment in `N`. -/
noncomputable def moment (P : KernelForm) (N : ℝ) : ℝ :=
  P.pairing fun z => z ^ (N - 1)

/-- Unfolding lemma for `KernelForm.moment`, whose body is not exposed. -/
theorem moment_def (P : KernelForm) (N : ℝ) : P.moment N = P.pairing fun z => z ^ (N - 1) :=
  (rfl)

/-- At the natural index `n + 1` the Mellin moment is the pairing with the monomial `z ^ n`. -/
theorem moment_natCast_add_one (P : KernelForm) (n : ℕ) :
    P.moment (n + 1) = P.pairing fun z => z ^ n := by
  simp only [moment_def, add_sub_cancel_right, Real.rpow_natCast]

/-- **The pairing sees only the almost-everywhere class of the regular part.** Two kernels with
the same coefficients whose regular parts agree almost everywhere on `(0, 1]` pair equally with
every test function. -/
theorem pairing_congr_ae_left {P Q : KernelForm}
    (hr : P.regular =ᵐ[volume.restrict (Ioc 0 1)] Q.regular) (hp : P.plusCoeff = Q.plusCoeff)
    (hd : P.deltaCoeff = Q.deltaCoeff) (φ : ℝ → ℝ) : P.pairing φ = Q.pairing φ := by
  have hint : (∫ z in (0 : ℝ)..1, P.regular z * φ z) = ∫ z in (0 : ℝ)..1, Q.regular z * φ z := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le zero_le_one]
    exact hr.mono fun z hz => by simp [hz]
  rw [pairing_def, pairing_def, hint, hp, hd]

/-- **The pairing sees only the almost-everywhere class of the test function** on `(0, 1]`,
together with its value `φ 1`, which the delta part evaluates and the plus part subtracts. -/
theorem pairing_congr_ae_right (P : KernelForm) {φ ψ : ℝ → ℝ}
    (h : φ =ᵐ[volume.restrict (Ioc 0 1)] ψ) (h1 : φ 1 = ψ 1) : P.pairing φ = P.pairing ψ := by
  have hint : (∫ z in (0 : ℝ)..1, P.regular z * φ z) = ∫ z in (0 : ℝ)..1, P.regular z * ψ z := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le zero_le_one]
    exact h.mono fun z hz => by simp [hz]
  rw [pairing_def, pairing_def, hint, plusOneMinus_congr_ae h h1, h1]

/-- Two kernels with the same coefficients whose regular parts agree almost everywhere on
`(0, 1]` have the same Mellin moments. -/
theorem moment_congr_ae {P Q : KernelForm}
    (hr : P.regular =ᵐ[volume.restrict (Ioc 0 1)] Q.regular) (hp : P.plusCoeff = Q.plusCoeff)
    (hd : P.deltaCoeff = Q.deltaCoeff) (N : ℝ) : P.moment N = Q.moment N :=
  pairing_congr_ae_left hr hp hd _

/-- For a kernel without plus and delta parts the Mellin moment is the Mellin transform
`Convolution.mellinDis` of its regular part, in the same index convention: both are
`∫₀¹ z ^ (N - 1) r z dz`. -/
theorem mellinDis_regular_eq_moment {P : KernelForm} (hp : P.plusCoeff = 0)
    (hd : P.deltaCoeff = 0) (N : ℝ) :
    Convolution.mellinDis P.regular N = P.moment N := by
  simp only [moment_def, pairing_def, hp, hd, zero_mul, add_zero]
  rw [Convolution.mellinDis, intervalIntegral.integral_of_le zero_le_one,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_sub,
    Complex.ofReal_one]
  exact mul_comm _ _

/-- **The convolution of a kernel in normal form with a density.** On `(0, 1]` the convolution
`P ⊗ f` is the Mellin convolution of the regular part with `f`, plus the plus coefficient times
the convolution of `[1 / (1 - z)]₊` with `f`, plus the delta coefficient times `f`, which
`δ(1 - z)` reproduces. -/
theorem convolve_pairing_of_mem (P : KernelForm) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    CoefficientFunctional.convolve P.pairing f x =
      Convolution.mellinConv P.regular f x +
        P.plusCoeff * CoefficientFunctional.convolve plusOneMinus f x + P.deltaCoeff * f x := by
  rw [pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne, CoefficientFunctional.convolve_add,
    CoefficientFunctional.convolve_add, CoefficientFunctional.convolve_smul,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hx.1,
    CoefficientFunctional.convolve_deltaAtOne _ _ hx.2]

private theorem convolve_pairing_ae_eq (P : KernelForm) (f : ℝ → ℝ) :
    CoefficientFunctional.convolve P.pairing f =ᵐ[volume.restrict (Ioc 0 1)] fun x =>
      Convolution.mellinConv P.regular f x +
        P.plusCoeff * CoefficientFunctional.convolve plusOneMinus f x + P.deltaCoeff * f x :=
  (ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun _ hx => convolve_pairing_of_mem P f hx)

/-- The plus part `p ([1 / (1 - z)]₊ ⊗ f)` of the convolution has a convergent Mellin transform
when `p = 0` or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f` converges absolutely. -/
private theorem mellinDisConvergent_plusCoeff_mul_convolve (P : KernelForm) {f : ℝ → ℝ} {N : ℂ}
    (hint : P.plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent
      (fun x => P.plusCoeff * CoefficientFunctional.convolve plusOneMinus f x) N := by
  rcases hint with h0 | hint
  · simpa only [h0, zero_mul] using Convolution.mellinDisConvergent_zero N
  · exact (CoefficientFunctional.mellinDisConvergent_convolve_plusOneMinus hint).const_mul _

/-- If the Mellin transforms of the regular part and of the density converge at `N`, and either
the kernel has no plus part or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f` converges absolutely
as a double integral over the unit square, then the Mellin transform of the convolution `P ⊗ f`
converges at `N`. -/
theorem mellinDisConvergent_convolve_pairing (P : KernelForm) {f : ℝ → ℝ} {N : ℂ}
    (hr : Convolution.MellinDisConvergent P.regular N) (hf : Convolution.MellinDisConvergent f N)
    (hint : P.plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (CoefficientFunctional.convolve P.pairing f) N :=
  (Convolution.mellinDisConvergent_congr_ae (convolve_pairing_ae_eq P f)).2
    (((hr.mellinConv hf).add (mellinDisConvergent_plusCoeff_mul_convolve P hint)).add
      (hf.const_mul _))

/-- **The convolution theorem for kernels in normal form.** At an index `N` at which the Mellin
transforms of the regular part and of the density converge, and either the kernel has no plus part
or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f` converges absolutely as a double integral over the
unit square, the Mellin
transform of the convolution `P ⊗ f` is
`(M[r](N) + p ∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz + d) M[f](N)`. The regular part contributes
through `Convolution.mellinDis_mellinConv`, the plus part through
`CoefficientFunctional.mellinDis_convolve_plusOneMinus` and the delta part, which acts as
multiplication (`CoefficientFunctional.convolve_deltaAtOne`), through its coefficient. The
integrability hypothesis holds for every density `x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`,
`α < Re N` and `0 < Re N`
(`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith` in
`CoefficientFunctional`). At a real index the first factor is the moment `P.moment σ`
(`mellinDis_convolve_pairing_ofReal`). -/
theorem mellinDis_convolve_pairing (P : KernelForm) {f : ℝ → ℝ} {N : ℂ}
    (hr : Convolution.MellinDisConvergent P.regular N) (hf : Convolution.MellinDisConvergent f N)
    (hint : P.plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (CoefficientFunctional.convolve P.pairing f) N =
      (Convolution.mellinDis P.regular N +
        P.plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) + P.deltaCoeff) *
        Convolution.mellinDis f N := by
  -- The regular part, through the convolution theorem for integrable kernels.
  have hc := hr.mellinConv hf
  have hreg := Convolution.mellinDis_mellinConv hr hf
  -- The plus part, through the convolution theorem for `[1 / (1 - z)]₊`.
  have hp := mellinDisConvergent_plusCoeff_mul_convolve P hint
  have hplus : Convolution.mellinDis
      (fun x => P.plusCoeff * CoefficientFunctional.convolve plusOneMinus f x) N =
      P.plusCoeff * ((∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) *
        Convolution.mellinDis f N) := by
    rw [Convolution.mellinDis_const_mul]
    rcases hint with h0 | hint
    · simp [h0]
    · rw [CoefficientFunctional.mellinDis_convolve_plusOneMinus hf hint]
  -- The delta part, which acts as multiplication by its coefficient.
  have hdelta := Convolution.mellinDis_const_mul P.deltaCoeff f N
  rw [Convolution.mellinDis_congr_ae (convolve_pairing_ae_eq P f),
    Convolution.mellinDis_add _ _ _ (hc.add hp) (hf.const_mul _),
    Convolution.mellinDis_add _ _ _ hc hp, hreg, hplus, hdelta]
  ring

/-- **The convolution theorem for kernels in normal form at a real index.** At a real index `σ`
at which the Mellin transforms of the regular part and of the density converge, and either the
kernel has no plus part or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f` converges absolutely as a
double integral over the unit square,
the Mellin transform of the convolution `P ⊗ f` is the moment of the kernel times the transform of
the density: `M[P ⊗ f](σ) = M[P](σ) M[f](σ)`. The integrability hypothesis holds for every
density `x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`, `α < σ` and `0 < σ`
(`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith` in
`CoefficientFunctional`). -/
theorem mellinDis_convolve_pairing_ofReal (P : KernelForm) {f : ℝ → ℝ} {σ : ℝ}
    (hr : Convolution.MellinDisConvergent P.regular σ) (hf : Convolution.MellinDisConvergent f σ)
    (hint : P.plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (CoefficientFunctional.convolve P.pairing f) σ =
      P.moment σ * Convolution.mellinDis f σ := by
  rw [mellinDis_convolve_pairing P hr hf hint, ← ofReal_plusOneMinus_rpow_sub_one,
    Convolution.mellinDis_ofReal_eq_ofReal, moment_def, pairing_def,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [Real.one_rpow, mul_one, mul_comm (P.regular _), Complex.ofReal_add,
    Complex.ofReal_mul]

/-- **The convolution theorem for kernels in normal form, with harmonic sums.** On the half-plane
`Re N > 0`, under the hypotheses of `mellinDis_convolve_pairing`, the Mellin transform of the
convolution `P ⊗ f` is `(M[r](N) - p S₁(N - 1) + d) M[f](N)`, with `S₁` the first harmonic sum
continued through the digamma function: the plus part contributes the moment
`∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz = -S₁(N - 1)`
(`EpsilonEridani.integral_cpow_sub_one_sub_one_div_one_sub`). This is the form of the convolution
theorem on the complex contour of the inverse Mellin transform. -/
theorem mellinDis_convolve_pairing_eq_sub_complexHarmonic_add_mul (P : KernelForm) {f : ℝ → ℝ}
    {N : ℂ} (hN : 0 < N.re) (hr : Convolution.MellinDisConvergent P.regular N)
    (hf : Convolution.MellinDisConvergent f N)
    (hint : P.plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (CoefficientFunctional.convolve P.pairing f) N =
      (Convolution.mellinDis P.regular N - P.plusCoeff * complexHarmonic (N - 1) +
        P.deltaCoeff) * Convolution.mellinDis f N := by
  rw [mellinDis_convolve_pairing P hr hf hint, integral_cpow_sub_one_sub_one_div_one_sub hN]
  ring

/-- **Natural moments of a kernel.** The pairing with `z ^ n` is
`∫₀¹ r z * z ^ n dz - p H_n + d`: the plus part contributes the harmonic number `H_n` and the
delta part its coefficient. -/
theorem pairing_pow (P : KernelForm) (n : ℕ) :
    (P.pairing fun z => z ^ n) =
      (∫ z in (0 : ℝ)..1, P.regular z * z ^ n) - P.plusCoeff * harmonic n + P.deltaCoeff := by
  simp only [pairing_def, plusOneMinus_pow, one_pow, mul_one]
  ring

/-- **Moments of a kernel at a real index.** For `σ > 0` the moment `⟨P, z ^ (σ - 1)⟩` is
`∫₀¹ r z z ^ (σ - 1) dz - p S₁(σ - 1) + d`, with `S₁` the first harmonic sum continued through the
digamma function: the plus part contributes `-S₁(σ - 1)`
(`EpsilonEridani.ofReal_plusOneMinus_rpow_sub_one_eq_neg_complexHarmonic`). At `σ = n + 1` this
is `pairing_pow`. -/
theorem ofReal_moment_eq_integral_sub_complexHarmonic_add (P : KernelForm) {σ : ℝ}
    (hσ : 0 < σ) :
    (P.moment σ : ℂ) = ((∫ z in (0 : ℝ)..1, P.regular z * z ^ (σ - 1) : ℝ) : ℂ) -
      P.plusCoeff * complexHarmonic (σ - 1) + P.deltaCoeff := by
  rw [moment_def, pairing_def]
  push_cast
  rw [ofReal_plusOneMinus_rpow_sub_one_eq_neg_complexHarmonic hσ, Real.one_rpow]
  push_cast
  ring

/-- **A kernel with an integrable regular part is a plus distribution plus a delta term.** If the
regular part `r` and `r φ` are integrable on `[0, 1]` and the pairing of `φ` with
`[1 / (1 - z)]₊` converges, then
`⟨P, φ⟩ = ⟨[p / (1 - z) + r]₊, φ⟩ + (d + ∫₀¹ r z dz) φ 1`: moving the regular part under the
plus prescription subtracts its integral from the delta coefficient. For `P_qq` the two cancel,
and the kernel is a pure plus distribution (`pairing_pqq`). `P_gg`'s regular part is not
integrable at `z = 0`, so this lemma does not apply to it and its delta term survives
(`pairing_pgg`). -/
theorem pairing_eq_plusFunctional_add (P : KernelForm) {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hrφ : IntervalIntegrable (fun z => P.regular z * φ z) volume 0 1)
    (hr : IntervalIntegrable P.regular volume 0 1) :
    P.pairing φ = plusFunctional (fun z => P.plusCoeff * (1 - z)⁻¹ + P.regular z) φ +
      (P.deltaCoeff + ∫ z in (0 : ℝ)..1, P.regular z) * φ 1 := by
  have hsing : IntervalIntegrable (fun z => P.plusCoeff * (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 := by
    simpa only [mul_assoc] using hφ₁.const_mul P.plusCoeff
  have hreg : IntervalIntegrable (fun z => P.regular z * (φ z - φ 1)) volume 0 1 :=
    (hrφ.sub (hr.mul_const (φ 1))).congr fun z _ => by ring
  rw [plusFunctional_add_left hsing hreg, plusFunctional_const_mul_left,
    plusFunctional_eq_sub_of_intervalIntegrable hrφ hr, pairing_def, plusOneMinus_def]
  ring

/-- On a test function vanishing at `z = 1` the delta term drops out and the plus prescription
subtracts nothing: if `r φ` and `φ / (1 - z)` are integrable on `[0, 1]`, then
`⟨P, φ⟩ = ∫₀¹ (r z + p / (1 - z)) φ z dz`. -/
theorem pairing_eq_integral_of_apply_one_eq_zero (P : KernelForm) {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (hrφ : IntervalIntegrable (fun z => P.regular z * φ z) volume 0 1)
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    P.pairing φ = ∫ z in (0 : ℝ)..1, (P.regular z + P.plusCoeff * (1 - z)⁻¹) * φ z := by
  simp only [pairing_def, plusOneMinus_def, plusFunctional_def, h1, sub_zero, mul_zero,
    add_zero]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hrφ (hφ₁.const_mul _)]
  congr 1 with z
  ring

/-! ### Kernels on the open interval and the reflection `z ↦ 1 - z` -/

/-- **On a test function supported in `(0, 1)` a kernel is the function `r(z) + p / (1 - z)`.**
If the regular part is locally integrable on `(0, 1)` and `φ` is continuous with topological
support in `(0, 1)`, then `⟨P, φ⟩ = ∫₀¹ (r z + p / (1 - z)) φ z dz`: away from the endpoints
`[1 / (1 - z)]₊` is the function `1 / (1 - z)` and `δ(1 - z)` vanishes. -/
theorem pairing_eq_integral_of_tsupport_subset (P : KernelForm)
    (hP : LocallyIntegrableOn P.regular (Ioo 0 1)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφs : tsupport φ ⊆ Ioo 0 1) :
    P.pairing φ = ∫ z in (0 : ℝ)..1, (P.regular z + P.plusCoeff * (1 - z)⁻¹) * φ z := by
  have hφc : IsCompact (tsupport φ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hφs.trans Ioo_subset_Icc_self)
  -- A function locally integrable on `(0, 1)` is integrable against `φ`, which is bounded and
  -- vanishes off a compact subset of `(0, 1)`.
  have hint : ∀ {g : ℝ → ℝ}, LocallyIntegrableOn g (Ioo 0 1) →
      IntervalIntegrable (fun z => g z * φ z) volume 0 1 := fun hg =>
    ((integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport φ))).1
      ((hg.integrableOn_compact_subset hφs hφc).mul_continuousOn hφ.continuousOn
        hφc)).intervalIntegrable
  have hinv : LocallyIntegrableOn (fun z : ℝ => (1 - z)⁻¹) (Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun z (hz : z ∈ Ioo 0 1) =>
      sub_ne_zero.2 hz.2.ne').locallyIntegrableOn measurableSet_Ioo
  exact P.pairing_eq_integral_of_apply_one_eq_zero
    (image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hφs h).2) (hint hP) (hint hinv)

/-- **The reflection `z ↦ 1 - z` of a kernel on the open interval.** Let the functions
`r_P(z) + p_P / (1 - z)` and `r_Q(z) + p_Q / (1 - z)` that two kernels are on `(0, 1)` be
exchanged by the reflection, `r_P(1 - z) + p_P / z = r_Q(z) + p_Q / (1 - z)` almost everywhere on
`(0, 1)`. Then `⟨P, φ(1 - ·)⟩ = ⟨Q, φ⟩` for every continuous `φ` with topological support in
`(0, 1)`: `Q` is the reflection of `P` as distributions on the open interval.

The restriction to test functions supported in `(0, 1)` is what the statement needs. The plus and
delta parts of a kernel are concentrated at `z = 1`, and the reflection would move them to
`z = 0`, where no kernel in normal form carries such terms. -/
theorem pairing_comp_one_sub_of_tsupport_subset {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioo 0 1)) (hQ : LocallyIntegrableOn Q.regular (Ioo 0 1))
    (hPQ : (fun z => P.regular (1 - z) + P.plusCoeff * z⁻¹) =ᵐ[volume.restrict (Ioo 0 1)]
      fun z => Q.regular z + Q.plusCoeff * (1 - z)⁻¹)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφs : tsupport φ ⊆ Ioo 0 1) :
    P.pairing (fun z => φ (1 - z)) = Q.pairing φ := by
  rw [P.pairing_eq_integral_of_tsupport_subset hP (by fun_prop)
      (tsupport_comp_one_sub_subset_Ioo hφs),
    Q.pairing_eq_integral_of_tsupport_subset hQ hφ hφs]
  -- Substitute `u = 1 - z` in the integral of the reflected test function.
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u => (P.regular u + P.plusCoeff * (1 - u)⁻¹) * φ (1 - u)) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hPQ
  filter_upwards [hPQ, Measure.ae_ne volume (1 : ℝ)] with z hz h1 hmem
  rw [uIoc_of_le zero_le_one] at hmem
  rw [hz ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩]

/-- Scaling a kernel scales its regular part and both coefficients. -/
instance : SMul ℝ KernelForm where
  smul c P := ⟨fun z => c * P.regular z, c * P.plusCoeff, c * P.deltaCoeff⟩

@[simp]
theorem smul_regular (c : ℝ) (P : KernelForm) : (c • P).regular = fun z => c * P.regular z :=
  (rfl)

@[simp]
theorem smul_plusCoeff (c : ℝ) (P : KernelForm) : (c • P).plusCoeff = c * P.plusCoeff :=
  (rfl)

@[simp]
theorem smul_deltaCoeff (c : ℝ) (P : KernelForm) : (c • P).deltaCoeff = c * P.deltaCoeff :=
  (rfl)

/-- Scaling kernels is an action of the multiplicative monoid `ℝ`. -/
instance : MulAction ℝ KernelForm where
  one_smul P := by ext <;> simp
  mul_smul a b P := by ext <;> simp [mul_assoc]

/-- The pairing is homogeneous in the kernel. No integrability hypothesis is needed, since the
interval integral commutes with scalar multiplication unconditionally. -/
@[simp]
theorem pairing_smul (c : ℝ) (P : KernelForm) (φ : ℝ → ℝ) :
    (c • P).pairing φ = c * P.pairing φ := by
  simp only [pairing_def, smul_regular, smul_plusCoeff, smul_deltaCoeff, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- The Mellin moments are homogeneous in the kernel. -/
@[simp]
theorem moment_smul (c : ℝ) (P : KernelForm) (N : ℝ) : (c • P).moment N = c * P.moment N :=
  pairing_smul c P _

/-! ### Uniqueness of the normal form -/

section Uniqueness

open TopologicalSpace
open scoped Distributions

/-- Away from `z = 1` a kernel is the function `r(z) + p / (1 - z)`, which is locally integrable on
`(0, 1)` when `r` is. -/
private theorem locallyIntegrableOn_regular_add_plusCoeff_mul {R : KernelForm}
    (hR : LocallyIntegrableOn R.regular (Ioo (0 : ℝ) 1)) :
    LocallyIntegrableOn (fun z => R.regular z + R.plusCoeff * (1 - z)⁻¹) (Ioo (0 : ℝ) 1) := by
  have hinv : ContinuousOn (fun z : ℝ => R.plusCoeff * (1 - z)⁻¹) (Ioo 0 1) :=
    continuousOn_const.mul <| (continuousOn_const.sub continuousOn_id).inv₀ fun z hz =>
      sub_ne_zero.2 hz.2.ne'
  exact hR.add (hinv.locallyIntegrableOn measurableSet_Ioo)

/-- **On test functions supported in `(0, 1)` a kernel is the function `r(z) + p / (1 - z)`.** If
the regular part is locally integrable on `(0, 1)`, then the kernel pairs with a test function
`φ` on `(0, 1)`, viewed as a test function on `(0, ∞)` by `TestFunction.monoCLM`, as the
distribution `Distribution.ofFun` of `r(z) + p / (1 - z)` on `(0, 1)`: there `[1 / (1 - z)]₊` is
the function `1 / (1 - z)` and `δ(1 - z)` vanishes. -/
theorem pairing_monoCLM_eq_ofFun {R : KernelForm}
    (hR : LocallyIntegrableOn R.regular (Ioo (0 : ℝ) 1))
    (φ : 𝓓((⟨Ioo 0 1, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    R.pairing (TestFunction.monoCLM ℝ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ)) =
      Distribution.ofFun (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)
      (fun z => R.regular z + R.plusCoeff * (1 - z)⁻¹) volume ⊤ φ := by
  -- `φ`, as a test function on `(0, ∞)`.
  let ψ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ) := TestFunction.monoCLM ℝ φ
  have hle : (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioi 0, isOpen_Ioi⟩ := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk, Opens.coe_mk]
    exact Ioo_subset_Ioi_self
  have hψ : ⇑ψ = φ := by
    rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, hle⟩]
  calc R.pairing ψ
      = ∫ z in (0 : ℝ)..1, (R.regular z + R.plusCoeff * (1 - z)⁻¹) * ψ z :=
        R.pairing_eq_integral_of_tsupport_subset hR ψ.continuous (hψ ▸ φ.tsupport_subset)
    _ = ∫ z in Ioc (0 : ℝ) 1, (R.regular z + R.plusCoeff * (1 - z)⁻¹) * φ z := by
        rw [hψ, intervalIntegral.integral_of_le zero_le_one]
    -- `φ` vanishes off `(0, 1)`, so the integral over `(0, 1]` is the one over `ℝ`.
    _ = ∫ z, φ z • (R.regular z + R.plusCoeff * (1 - z)⁻¹) ∂volume := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).trans ?_
        · rw [φ.zero_on_compl fun hz' => hz (Ioo_subset_Ioc_self hz'), Pi.zero_apply, mul_zero]
        · simp only [smul_eq_mul, mul_comm]
    _ = Distribution.ofFun (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)
          (fun z => R.regular z + R.plusCoeff * (1 - z)⁻¹) volume ⊤ φ :=
        (Distribution.ofFun_apply (locallyIntegrableOn_regular_add_plusCoeff_mul hR)).symm

/-- If two kernels pair equally with every test function on `(0, ∞)`, then away from `z = 1` the
difference of their regular parts is cancelled by the difference of their plus parts:
`r_P - r_Q + (p_P - p_Q) / (1 - z) = 0` almost everywhere on `(0, 1)`. This is the du
Bois-Reymond lemma (`Distribution.ofFun_injective`) applied to test functions supported in
`(0, 1)`, on which the kernels are the functions `r + p / (1 - z)` (`pairing_monoCLM_eq_ofFun`). -/
private theorem ae_regular_sub_add_plusCoeff_sub_mul_eq_zero {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioo (0 : ℝ) 1))
    (hQ : LocallyIntegrableOn Q.regular (Ioo (0 : ℝ) 1))
    (h : ∀ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ), P.pairing φ = Q.pairing φ) :
    ∀ᵐ z, z ∈ Ioo (0 : ℝ) 1 →
      P.regular z - Q.regular z + (P.plusCoeff - Q.plusCoeff) * (1 - z)⁻¹ = 0 := by
  have hdist : Distribution.ofFun (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)
      (fun z => P.regular z + P.plusCoeff * (1 - z)⁻¹) volume ⊤
      = Distribution.ofFun (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)
      (fun z => Q.regular z + Q.plusCoeff * (1 - z)⁻¹) volume ⊤ := by
    ext φ
    rw [← pairing_monoCLM_eq_ofFun hP, ← pairing_monoCLM_eq_ofFun hQ]
    exact h _
  rw [← ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [Distribution.ofFun_injective (locallyIntegrableOn_regular_add_plusCoeff_mul hP)
    (locallyIntegrableOn_regular_add_plusCoeff_mul hQ) hdist] with z hz
  linear_combination hz

/-- **The plus coefficient of a normal form is unique.** Two kernels in normal form whose regular
parts are locally integrable on `(0, 1]` and that pair equally with every test function on
`(0, ∞)` have the same coefficient of `[1 / (1 - z)]₊`: the non-integrable `1 / (1 - z)`
singularity cannot be absorbed into a locally integrable regular part. -/
theorem plusCoeff_eq_of_forall_pairing_eq {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioc 0 1)) (hQ : LocallyIntegrableOn Q.regular (Ioc 0 1))
    (h : ∀ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ), P.pairing φ = Q.pairing φ) :
    P.plusCoeff = Q.plusCoeff := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hint : IntegrableOn (fun z => Q.regular z - P.regular z) (Ioo (1 / 2) 1) :=
    ((hQ.sub hP).integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- On `(1/2, 1)`, `(p_P - p_Q) / (1 - z) = r_Q - r_P` almost everywhere, and `r_Q - r_P` is
  -- integrable there, so the coefficient of the non-integrable `1 / (1 - z)` vanishes.
  refine sub_eq_zero.1 (eq_zero_of_integrableOn_of_ae_eq_const_mul_sub_inv
    (by norm_num) hint ?_)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_regular_sub_add_plusCoeff_sub_mul_eq_zero (hP.mono_set Ioo_subset_Ioc_self)
    (hQ.mono_set Ioo_subset_Ioc_self) h] with z hz hz'
  linear_combination hz (Ioo_subset_Ioo_left (by norm_num) hz')

/-- **The regular part of a normal form is unique.** Two kernels in normal form whose regular
parts are locally integrable on `(0, 1]` and that pair equally with every test function on
`(0, ∞)` have regular parts equal almost everywhere on `(0, 1]`. -/
theorem regular_ae_eq_of_forall_pairing_eq {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioc 0 1)) (hQ : LocallyIntegrableOn Q.regular (Ioc 0 1))
    (h : ∀ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ), P.pairing φ = Q.pairing φ) :
    P.regular =ᵐ[volume.restrict (Ioc 0 1)] Q.regular := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_regular_sub_add_plusCoeff_sub_mul_eq_zero (hP.mono_set Ioo_subset_Ioc_self)
    (hQ.mono_set Ioo_subset_Ioc_self) h] with z hz hz'
  have hp := plusCoeff_eq_of_forall_pairing_eq hP hQ h
  linear_combination hz hz' - (1 - z)⁻¹ * hp

/-- **The delta coefficient of a normal form is unique.** Two kernels in normal form whose regular
parts are locally integrable on `(0, 1]` and that pair equally with every test function on
`(0, ∞)` have the same coefficient of `δ(1 - z)`. -/
theorem deltaCoeff_eq_of_forall_pairing_eq {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioc 0 1)) (hQ : LocallyIntegrableOn Q.regular (Ioc 0 1))
    (h : ∀ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ), P.pairing φ = Q.pairing φ) :
    P.deltaCoeff = Q.deltaCoeff := by
  -- Test against a test function equal to `1` at `z = 1`, compactly supported in `(0, ∞)`.
  obtain ⟨g, hgsub, hgcomp, hgdiff, -, hg1⟩ :=
    exists_contDiff_tsupport_subset (s := Ioi (0 : ℝ)) (x := (1 : ℝ)) (n := ⊤)
      (isOpen_Ioi.mem_nhds one_pos)
  let ψ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ) := ⟨g, hgdiff, hgcomp, hgsub⟩
  have hb1 : ψ 1 = 1 := by
    rw [TestFunction.coe_mk]
    exact hg1
  have hpair := h ψ
  -- By the uniqueness of the regular part and of the plus coefficient, `P` pairs like the kernel
  -- `⟨Q.regular, Q.plusCoeff, P.deltaCoeff⟩`, which differs from `Q` only in its delta
  -- coefficient. Unfolding both pairings, the regular and plus terms cancel and `ψ 1 = 1` leaves
  -- `P.deltaCoeff = Q.deltaCoeff`.
  rw [pairing_congr_ae_left (Q := ⟨Q.regular, Q.plusCoeff, P.deltaCoeff⟩)
    (regular_ae_eq_of_forall_pairing_eq (Q := Q) hP hQ h)
    (plusCoeff_eq_of_forall_pairing_eq (Q := Q) hP hQ h) rfl,
    pairing_def, pairing_def, hb1] at hpair
  simpa using hpair

/-- **Uniqueness of the normal form.** Two kernels in normal form `r + p [1 / (1 - z)]₊ +
d δ(1 - z)` whose regular parts are locally integrable on `(0, 1]` define the same functional on
the test functions on `(0, ∞)` if and only if their regular parts agree almost everywhere on
`(0, 1]` and their plus and delta coefficients are equal. In particular the decomposition of a
kernel into its three parts is determined by its action on test functions. -/
theorem forall_pairing_eq_iff {P Q : KernelForm}
    (hP : LocallyIntegrableOn P.regular (Ioc 0 1)) (hQ : LocallyIntegrableOn Q.regular (Ioc 0 1)) :
    (∀ φ : 𝓓((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ), P.pairing φ = Q.pairing φ) ↔
      P.regular =ᵐ[volume.restrict (Ioc 0 1)] Q.regular ∧ P.plusCoeff = Q.plusCoeff ∧
        P.deltaCoeff = Q.deltaCoeff :=
  ⟨fun h => ⟨regular_ae_eq_of_forall_pairing_eq hP hQ h, plusCoeff_eq_of_forall_pairing_eq hP hQ h,
      deltaCoeff_eq_of_forall_pairing_eq hP hQ h⟩,
    fun ⟨hr, hp, hd⟩ φ => pairing_congr_ae_left hr hp hd φ⟩

end Uniqueness

/-! ### Large-`N` behaviour of the moments -/

section LargeN

open Filter Asymptotics

/-- **The large-`N` expansion of a kernel's moments.** If the moments `∫₀¹ r z z ^ n dz` of the
regular part `r` are `O(1/n)`, then `P.moment N = -p (log N + γ_E) + d + O(1/N)` as `N → ∞`
through the natural numbers, with `p` the coefficient of `[1 / (1 - z)]₊`, `d` that of
`δ(1 - z)`, and `γ_E` the Euler–Mascheroni constant: the plus part contributes `-p S₁(N - 1)`,
which grows like `-p log N`. -/
theorem isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
    (P : KernelForm)
    (hr : (fun n : ℕ => ∫ z in (0 : ℝ)..1, P.regular z * z ^ n) =O[atTop]
      fun n : ℕ => (n : ℝ)⁻¹) :
    (fun N : ℕ => P.moment N + P.plusCoeff * (Real.log N + Real.eulerMascheroniConstant) -
      P.deltaCoeff) =O[atTop] fun N : ℕ => (N : ℝ)⁻¹ := by
  -- The regular moment at `N - 1` is `O(1/(N - 1)) = O(1/N)`.
  have hr' : (fun N : ℕ => ∫ z in (0 : ℝ)..1, P.regular z * z ^ (N - 1)) =O[atTop]
      fun N : ℕ => (N : ℝ)⁻¹ := by
    refine (hr.comp_tendsto (tendsto_sub_atTop_nat 1)).trans
      ((isBigO_natCast_add_inv_inv (-1)).congr' ?_ EventuallyEq.rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Function.comp_apply, Nat.cast_sub hN, Nat.cast_one, sub_eq_add_neg]
  -- `P.moment N = r_{N-1} - p S₁(N - 1) + d` and `S₁(N - 1) = S₁(N) - 1/N`.
  refine ((hr'.sub (isBigO_harmonic_sub_log_sub_eulerMascheroniConstant_inv.const_mul_left
    P.plusCoeff)).add ((isBigO_refl (fun N : ℕ => (N : ℝ)⁻¹) atTop).const_mul_left
    P.plusCoeff)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  push_cast
  rw [moment_natCast_add_one, pairing_pow, harmonic_succ]
  push_cast
  ring

/-- **The leading large-`N` behaviour of a kernel's moments.** If
`P.moment N = -p (log N + γ_E) + d + O(1)` as `N → ∞` through the natural numbers, with `p` the
coefficient of `[1 / (1 - z)]₊`, `d` that of `δ(1 - z)` and `γ_E` the Euler–Mascheroni constant,
then `P.moment N = -p log N + O(1)`: the constant `-p γ_E + d` is absorbed into the remainder. The
`O(1/N)` expansion
`isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv` supplies the
hypothesis. -/
theorem isBigO_moment_add_plusCoeff_mul_log_one (P : KernelForm)
    (h : (fun N : ℕ => P.moment N + P.plusCoeff * (Real.log N + Real.eulerMascheroniConstant) -
      P.deltaCoeff) =O[atTop] fun _ : ℕ => (1 : ℝ)) :
    (fun N : ℕ => P.moment N + P.plusCoeff * Real.log N) =O[atTop] fun _ : ℕ => (1 : ℝ) :=
  (h.add (isBigO_const_const (P.deltaCoeff - P.plusCoeff * Real.eulerMascheroniConstant) one_ne_zero
      atTop)).congr_left fun N => by ring

end LargeN

end KernelForm

end Evolution
end Factorization
end QFT
end EpsilonEridani
