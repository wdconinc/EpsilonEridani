/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Algebra
import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.RpowStep
import TauCeti.Analysis.MellinTransform
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.RealExtensions

/-!
# Coefficient functions as functionals on test functions

A coefficient function of collinear factorisation is not, in general, a function of the
momentum fraction `z`. The Born coefficient of deep-inelastic scattering is `e² δ(1 - z)` and
the higher orders contain plus distributions such as `[1 / (1 - z)]₊`. This module introduces
the type `CoefficientFunctional` of functionals on test functions `ℝ → ℝ` of the momentum
fraction, which holds both, and relates it to the function-valued kernels of
`EpsilonEridani.QFT.Factorization.Convolution.Basic` and `.Collinear`.

## Main definitions

* `CoefficientFunctional`: functionals `(ℝ → ℝ) → ℝ` on test functions of the momentum
  fraction. The plus functional `EpsilonEridani.plusFunctional K` already has this type.
* `CoefficientFunctional.ofRegular K`: integration against a function `K` on `[0, 1]`.
* `CoefficientFunctional.deltaAtOne c`: the functional `c δ(1 - z)`, sending `φ` to `c * φ 1`.
* `Convolution.mellinTestFunction f x`: the test function `z ↦ f (x / z) / z` on `[x, ∞)`,
  extended by zero.
* `CoefficientFunctional.convolve C f x`: the collinear convolution
  `(C ⊗ f) (x) = C (mellinTestFunction f x)` of a coefficient functional with a density.
* `CoefficientFunctional.plusConvolveIntegrand K f N`: the Mellin integrand
  `x ^ (N - 1) K z (mellinTestFunction f x z - f x)` of the convolution of the plus distribution
  `[K]₊` with `f`, as a function of `(x, z)`.
* `CoefficientFunctional.conv C D`: the product `(C ⋆ D) (φ) = C (z ↦ D (w ↦ φ (z * w)))` of two
  coefficient functionals, used when the density is itself a functional (a parton in a parton).

## Main results

* `CoefficientFunctional.convolve_deltaAtOne`: `δ(1 - z)` convolves as multiplication,
  `convolve (deltaAtOne c) f x = c * f x` for `x ≤ 1`.
* `CoefficientFunctional.ofRegular_apply_eq_convolveAt`: `ofRegular K` is the integral operator
  `convolveAt` of the kernel `(x, z) ↦ K z`.
* `CoefficientFunctional.convolve_ofRegular_eq_mellinConv`: for `0 < x`, convolving with
  `ofRegular K` is the Mellin convolution `mellinConv K f x`.
* `Convolution.IsCollinearKernel.convolveAt_eq_convolve_ofRegular`: for `0 < x`, the
  convolution against a collinear kernel with coefficient function `C` is the convolution with
  the functional `ofRegular C`.
* `Convolution.mellinTestFunction_congr_of_eqOn`, `CoefficientFunctional.convolve_congr_of_eqOn`:
  at `0 < x` the convolution only involves the values of the density on `(0, 1]`.
* `Convolution.mellinTestFunction_eq_ite`: `mellinTestFunction f x z` is `f (x / z) / z` for
  `x ≤ z` and `0` otherwise.
* `Convolution.measurable_mellinTestFunction`,
  `CoefficientFunctional.measurable_plusConvolveIntegrand`: for measurable `f` (and `K`),
  `mellinTestFunction f x z` and the Mellin integrand of `[K]₊ ⊗ f` are jointly measurable in
  `(x, z)`.
* `CoefficientFunctional.cpow_mul_convolve_plusFunctional`: for `x ∈ (0, 1]`, the Mellin
  integrand `x ^ (N - 1) ([K]₊ ⊗ f) (x)` is the integral over `z ∈ (0, 1]` of
  `plusConvolveIntegrand K f N (x, z)`.
* `Convolution.mellinDis_mellinTestFunction`,
  `Convolution.mellinDisConvergent_mellinTestFunction_iff`: for `z ∈ (0, 1]`, the dilated
  density `x ↦ mellinTestFunction f x z` has Mellin transform `z ^ (N - 1) M[f](N)`, convergent
  exactly when that of `f` is.
* `CoefficientFunctional.mellinDis_convolve_plusFunctional`: the convolution theorem for plus
  distributions, `M[[K]₊ ⊗ f](N) = (∫₀¹ K z (z ^ (N - 1) - 1) dz) M[f](N)`, when the transform of
  `f` converges at `N` and the Mellin integrand `plusConvolveIntegrand K f N` of the convolution
  converges absolutely as a double integral over the unit square;
  `CoefficientFunctional.mellinDisConvergent_convolve_plusFunctional` gives the convergence of the
  transform of the convolution under the second hypothesis alone.
  `CoefficientFunctional.mellinDis_convolve_plusOneMinus` and
  `CoefficientFunctional.mellinDisConvergent_convolve_plusOneMinus` are the case
  `[1 / (1 - z)]₊`, with moment `∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz`.
* `CoefficientFunctional.integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith`:
  the integrability hypothesis holds for every density `x ^ (-α) g x` with `g` Lipschitz on
  `(0, 1]` and `α < Re N`, for a measurable kernel `K` with `(1 + z ^ (Re N - 1)) K z (1 - z)`
  integrable on `(0, 1]`;
  `integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`
  is its case `[1 / (1 - z)]₊`, which holds whenever also `0 < Re N`.
* `CoefficientFunctional.dependsOn_ofRegular`, `CoefficientFunctional.dependsOn_deltaAtOne`:
  the generators depend only on the values of the test function on `(0, 1]` and at `1`
  respectively;
  `CoefficientFunctional.ofRegular_apply_smul`, `CoefficientFunctional.deltaAtOne_apply_smul`:
  they are homogeneous on arbitrary test functions.
* `Convolution.mellinTestFunction_mul`: dilation of the test function, for `0 < z`,
  `mellinTestFunction f x (z * w) = z⁻¹ * mellinTestFunction f (x / z) w`.
  `Convolution.mellinTestFunction_const_mul_comp_mul`: for a density `f` on `(0, a]`, the test
  function of the rescaled density `y ↦ b * f (a * y)` in terms of `f`.
  `Convolution.mellinTestFunction_sub`: the test function is subtractive in the density.
  `Convolution.mellinTestFunction_sum`: the test function is additive in the density, so
  `CoefficientFunctional.convolve_finsetSum_right`: the convolution with a functional additive on
  an additive submonoid of test functions containing those of the summands is additive in the
  density.
* `Convolution.intervalIntegrable_mellinTestFunction_div`: if the test function of a density at
  `0 < x` is integrable on `[0, 1]`, then so is the test function divided by `z`.
* `CoefficientFunctional.apply_zero_of_smul`: a positively homogeneous functional vanishes on the
  zero test function.
* `CoefficientFunctional.tendsto_ofRegular_pow`: the moments `∫₀¹ K z zⁿ dz` of an integrable
  kernel tend to zero.
* `CoefficientFunctional.not_exists_forall_ofRegular_pow_eq_deltaAtOne`: for `c ≠ 0` no
  integrable kernel has the moments of `c δ(1 - z)`, so for `c ≠ 0`, `deltaAtOne c` is not
  `ofRegular K` for any `K` integrable on `[0, 1]`.
* `CoefficientFunctional.conv_assoc`, `CoefficientFunctional.conv_deltaAtOne`,
  `CoefficientFunctional.deltaAtOne_one_conv`: the product of functionals is associative with
  unit `deltaAtOne 1`, with no hypothesis on the functionals. More generally
  `CoefficientFunctional.deltaAtOne_conv`: `conv (deltaAtOne c) D = c • D`.
  `CoefficientFunctional.conv_zero_eq_const`: `conv C 0` is the constant functional with value
  `C 0`, so the zero functional is a right zero only for functionals vanishing on the zero test
  function (`CoefficientFunctional.conv_zero_of_apply_zero`), and
  `CoefficientFunctional.conv_apply_zero_of_apply_zero`: the product of two such functionals
  vanishes on the zero test function.
* `CoefficientFunctional.convolve_conv`: the product convolves as an iterated convolution,
  `(C ⋆ D) ⊗ f = C ⊗ (D ⊗ f)`, when `C` depends only on the values of the test function at
  positive momentum fractions, `D` only on its values on `(-∞, 1]`, and `D` is positively
  homogeneous. `CoefficientFunctional.convolve_of_one_lt`: the convolution with a functional
  depending only on `(-∞, 1]` and vanishing on the zero test function is zero above `x = 1`.
  `CoefficientFunctional.dependsOn_conv`: the product of functionals depending on `s` and on
  `t` depends on any set containing the products `s * t`.

## Implementation notes

`CoefficientFunctional` is an `abbrev` for the full function type, so that sums and scalar
multiples of coefficient functionals are the pointwise ones. `ofRegular K` is additive on test
functions against which `K` is integrable (`ofRegular_apply_add`), but not in general, so
linearity is not imposed on the type. The splitting kernels in normal form,
`EpsilonEridani.QFT.Factorization.Evolution.KernelForm`, are the coefficient functionals
`ofRegular r + p • plusOneMinus + deltaAtOne d`
(`KernelForm.pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne`).

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization

/-- A coefficient function of the momentum fraction, as a functional on test functions
`φ : ℝ → ℝ`. A function `K` is the coefficient functional `CoefficientFunctional.ofRegular K`,
the plus distributions are the coefficient functionals `EpsilonEridani.plusFunctional K`, and
`c δ(1 - z)` is `CoefficientFunctional.deltaAtOne c`, which for `c ≠ 0` is not `ofRegular K` for
any integrable `K` (`CoefficientFunctional.not_exists_forall_ofRegular_pow_eq_deltaAtOne`). -/
abbrev CoefficientFunctional : Type := (ℝ → ℝ) → ℝ

namespace Convolution

/-- The test function against which a coefficient functional is paired to form the collinear
convolution at `x`: `z ↦ f (x / z) / z` on `[x, ∞)` and `0` below `x`. -/
def mellinTestFunction (f : ℝ → ℝ) (x : ℝ) : ℝ → ℝ :=
  (Ici x).indicator fun z => f (x / z) / z

/-- Defining equation of `mellinTestFunction`. -/
theorem mellinTestFunction_def (f : ℝ → ℝ) (x : ℝ) :
    mellinTestFunction f x = (Ici x).indicator fun z => f (x / z) / z :=
  (rfl)

/-- At and above `x`, the test function of the collinear convolution is `f (x / z) / z`. -/
@[simp]
theorem mellinTestFunction_of_le (f : ℝ → ℝ) {x z : ℝ} (hxz : x ≤ z) :
    mellinTestFunction f x z = f (x / z) / z :=
  indicator_of_mem (mem_Ici.mpr hxz) _

/-- Below `x`, the test function of the collinear convolution vanishes. -/
@[simp]
theorem mellinTestFunction_of_lt (f : ℝ → ℝ) {x z : ℝ} (hzx : z < x) :
    mellinTestFunction f x z = 0 :=
  indicator_of_notMem (fun h : z ∈ Ici x => not_le.mpr hzx h) _

/-- The test function of the collinear convolution in piecewise form: `f (x / z) / z` for
`x ≤ z` and `0` for `z < x`. -/
theorem mellinTestFunction_eq_ite (f : ℝ → ℝ) (x z : ℝ) :
    mellinTestFunction f x z = if x ≤ z then f (x / z) / z else 0 := by
  split_ifs with hxz
  · exact mellinTestFunction_of_le f hxz
  · exact mellinTestFunction_of_lt f (not_le.1 hxz)

/-- At the endpoint `z = 1`, the test function of the collinear convolution at `x ≤ 1` is the
density at `x`. Not `@[simp]`: `simp` already proves it from `mellinTestFunction_of_le` and
`div_one`. -/
theorem mellinTestFunction_one (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    mellinTestFunction f x 1 = f x := by
  rw [mellinTestFunction_of_le f hx, div_one, div_one]

/-- For `0 < x`, the test function of the collinear convolution is the collinear kernel
`collinearKernel f` at `x`, so the `collinearKernel`/`convolveAt` API applies to it. -/
theorem mellinTestFunction_eq_collinearKernel (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    mellinTestFunction f x = collinearKernel f x := by
  funext z
  rcases le_or_gt x z with hxz | hzx
  · rw [mellinTestFunction_of_le f hxz, collinearKernel_of_mem f (hx.trans_le hxz) hxz,
      div_eq_inv_mul]
  · rw [mellinTestFunction_of_lt f hzx, collinearKernel_of_lt f hzx]

/-- For `0 < x`, the test function of the collinear convolution at `x` only involves the values
of the density on `(0, 1]`: at `z ≥ x` the ratio `x / z` lies in `(0, 1]`. -/
theorem mellinTestFunction_congr_of_eqOn {f g : ℝ → ℝ} (hfg : EqOn f g (Ioc (0 : ℝ) 1)) {x : ℝ}
    (hx : 0 < x) : mellinTestFunction f x = mellinTestFunction g x := by
  funext z
  rcases le_or_gt x z with hxz | hzx
  · have hz : 0 < z := hx.trans_le hxz
    rw [mellinTestFunction_of_le f hxz, mellinTestFunction_of_le g hxz,
      hfg ⟨div_pos hx hz, (div_le_one hz).mpr hxz⟩]
  · rw [mellinTestFunction_of_lt f hzx, mellinTestFunction_of_lt g hzx]

/-- **Dilation of the test function.** For `0 < z`, the test function of the collinear
convolution at `x`, evaluated at `z * w`, is `z⁻¹` times the test function at `x / z` evaluated
at `w`. This is the identity behind `CoefficientFunctional.convolve_conv`. -/
theorem mellinTestFunction_mul (f : ℝ → ℝ) (x : ℝ) {z : ℝ} (hz : 0 < z) (w : ℝ) :
    mellinTestFunction f x (z * w) = z⁻¹ * mellinTestFunction f (x / z) w := by
  simp only [mellinTestFunction_eq_ite, div_le_iff₀' hz]
  split_ifs
  · rw [div_div x z w]
    ring
  · rw [mul_zero]

/-- **Dilation of the density.** If `f` vanishes outside `(0, a]`, the density `y ↦ b * f (a * y)`
vanishes outside `(0, 1]`, and its test function at `0 < x` is `z ↦ b * (f (a * x / z) / z)`. The
condition `x ≤ z` in the test function is then automatic. For `a = b = 1` this is the test function
of a density on `(0, 1]` itself. -/
theorem mellinTestFunction_const_mul_comp_mul {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ y, y ∉ Ioc 0 a → f y = 0) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinTestFunction (fun y => b * f (a * y)) x = b • fun z => f (a * x / z) / z := by
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, mellinTestFunction_eq_ite]
  split_ifs with h
  · rw [mul_div_assoc a x z, mul_div_assoc]
  · -- For `z < x` the argument `a * x / z` is outside the support `(0, a]`.
    rw [hf _ (div_notMem_Ioc_of_mul_lt (mul_pos ha hx) (mul_lt_mul_of_pos_left (not_le.mp h) ha)),
      zero_div, mul_zero]

/-- The test function of the collinear convolution is subtractive in the density. -/
theorem mellinTestFunction_sub (f g : ℝ → ℝ) (x : ℝ) :
    mellinTestFunction (fun y => f y - g y) x =
      mellinTestFunction f x - mellinTestFunction g x := by
  funext z
  simp only [mellinTestFunction_eq_ite, Pi.sub_apply]
  split_ifs
  · exact sub_div _ _ z
  · exact (sub_zero 0).symm

/-- The test function of the collinear convolution is additive in the density, for finite
sums. -/
theorem mellinTestFunction_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ) :
    mellinTestFunction (fun y => ∑ t ∈ s, f t y) x = ∑ t ∈ s, mellinTestFunction (f t) x := by
  funext z
  simp only [mellinTestFunction_eq_ite, Finset.sum_apply]
  split_ifs
  · exact Finset.sum_div s _ z
  · exact Finset.sum_const_zero.symm

/-- For a measurable density `f`, the test function of the collinear convolution is jointly
measurable in the point `x` and the variable `z`. -/
@[fun_prop]
theorem measurable_mellinTestFunction {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ => mellinTestFunction f p.1 p.2 := by
  simp only [mellinTestFunction_eq_ite]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((hf.comp (measurable_fst.div measurable_snd)).div measurable_snd) measurable_const

/-- If the test function of a density at `0 < x` is integrable on `[0, 1]`, then so is the test
function divided by `z`: it vanishes below `x`, away from the singularity of `1 / z`. -/
theorem intervalIntegrable_mellinTestFunction_div {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hφ : IntervalIntegrable (mellinTestFunction f x) volume 0 1) :
    IntervalIntegrable (fun z => mellinTestFunction f x z / z) volume 0 1 := by
  -- On the support `x ≤ z` of the test function, `1 / z` is the continuous `1 / max x z`.
  have hc : ContinuousOn (fun z : ℝ => (max x z)⁻¹) (uIcc 0 1) :=
    (Continuous.inv₀ (by fun_prop) fun z => (lt_max_of_lt_left hx).ne').continuousOn
  refine (hφ.continuousOn_mul hc).congr fun z _ => ?_
  rcases le_or_gt x z with hxz | hzx
  · simp only [max_eq_right hxz, div_eq_inv_mul]
  · simp only [mellinTestFunction_of_lt f hzx, mul_zero, zero_div]

/-- On the unit interval, the test function of the collinear convolution at a point `z` of
`(0, 1]`, as a function of `x`, is the dilation `x ↦ z⁻¹ f (x / z)` of the density truncated to
`(0, 1]`. -/
private theorem indicator_mellinTestFunction_eq {f : ℝ → ℝ} {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    ((Ioc 0 1).indicator fun x => (mellinTestFunction f x z : ℂ)) =
      fun x => (z⁻¹ : ℂ) • (Ioc 0 1).indicator (fun u => (f u : ℂ)) (x / z) := by
  funext x
  rw [smul_eq_mul, div_eq_mul_inv]
  have hz0 := hz.1
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hx, mellinTestFunction_eq_ite]
    split_ifs with hxz
    · have hu : x * z⁻¹ ∈ Ioc (0 : ℝ) 1 :=
        ⟨mul_pos hx.1 (inv_pos.2 hz0), by rw [← div_eq_mul_inv]; exact (div_le_one hz0).2 hxz⟩
      rw [indicator_of_mem hu]
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    · have hu : x * z⁻¹ ∉ Ioc (0 : ℝ) 1 := fun h => by
        have := h.2
        rw [← div_eq_mul_inv, div_le_one hz0] at this
        exact hxz this
      rw [indicator_of_notMem hu]
      simp
  · rw [indicator_of_notMem hx]
    have hu : x * z⁻¹ ∉ Ioc (0 : ℝ) 1 := fun h => by
      apply hx
      have h1 := h.1
      have h2 := h.2
      rw [← div_eq_mul_inv] at h1 h2
      exact ⟨(div_pos_iff_of_pos_right hz0).1 h1, ((div_le_one hz0).1 h2).trans hz.2⟩
    rw [indicator_of_notMem hu, mul_zero]

/-- For `z ∈ (0, 1]`, the density `x ↦ mellinTestFunction f x z`, which is `f (x / z) / z` for
`x ≤ z` and `0` above, has an absolutely convergent Mellin transform at `N` exactly when `f`
does. -/
theorem mellinDisConvergent_mellinTestFunction_iff {f : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) {N : ℂ} :
    MellinDisConvergent (fun x => mellinTestFunction f x z) N ↔ MellinDisConvergent f N := by
  rw [mellinDisConvergent_iff_mellinConvergent_indicator,
    mellinDisConvergent_iff_mellinConvergent_indicator, indicator_mellinTestFunction_eq hz]
  constructor
  · intro h
    have h2 := h.const_smul (z : ℂ)
    simp only [smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hz.1.ne'), one_mul] at h2
    -- `h2` is the convergence of `x ↦ g (x / z) = g (x * z⁻¹)`; undo the dilation by `z⁻¹`.
    exact (MellinConvergent.comp_mul_left (inv_pos.2 hz.1)).1
      (by simpa only [div_eq_mul_inv, mul_comm (z⁻¹ : ℝ)] using h2)
  · -- TauCeti's dilation rule for Mellin transforms, with prefactor `z⁻¹`.
    exact fun h => (HasMellin.const_smul_comp_div ⟨h, rfl⟩ (z⁻¹ : ℂ) hz.1).1

/-- **The Mellin transform of a dilated density.** For `z ∈ (0, 1]`, the density
`x ↦ mellinTestFunction f x z`, which is `f (x / z) / z` for `x ≤ z` and `0` above, has Mellin
transform `z ^ (N - 1) M[f](N)`. -/
theorem mellinDis_mellinTestFunction (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (N : ℂ) :
    mellinDis (fun x => mellinTestFunction f x z) N = (z : ℂ) ^ (N - 1) * mellinDis f N := by
  rw [mellinDis_eq_mellin_indicator, mellinDis_eq_mellin_indicator,
    indicator_mellinTestFunction_eq hz]
  simp_rw [div_eq_mul_inv]
  -- Mathlib's unconditional scalar and dilation rules, then `z⁻¹ (z⁻¹) ^ (-N) = z ^ (N - 1)`.
  rw [mellin_const_smul, mellin_comp_mul_right _ _ (inv_pos.2 hz.1), smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  congr 1
  simp [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hz.1.ne'), Complex.cpow_neg,
    Complex.inv_cpow, Complex.arg_ofReal_of_nonneg hz.1.le, Real.pi_ne_zero.symm, div_eq_inv_mul]

end Convolution

namespace CoefficientFunctional

open EpsilonEridani.QFT.Factorization.Convolution

/-!
## The generators
-/

/-- The coefficient functional of a regular kernel `K`: integration against `K` on `[0, 1]`,
`φ ↦ ∫_{[0,1]} K z * φ z dz`. -/
def ofRegular (K : ℝ → ℝ) : CoefficientFunctional :=
  fun φ => ∫ z in Icc (0 : ℝ) 1, K z * φ z

/-- The coefficient functional `c δ(1 - z)`, sending a test function `φ` to `c * φ 1`. -/
def deltaAtOne (c : ℝ) : CoefficientFunctional :=
  fun φ => c * φ 1

/-- Defining equation of `ofRegular`. -/
@[simp]
theorem ofRegular_apply (K φ : ℝ → ℝ) :
    ofRegular K φ = ∫ z in Icc (0 : ℝ) 1, K z * φ z :=
  (rfl)

/-- Defining equation of `deltaAtOne`. -/
@[simp]
theorem deltaAtOne_apply (c : ℝ) (φ : ℝ → ℝ) : deltaAtOne c φ = c * φ 1 :=
  (rfl)

/-- The functional of a regular kernel depends only on the values of the test function on
`(0, 1]`. -/
theorem dependsOn_ofRegular (K : ℝ → ℝ) : DependsOn (ofRegular K) (Ioc 0 1) := fun φ ψ h => by
  simp only [ofRegular_apply, integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun z hz => by rw [h z hz]

/-- `c δ(1 - z)` depends only on the value of the test function at `1`. -/
theorem dependsOn_deltaAtOne (c : ℝ) : DependsOn (deltaAtOne c) {1} := fun φ ψ h => by
  simp [h 1 rfl]

/-- A positively homogeneous functional vanishes on the zero test function. -/
theorem apply_zero_of_smul {D : CoefficientFunctional}
    (h : ∀ c : ℝ, 0 < c → ∀ φ, D (c • φ) = c * D φ) : D 0 = 0 := by
  have h2 := h 2 two_pos 0
  rw [smul_zero] at h2
  linarith

/-- The functional of a regular kernel is homogeneous on arbitrary test functions. -/
theorem ofRegular_apply_smul (K : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    ofRegular K (c • φ) = c * ofRegular K φ := by
  simp only [ofRegular_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (K _) c]
  exact integral_const_mul c _

/-- `c δ(1 - z)` is homogeneous on arbitrary test functions. -/
theorem deltaAtOne_apply_smul (c a : ℝ) (φ : ℝ → ℝ) :
    deltaAtOne c (a • φ) = a * deltaAtOne c φ := by
  simp only [deltaAtOne_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The zero kernel gives the zero functional. -/
@[simp]
theorem ofRegular_zero : ofRegular 0 = 0 := by
  ext φ
  simp

/-- `ofRegular` is homogeneous in the kernel, with no integrability hypothesis. -/
@[simp]
theorem ofRegular_smul (a : ℝ) (K : ℝ → ℝ) : ofRegular (a • K) = a • ofRegular K := by
  ext φ
  simp only [ofRegular_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- `ofRegular` is additive in the kernel on a test function `φ` against which both kernels are
integrable on `[0, 1]`. -/
theorem ofRegular_add_apply {K L φ : ℝ → ℝ} (hK : IntegrableOn (K * φ) (Icc 0 1))
    (hL : IntegrableOn (L * φ) (Icc 0 1)) :
    ofRegular (K + L) φ = ofRegular K φ + ofRegular L φ := by
  simp only [ofRegular_apply, Pi.add_apply, add_mul]
  exact integral_add hK hL

/-- The functional of a kernel `K` is additive on test functions `φ`, `ψ` against which `K` is
integrable on `[0, 1]`. -/
theorem ofRegular_apply_add {K φ ψ : ℝ → ℝ} (hφ : IntegrableOn (K * φ) (Icc 0 1))
    (hψ : IntegrableOn (K * ψ) (Icc 0 1)) :
    ofRegular K (φ + ψ) = ofRegular K φ + ofRegular K ψ := by
  simp only [ofRegular_apply, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- `0 δ(1 - z)` is the zero functional. -/
@[simp]
theorem deltaAtOne_zero : deltaAtOne 0 = 0 := by
  ext φ
  simp

/-- `deltaAtOne` is additive in its coefficient. Not `@[simp]`: it would split
`conv (deltaAtOne (c + d)) D` into `c • D + d • D` rather than `deltaAtOne_conv`'s
`(c + d) • D`. -/
theorem deltaAtOne_add (c d : ℝ) : deltaAtOne (c + d) = deltaAtOne c + deltaAtOne d := by
  ext φ
  simp [add_mul]

/-- `deltaAtOne` is homogeneous in its coefficient. Not `@[simp]`, for the same reason as
`deltaAtOne_add`. -/
theorem deltaAtOne_mul (a c : ℝ) : deltaAtOne (a * c) = a • deltaAtOne c := by
  ext φ
  simp [mul_assoc]

/-- The coefficient functional of a regular kernel is the integral operator `convolveAt` of the
kernel `(x, z) ↦ K z`, which does not depend on its first argument, at any point `x`. -/
theorem ofRegular_apply_eq_convolveAt (K φ : ℝ → ℝ) (x : ℝ) :
    ofRegular K φ = convolveAt (fun _ z => K z) φ x := by
  simp only [ofRegular_apply, convolveAt, integrand]

/-!
## The convolution with a density
-/

/-- The collinear convolution `(C ⊗ f) (x)` of a coefficient functional `C` with a density `f`:
`C` paired with the test function `z ↦ f (x / z) / z` on `[x, ∞)`. For a regular kernel and
`0 < x` this is `mellinConv K f x`, which is `∫_x^1 (dz / z) K z f (x / z)` for `x ≤ 1` and `0`
above `1` (`convolve_ofRegular_eq_mellinConv`). -/
def convolve (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  C (mellinTestFunction f x)

/-- Defining equation of `convolve`. -/
theorem convolve_def (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve C f x = C (mellinTestFunction f x) :=
  (rfl)

/-- At `0 < x` the convolution only involves the values of the density on `(0, 1]`, whatever
the coefficient functional. -/
theorem convolve_congr_of_eqOn (C : CoefficientFunctional) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioc (0 : ℝ) 1)) {x : ℝ} (hx : 0 < x) : convolve C f x = convolve C g x := by
  rw [convolve_def, convolve_def, mellinTestFunction_congr_of_eqOn hfg hx]

/-- The convolution is additive in the coefficient functional. -/
@[simp]
theorem convolve_add (C D : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (C + D) f x = convolve C f x + convolve D f x :=
  (rfl)

/-- The convolution is homogeneous in the coefficient functional. -/
@[simp]
theorem convolve_smul (a : ℝ) (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (a • C) f x = a * convolve C f x :=
  (rfl)

/-- The zero functional convolves to zero. -/
@[simp]
theorem convolve_zero (f : ℝ → ℝ) (x : ℝ) : convolve 0 f x = 0 :=
  (rfl)

/-- The zero functional convolves to the zero density. -/
theorem convolve_zero_eq (f : ℝ → ℝ) : convolve 0 f = fun _ => 0 :=
  funext (convolve_zero f)

/-- The convolution with the zero functional has a convergent Mellin transform at every index. -/
@[simp]
theorem mellinDisConvergent_convolve_zero (f : ℝ → ℝ) (N : ℂ) :
    MellinDisConvergent (convolve 0 f) N := by
  rw [convolve_zero_eq]
  exact mellinDisConvergent_zero N

/-- The Mellin transform of the convolution with the zero functional vanishes. -/
@[simp]
theorem mellinDis_convolve_zero (f : ℝ → ℝ) (N : ℂ) : mellinDis (convolve 0 f) N = 0 := by
  rw [convolve_zero_eq, mellinDis_zero]

/-- The convolution commutes with negation of the coefficient functional. -/
@[simp]
theorem convolve_neg (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (-C) f x = -convolve C f x :=
  (rfl)

/-- The convolution is subtractive in the coefficient functional. -/
@[simp]
theorem convolve_sub (C D : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (C - D) f x = convolve C f x - convolve D f x :=
  (rfl)

/-- The convolution is additive in the coefficient functional, for finite sums. -/
@[simp]
theorem convolve_sum {ι : Type*} (s : Finset ι) (C : ι → CoefficientFunctional) (f : ℝ → ℝ)
    (x : ℝ) : convolve (∑ t ∈ s, C t) f x = ∑ t ∈ s, convolve (C t) f x := by
  simp only [convolve_def, Finset.sum_apply]

/-- The convolution with a coefficient functional is additive in the density, for finite sums,
when the functional is additive on an additive submonoid `S` of test functions containing the
test functions of the summands. Additivity on every test function is the case `S = ⊤`, and
`ofRegular K` is additive on the test functions `φ` with `K * φ` integrable on `[0, 1]`
(`ofRegular_apply_add`). -/
theorem convolve_finsetSum_right {C : CoefficientFunctional} {S : AddSubmonoid (ℝ → ℝ)}
    (hC : ∀ φ ∈ S, ∀ ψ ∈ S, C (φ + ψ) = C φ + C ψ) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ t ∈ s, mellinTestFunction (f t) x ∈ S) :
    convolve C (fun y => ∑ t ∈ s, f t y) x = ∑ t ∈ s, convolve C (f t) x := by
  simp only [convolve_def, mellinTestFunction_sum]
  classical
  induction s using Finset.induction_on with
  | empty =>
    -- `C 0 = C (0 + 0) = C 0 + C 0`.
    have h0 := hC 0 S.zero_mem 0 S.zero_mem
    rw [add_zero] at h0
    simpa using h0
  | insert a s ha ih =>
    have hs : ∀ t ∈ s, mellinTestFunction (f t) x ∈ S := fun t ht =>
      hf t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hC _ (hf a (Finset.mem_insert_self a s)) _
      (sum_mem hs), ih hs]

/-- **The Born term convolves as multiplication.** Convolution with `c δ(1 - z)` multiplies the
density by `c` at every `x ≤ 1`. -/
@[simp]
theorem convolve_deltaAtOne (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    convolve (deltaAtOne c) f x = c * f x := by
  rw [convolve_def, deltaAtOne_apply, mellinTestFunction_one f hx]

/-- Above `x = 1` the convolution with `c δ(1 - z)` vanishes. -/
@[simp]
theorem convolve_deltaAtOne_of_one_lt (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 1 < x) :
    convolve (deltaAtOne c) f x = 0 := by
  rw [convolve_def, deltaAtOne_apply, mellinTestFunction_of_lt f hx, mul_zero]

/-- **The embedding of regular kernels.** For `0 < x`, the convolution with the functional of an
arbitrary kernel `K` is the Mellin convolution
`mellinConv K f x = ∫_x^1 (dz / z) K z f (x / z)` on `(0, 1]` and `0` above `1`. No
integrability hypothesis is needed. At `x ≤ 0` the two need not agree, since `mellinConv` is
truncated to `(0, 1]`. -/
theorem convolve_ofRegular_eq_mellinConv (K f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convolve (ofRegular K) f x = mellinConv K f x := by
  -- Both sides are `convolveAt (collinearKernel f) K x`, the left one up to `mul_comm`.
  have h : convolve (ofRegular K) f x = convolveAt (collinearKernel f) K x := by
    simp only [convolve_def, mellinTestFunction_eq_collinearKernel f hx, ofRegular_apply,
      convolveAt, integrand, mul_comm]
  rw [h]
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (mellinConv_apply_eq_convolveAt_of_mem K f ⟨hx, hx1⟩).symm
  · rw [convolveAt_collinearKernel_eq_zero_of_one_lt f K hx1,
      mellinConv_apply_eq_zero_of_notMem K f fun h => not_le.mpr hx1 h.2]

/-!
## The convolution theorem for plus distributions

The convolution of a plus distribution `[K]₊` with a density `f` at `x ∈ (0, 1]` is
`∫₀¹ K z (mellinTestFunction f x z - f x) dz`: for `K = (1 - z)⁻¹` neither term converges on its
own at `z = 1`, so the Mellin transform of the convolution is not covered by
`Convolution.mellinDis_mellinConv`. When the double integral `plusConvolveIntegrand K f N` over
`(x, z)` converges absolutely, Fubini's theorem exchanges the two integrations, and at fixed `z`
the dilation of `Convolution.mellinDis_mellinTestFunction` turns the `x`-integral into
`K z (z ^ (N - 1) - 1) M[f](N)`. The joint integrability is a genuine hypothesis, as it is for
associativity (`Convolution.mellinConv_assoc`); it holds for every density `x ^ (-α) g x` with
`g` Lipschitz on `(0, 1]` and `α < Re N` when `(1 + z ^ (Re N - 1)) K z (1 - z)` is integrable
on `(0, 1]` (`integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith`), in particular
for `[1 / (1 - z)]₊` when also `0 < Re N`
(`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`).
-/

/-- The Mellin integrand of the convolution `[K]₊ ⊗ f` of the plus distribution
`EpsilonEridani.plusFunctional K` with a density `f`, as a function of `(x, z)` on the unit
square: `x ^ (N - 1) K z (mellinTestFunction f x z - f x)`. Its integral over `z` is the Mellin
integrand `x ^ (N - 1) ([K]₊ ⊗ f) (x)` at `x ∈ (0, 1]`, and the convolution theorem
`mellinDis_convolve_plusFunctional` assumes that it is integrable on the square. -/
def plusConvolveIntegrand (K f : ℝ → ℝ) (N : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (N - 1) * ((K p.2 * (mellinTestFunction f p.1 p.2 - f p.1) : ℝ) : ℂ)

/-- Defining equation of `plusConvolveIntegrand`. -/
theorem plusConvolveIntegrand_apply (K f : ℝ → ℝ) (N : ℂ) (p : ℝ × ℝ) :
    plusConvolveIntegrand K f N p =
      (p.1 : ℂ) ^ (N - 1) * ((K p.2 * (mellinTestFunction f p.1 p.2 - f p.1) : ℝ) : ℂ) :=
  (rfl)

/-- For a measurable kernel `K` and density `f`, the Mellin integrand of `[K]₊ ⊗ f` is jointly
measurable in `(x, z)`. -/
@[fun_prop]
theorem measurable_plusConvolveIntegrand {K f : ℝ → ℝ} (hK : Measurable K) (hf : Measurable f)
    (N : ℂ) : Measurable (plusConvolveIntegrand K f N) := by
  have := measurable_mellinTestFunction hf
  simp only [funext (plusConvolveIntegrand_apply K f N)]
  fun_prop

/-- The Mellin integrand `x ^ (N - 1) ([K]₊ ⊗ f) (x)` of the plus-distribution convolution at a
point `x` of `(0, 1]` is the integral over `z ∈ (0, 1]` of the joint integrand
`plusConvolveIntegrand K f N (x, z)`. -/
theorem cpow_mul_convolve_plusFunctional (K : ℝ → ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (N : ℂ) :
    (x : ℂ) ^ (N - 1) * (convolve (plusFunctional K) f x : ℂ) =
      ∫ z in Ioc (0 : ℝ) 1, plusConvolveIntegrand K f N (x, z) := by
  simp only [plusConvolveIntegrand_apply]
  rw [convolve_def, plusFunctional_def, mellinTestFunction_one f hx.2,
    intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal, integral_const_mul]

/-- If the Mellin integrand of `[K]₊ ⊗ f`, written as a double integral over the unit square,
converges absolutely, then so does the Mellin transform of the convolution. -/
theorem mellinDisConvergent_convolve_plusFunctional {K f : ℝ → ℝ} {N : ℂ}
    (hint : IntegrableOn (plusConvolveIntegrand K f N) (Ioc 0 1 ×ˢ Ioc 0 1)) :
    MellinDisConvergent (convolve (plusFunctional K) f) N := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  exact (integrableOn_congr_fun (fun x hx => cpow_mul_convolve_plusFunctional K hx N)
    measurableSet_Ioc).2 hint.integral_prod_left

/-- **The convolution theorem for plus distributions.** If the Mellin transform of `f` converges
at `N` and the Mellin integrand of `[K]₊ ⊗ f`, written as a double integral over the unit square,
converges absolutely, then `M[[K]₊ ⊗ f](N) = (∫₀¹ K z (z ^ (N - 1) - 1) dz) M[f](N)`: the
transform of the convolution is the moment of the plus distribution times the transform of the
density. At a real index the first factor is the pairing of `[K]₊` with `z ^ (N - 1)`
(`EpsilonEridani.ofReal_plusFunctional_rpow_sub_one`). -/
theorem mellinDis_convolve_plusFunctional {K f : ℝ → ℝ} {N : ℂ} (hf : MellinDisConvergent f N)
    (hint : IntegrableOn (plusConvolveIntegrand K f N) (Ioc 0 1 ×ˢ Ioc 0 1)) :
    mellinDis (convolve (plusFunctional K) f) N =
      (∫ z in (0 : ℝ)..1, (K z : ℂ) * ((z : ℂ) ^ (N - 1) - 1)) * mellinDis f N := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  rw [mellinDis_def, setIntegral_congr_fun measurableSet_Ioc
    (fun x hx => cpow_mul_convolve_plusFunctional K hx N),
    integral_integral_swap (f := fun x z => plusConvolveIntegrand K f N (x, z)) hint,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  have hA := (mellinDisConvergent_mellinTestFunction_iff (f := f) hz (N := N)).2 hf
  have h := mellinDis_mellinTestFunction f hz N
  rw [mellinDis_def] at h
  simp only [plusConvolveIntegrand_apply, Complex.ofReal_mul, Complex.ofReal_sub]
  calc ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (N - 1) *
        ((K z : ℂ) * ((mellinTestFunction f x z : ℂ) - (f x : ℂ)))
      = ∫ x in Ioc (0 : ℝ) 1, (K z : ℂ) *
          ((x : ℂ) ^ (N - 1) * (mellinTestFunction f x z : ℂ) - (x : ℂ) ^ (N - 1) * (f x : ℂ)) :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = (K z : ℂ) * ((z : ℂ) ^ (N - 1) * mellinDis f N - mellinDis f N) := by
        rw [integral_const_mul, integral_sub hA hf, h, mellinDis_def]
    _ = (K z : ℂ) * ((z : ℂ) ^ (N - 1) - 1) * mellinDis f N := by ring

/-- If the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f`, written as a double integral over the unit
square, converges absolutely, then so does the Mellin transform of the convolution. The case
`K = (1 - z)⁻¹` of `mellinDisConvergent_convolve_plusFunctional`. -/
theorem mellinDisConvergent_convolve_plusOneMinus {f : ℝ → ℝ} {N : ℂ}
    (hint : IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    MellinDisConvergent (convolve plusOneMinus f) N := by
  rw [funext plusOneMinus_def]
  exact mellinDisConvergent_convolve_plusFunctional hint

/-- **The convolution theorem for the plus distribution.** If the Mellin transform of `f`
converges at `N` and the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f`, written as a double integral
over the unit square, converges absolutely, then
`M[[1 / (1 - z)]₊ ⊗ f](N) = (∫₀¹ (z ^ (N - 1) - 1) / (1 - z) dz) M[f](N)`: the case
`K = (1 - z)⁻¹` of `mellinDis_convolve_plusFunctional`. At a real index the first factor is the
pairing of `[1 / (1 - z)]₊` with `z ^ (N - 1)` (`EpsilonEridani.ofReal_plusOneMinus_rpow_sub_one`).
-/
theorem mellinDis_convolve_plusOneMinus {f : ℝ → ℝ} {N : ℂ} (hf : MellinDisConvergent f N)
    (hint : IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    mellinDis (convolve plusOneMinus f) N =
      (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) * mellinDis f N := by
  rw [funext plusOneMinus_def, mellinDis_convolve_plusFunctional hf hint]
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  push_cast
  ring

/-- For an `L`-Lipschitz function `g` and a real `α`, the plus-convolution integrand of the
density `x ^ (-α) g x`, before the kernel, is bounded by `C x ^ (-α) (1 + z ^ (α - 1)) (1 - z)`
for `x ≤ z` and by `C x ^ (-α)` for `z < x`, with `C = (2 + |α - 1|) (L + |g 1|)`. -/
private theorem abs_mellinTestFunction_rpow_neg_mul_sub_le {g : ℝ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (α : ℝ) {x z : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    |mellinTestFunction (fun y => y ^ (-α) * g y) x z - x ^ (-α) * g x| ≤
      (2 + |α - 1|) * (L + |g 1|) * x ^ (-α) *
        if x ≤ z then (1 + z ^ (α - 1)) * (1 - z) else 1 := by
  have hb : |g x| ≤ |g 1| + L := by
    have h := hg.dist_le_mul x 1
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.2 hx.2)] at h
    have := abs_sub_abs_le_abs_sub (g x) (g 1)
    nlinarith [hx.1, NNReal.coe_nonneg L]
  have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx.1 _
  have hC : 0 ≤ (L : ℝ) + |g 1| := by positivity
  rw [mellinTestFunction_eq_ite]
  split_ifs with hxz
  · have hz0 := hz.1
    have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz.2
    have hzp : 0 ≤ z ^ (α - 1) := Real.rpow_nonneg hz0.le _
    have hW : 0 ≤ (1 + z ^ (α - 1)) * (1 - z) := mul_nonneg (add_nonneg zero_le_one hzp) h1z
    have hab : |g (x / z) - g x| ≤ L * (1 - z) := by
      have hxz' : x / z - x = x / z * (1 - z) := by field_simp
      have hnn : 0 ≤ x / z - x := by
        rw [hxz']
        exact mul_nonneg (div_nonneg hx.1.le hz0.le) h1z
      have h := hg.dist_le_mul (x / z) x
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hnn, hxz'] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left h1z ((div_le_one hz0).2 hxz)) (NNReal.coe_nonneg L))
    -- Split off the increment `g (x / z) - g x`, which the Lipschitz bound controls, using
    -- `(x / z) ^ (-α) / z = x ^ (-α) z ^ (α - 1)`.
    have hpow : (x / z) ^ (-α) / z = x ^ (-α) * z ^ (α - 1) := by
      rw [Real.div_rpow hx.1.le hz0.le, Real.rpow_neg hz0.le, Real.rpow_sub_one hz0.ne']
      field_simp
    have e : (x / z) ^ (-α) * g (x / z) / z - x ^ (-α) * g x =
        x ^ (-α) * (z ^ (α - 1) * (g (x / z) - g x) + g x * (z ^ (α - 1) - 1)) := by
      rw [mul_div_right_comm, hpow]
      ring
    have h1 : |z ^ (α - 1) * (g (x / z) - g x)| ≤ L * ((1 + z ^ (α - 1)) * (1 - z)) := by
      rw [abs_mul, abs_of_nonneg hzp]
      calc _ ≤ z ^ (α - 1) * (L * (1 - z)) := mul_le_mul_of_nonneg_left hab hzp
        _ ≤ _ := by nlinarith [mul_nonneg (NNReal.coe_nonneg L) h1z]
    have h2 : |g x * (z ^ (α - 1) - 1)| ≤
        (|g 1| + L) * ((1 + |α - 1|) * ((1 + z ^ (α - 1)) * (1 - z))) := by
      rw [abs_mul]
      exact mul_le_mul hb (abs_rpow_sub_one_le_mul_one_sub hz) (abs_nonneg _) (by positivity)
    rw [e, abs_mul, abs_of_pos hxa]
    calc _ ≤ x ^ (-α) * (L * ((1 + z ^ (α - 1)) * (1 - z)) +
          (|g 1| + L) * ((1 + |α - 1|) * ((1 + z ^ (α - 1)) * (1 - z)))) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hxa.le
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hxa.le hW) (abs_nonneg (g 1))]
  · rw [zero_sub, abs_neg, mul_one, abs_mul, abs_of_pos hxa]
    nlinarith [mul_le_mul_of_nonneg_left hb hxa.le,
      mul_nonneg (mul_nonneg (add_nonneg zero_le_one (abs_nonneg (α - 1))) hC) hxa.le]

/-- For a measurable kernel `K` with `(1 + z ^ (σ - 1)) K z (1 - z)` integrable on `(0, 1]` and
`α < σ`, the function `|K z| x ^ (σ - α - 1)` times `(1 + z ^ (α - 1)) (1 - z)` for `x ≤ z` and
times `1` for `z < x` is integrable on the unit square. -/
private theorem integrableOn_abs_mul_rpow_mul_ite {K : ℝ → ℝ} {σ α : ℝ} (hKm : Measurable K)
    (hK : IntegrableOn (fun z => (1 + z ^ (σ - 1)) * (K z * (1 - z))) (Ioc 0 1)) (hσ : α < σ) :
    IntegrableOn (fun p : ℝ × ℝ => |K p.2| * (p.1 ^ (σ - α - 1) *
      if p.1 ≤ p.2 then (1 + p.2 ^ (α - 1)) * (1 - p.2) else 1)) (Ioc 0 1 ×ˢ Ioc 0 1) := by
  have hτ : 0 < σ - α := sub_pos.2 hσ
  have hmeas : Measurable fun p : ℝ × ℝ => |K p.2| * (p.1 ^ (σ - α - 1) *
      if p.1 ≤ p.2 then (1 + p.2 ^ (α - 1)) * (1 - p.2) else 1) :=
    (hKm.comp measurable_snd).abs.mul ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.1 ^ (σ - α - 1)).mul (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (by fun_prop) measurable_const))
  -- Check the two conditions of `integrable_prod_iff'`: integrability of each `z`-section, and
  -- integrability in `z` of the section integrals.
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz =>
    (integrableOn_rpow_mul_ite ((1 + z ^ (α - 1)) * (1 - z)) 1 hτ hz).const_mul |K z|), ?_⟩
  -- With `s = (σ - α)⁻¹`, the section integral is
  -- `|K z| (s z ^ (σ - α) (1 + z ^ (α - 1)) (1 - z) + s (1 - z ^ (σ - α)))`. As
  -- `z ^ (σ - α) ≤ 1`, `z ^ (σ - α) z ^ (α - 1) = z ^ (σ - 1)` and
  -- `1 - z ^ (σ - α) ≤ (1 + (σ - α)) (1 - z)`, it is dominated by `2 s + 1` times the integrand
  -- of `hK`.
  have hexp : IntegrableOn (fun z => |K z| * ((σ - α)⁻¹ * z ^ (σ - α) *
      ((1 + z ^ (α - 1)) * (1 - z)) + (σ - α)⁻¹ * (1 - z ^ (σ - α)) * 1)) (Ioc 0 1) := by
    refine (hK.norm.const_mul (2 * (σ - α)⁻¹ + 1)).mono' (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_))
    have hs : 0 ≤ (σ - α)⁻¹ := inv_nonneg.2 hτ.le
    have hzτ : 0 ≤ z ^ (σ - α) := Real.rpow_nonneg hz.1.le _
    have hzτ1 : z ^ (σ - α) ≤ 1 := Real.rpow_le_one hz.1.le hz.2 hτ.le
    have hzs : 0 ≤ z ^ (σ - 1) := Real.rpow_nonneg hz.1.le _
    have hzα : 0 ≤ z ^ (α - 1) := Real.rpow_nonneg hz.1.le _
    have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz.2
    have hK0 := abs_nonneg (K z)
    have hzz : z ^ (σ - α) * z ^ (α - 1) = z ^ (σ - 1) := by
      rw [← Real.rpow_add hz.1]
      ring_nf
    have hτz : (σ - α)⁻¹ * (σ - α) * (1 - z) = 1 - z := by
      rw [inv_mul_cancel₀ hτ.ne', one_mul]
    have hB : (σ - α)⁻¹ * z ^ (σ - α) * ((1 + z ^ (α - 1)) * (1 - z)) +
        (σ - α)⁻¹ * (1 - z ^ (σ - α)) * 1 ≤
          (2 * (σ - α)⁻¹ + 1) * ((1 + z ^ (σ - 1)) * (1 - z)) := by
      have e1 : (σ - α)⁻¹ * z ^ (σ - α) * ((1 + z ^ (α - 1)) * (1 - z)) =
          (σ - α)⁻¹ * z ^ (σ - α) * (1 - z) + (σ - α)⁻¹ * z ^ (σ - 1) * (1 - z) := by
        rw [← hzz]
        ring
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left (one_sub_rpow_le_mul_one_sub hτ.le hz) hs,
        mul_le_mul_of_nonneg_left hzτ1 (mul_nonneg hs h1z), mul_nonneg (mul_nonneg hs hzs) h1z,
        mul_nonneg hzs h1z]
    have hnn : 0 ≤ (σ - α)⁻¹ * z ^ (σ - α) * ((1 + z ^ (α - 1)) * (1 - z)) +
        (σ - α)⁻¹ * (1 - z ^ (σ - α)) * 1 :=
      add_nonneg (mul_nonneg (mul_nonneg hs hzτ) (mul_nonneg (add_nonneg zero_le_one hzα) h1z))
        (mul_nonneg (mul_nonneg hs (sub_nonneg.2 hzτ1)) zero_le_one)
    rw [Real.norm_of_nonneg (mul_nonneg hK0 hnn), Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (add_nonneg zero_le_one hzs), abs_of_nonneg h1z]
    calc _ ≤ |K z| * ((2 * (σ - α)⁻¹ + 1) * ((1 + z ^ (σ - 1)) * (1 - z))) :=
          mul_le_mul_of_nonneg_left hB hK0
      _ = _ := by ring
  refine hexp.congr_fun (fun z hz => ?_) measurableSet_Ioc
  dsimp only
  rw [← integral_rpow_mul_ite ((1 + z ^ (α - 1)) * (1 - z)) 1 hτ hz, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  refine (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hx.1.le _) ?_))).symm
  split_ifs
  · exact mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hz.1.le _))
      (sub_nonneg.2 hz.2)
  · exact zero_le_one

/-- **Densities `x ^ (-α) g x` with `g` Lipschitz satisfy the hypothesis of the plus convolution
theorem.** Let `K` be a measurable kernel and `α < Re N`, with `(1 + z ^ (Re N - 1)) K z (1 - z)`
integrable on `(0, 1]`. If `f x = x ^ (-α) g x` on `(0, 1]` for a real `α` and a function `g`
Lipschitz on `(0, 1]`, then the Mellin integrand `plusConvolveIntegrand K f N` of `[K]₊ ⊗ f`,
written as a double integral over the unit square, converges absolutely. -/
theorem integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith {K f g : ℝ → ℝ}
    (hKm : Measurable K) {α : ℝ} {L : NNReal} (hg : LipschitzOnWith L g (Ioc 0 1))
    (hfg : EqOn f (fun x => x ^ (-α) * g x) (Ioc 0 1)) {N : ℂ} (hN : α < N.re)
    (hK : IntegrableOn (fun z => (1 + z ^ (N.re - 1)) * (K z * (1 - z))) (Ioc 0 1)) :
    IntegrableOn (plusConvolveIntegrand K f N) (Ioc 0 1 ×ˢ Ioc 0 1) := by
  -- Replace `g` by a Lipschitz extension `G` to the whole line: on the unit square the integrand
  -- sees `f` only on `(0, 1]`, and `x ^ (-α) G x` is measurable.
  obtain ⟨G, hG, hgG⟩ := hg.extend_real
  have hs : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hfG {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) : f y = y ^ (-α) * G y := by
    simp only [hfg hy, hgG hy]
  have heq : EqOn (plusConvolveIntegrand K f N)
      (plusConvolveIntegrand K (fun y => y ^ (-α) * G y) N) (Ioc 0 1 ×ˢ Ioc 0 1) := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    simp only [plusConvolveIntegrand_apply, mellinTestFunction_eq_ite, hfG hx]
    by_cases hxz : x ≤ z
    · simp only [hxz, ↓reduceIte, hfG ⟨div_pos hx.1 hz.1, (div_le_one hz.1).2 hxz⟩]
    · simp only [hxz, ↓reduceIte]
  rw [integrableOn_congr_fun heq hs]
  -- With `C = (2 + |α - 1|) (L + |G 1|)`, the integrand is bounded by `C |K z| x ^ (Re N - α - 1)`
  -- times `(1 + z ^ (α - 1)) (1 - z)` for `x ≤ z` and times `1` for `z < x`, which is integrable
  -- on the square.
  have hGm := hG.continuous.measurable
  refine ((integrableOn_abs_mul_rpow_mul_ite hKm hK hN).const_mul
    ((2 + |α - 1|) * (L + |G 1|))).mono'
    (measurable_plusConvolveIntegrand hKm (by fun_prop) N).aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (Eventually.of_forall ?_))
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  have hre : (N - 1).re = N.re - 1 := by simp
  rw [plusConvolveIntegrand_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1, hre, abs_mul]
  have hb := abs_mellinTestFunction_rpow_neg_mul_sub_le hG α hx hz
  have hx0 : 0 ≤ x ^ (N.re - 1) := Real.rpow_nonneg hx.1.le _
  -- `x ^ (Re N - 1) x ^ (-α) = x ^ (Re N - α - 1)`.
  have hxx : x ^ (N.re - 1) * x ^ (-α) = x ^ (N.re - α - 1) := by
    rw [← Real.rpow_add hx.1]
    ring_nf
  dsimp only
  calc _ ≤ x ^ (N.re - 1) * (|K z| * ((2 + |α - 1|) * (L + |G 1|) * x ^ (-α) *
        if x ≤ z then (1 + z ^ (α - 1)) * (1 - z) else 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hx0
    _ = _ := by rw [← hxx]; ring

/-- **Densities `x ^ (-α) g x` with `g` Lipschitz satisfy the hypothesis of the convolution
theorem for `[1 / (1 - z)]₊`.** For `0 < Re N`, `α < Re N` and `f x = x ^ (-α) g x` on `(0, 1]`
with `g` Lipschitz on `(0, 1]`, the Mellin integrand `plusConvolveIntegrand` of
`[1 / (1 - z)]₊ ⊗ f`, written as a double integral over the unit square, converges absolutely:
the case `K = (1 - z)⁻¹` of `integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith`.
-/
theorem
    integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith
    {f g : ℝ → ℝ} {α : ℝ} {L : NNReal} (hg : LipschitzOnWith L g (Ioc 0 1))
    (hfg : EqOn f (fun x => x ^ (-α) * g x) (Ioc 0 1)) {N : ℂ} (hN₀ : 0 < N.re)
    (hN : α < N.re) :
    IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) f N) (Ioc 0 1 ×ˢ Ioc 0 1) := by
  refine integrableOn_plusConvolveIntegrand_of_rpow_neg_mul_lipschitzOnWith (by fun_prop) hg hfg
    hN ?_
  have hr : IntegrableOn (fun z : ℝ => 1 + z ^ (N.re - 1)) (Ioc 0 1) :=
    (integrableOn_const (C := 1) measure_Ioc_lt_top.ne).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  -- `(1 - z)⁻¹ (1 - z) = 1` away from `z = 1`.
  refine hr.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z h1
  rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h1)), mul_one]

/-!
## The Born term is not a regular kernel
-/

/-- **The moments of a regular coefficient functional vanish at large order.** For `K`
integrable on `[0, 1]`, `∫₀¹ K z zⁿ dz → 0` as `n → ∞`, whereas every moment of `c δ(1 - z)`
is `c`. -/
theorem tendsto_ofRegular_pow {K : ℝ → ℝ} (hK : IntegrableOn K (Icc 0 1)) :
    Tendsto (fun n : ℕ => ofRegular K fun z => z ^ n) atTop (𝓝 0) := by
  simp_rw [ofRegular_apply, integral_Icc_eq_integral_Ico]
  have hK' : IntegrableOn K (Ico 0 1) := hK.mono_set Ico_subset_Icc_self
  -- Dominated convergence with bound `‖K‖`: `zⁿ → 0` on `[0, 1)`, and `|zⁿ| ≤ 1` there.
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ico (0 : ℝ) 1))
    (F := fun (n : ℕ) z => K z * z ^ n) (f := fun _ => 0) (fun z => ‖K z‖)
    (fun n => hK'.aestronglyMeasurable.mul (continuous_pow n).aestronglyMeasurable) hK'.norm
    (fun n => (ae_restrict_mem measurableSet_Ico).mono fun z hz => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hz.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hz.1 hz.2.le))
    ((ae_restrict_mem measurableSet_Ico).mono fun z hz => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hz.2).const_mul (K z))
  simpa using h

/-- **The Born coefficient function is not a regular kernel.** For `c ≠ 0` no kernel `K`
integrable on `[0, 1]` has the moments `∫₀¹ K z zⁿ dz = c` of `c δ(1 - z)` for every `n`. -/
theorem not_exists_forall_ofRegular_pow_eq_deltaAtOne {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Icc 0 1) ∧
      ∀ n : ℕ, ofRegular K (fun z => z ^ n) = deltaAtOne c fun z => z ^ n := by
  rintro ⟨K, hK, hmom⟩
  have hconst : (fun n : ℕ => ofRegular K fun z => z ^ n) = fun _ => c := by
    funext n
    rw [hmom n, deltaAtOne_apply, one_pow, mul_one]
  have hlim := tendsto_ofRegular_pow hK
  rw [hconst] at hlim
  exact hc (tendsto_nhds_unique tendsto_const_nhds hlim)

/-!
## The product of coefficient functionals
-/

/-- The product `(C ⋆ D) (φ) = C (z ↦ D (w ↦ φ (z * w)))` of two coefficient functionals: the
Mellin convolution of two distributions in the momentum fraction, defined by duality as the
pairing of `C(z) D(w)` with `φ (z * w)`. It replaces `convolve` when the density is itself a
functional, as the density of a parton in a parton is: `deltaAtOne 1` at lowest order, with plus
distributions at higher orders. -/
def conv (C D : CoefficientFunctional) : CoefficientFunctional :=
  fun φ => C fun z => D fun w => φ (z * w)

/-- Defining equation of `conv`. -/
@[simp]
theorem conv_apply (C D : CoefficientFunctional) (φ : ℝ → ℝ) :
    conv C D φ = C fun z => D fun w => φ (z * w) :=
  (rfl)

/-- The product is additive in its left factor, for arbitrary functionals. -/
@[simp]
theorem add_conv (C C' D : CoefficientFunctional) : conv (C + C') D = conv C D + conv C' D :=
  (rfl)

/-- The zero functional is a left zero of the product, for arbitrary functionals. -/
@[simp]
theorem zero_conv (D : CoefficientFunctional) : conv 0 D = 0 :=
  (rfl)

/-- The product with the zero functional is the constant functional whose value is the left
factor at the zero test function `fun _ => 0`. It is zero exactly when `C 0 = 0`, as it is for
every linear functional; for an arbitrary functional the zero functional is not a right zero.
The value is written `C fun _ => 0`, the form `conv_apply` and `Pi.zero_apply` produce for
`conv C 0 φ`, so that both simp paths reach the same normal form. -/
@[simp]
theorem conv_zero_eq_const (C : CoefficientFunctional) : conv C 0 = fun _ => C fun _ => 0 :=
  (rfl)

/-- The zero functional is a right zero of the product for a left factor vanishing on the zero
test function. -/
theorem conv_zero_of_apply_zero {C : CoefficientFunctional} (hC : C 0 = 0) : conv C 0 = 0 := by
  funext _
  simp [← Pi.zero_def, hC]

/-- The product of two functionals vanishing on the zero test function vanishes on it. -/
theorem conv_apply_zero_of_apply_zero {C D : CoefficientFunctional} (hC : C 0 = 0)
    (hD : D 0 = 0) : conv C D 0 = 0 := by
  simp [← Pi.zero_def, hC, hD]

/-- The product is homogeneous in its left factor, for arbitrary functionals. -/
@[simp]
theorem smul_conv (a : ℝ) (C D : CoefficientFunctional) : conv (a • C) D = a • conv C D :=
  (rfl)

/-- The product commutes with negation of its left factor, for arbitrary functionals. -/
@[simp]
theorem neg_conv (C D : CoefficientFunctional) : conv (-C) D = -conv C D :=
  (rfl)

/-- The product is subtractive in its left factor, for arbitrary functionals. -/
@[simp]
theorem sub_conv (C D E : CoefficientFunctional) : conv (C - D) E = conv C E - conv D E :=
  (rfl)

/-- The product of coefficient functionals is associative, for arbitrary functionals. -/
theorem conv_assoc (C D E : CoefficientFunctional) :
    conv (conv C D) E = conv C (conv D E) := by
  ext φ
  simp [mul_assoc]

/-- `δ(1 - z)` is a right unit for the product of coefficient functionals. -/
@[simp]
theorem conv_deltaAtOne (C : CoefficientFunctional) : conv C (deltaAtOne 1) = C := by
  ext φ
  simp

/-- Multiplying by `c δ(1 - z)` on the left scales a coefficient functional by `c`, for arbitrary
functionals. -/
@[simp]
theorem deltaAtOne_conv (c : ℝ) (D : CoefficientFunctional) : conv (deltaAtOne c) D = c • D := by
  ext φ
  simp

/-- `δ(1 - z)` is a left unit for the product of coefficient functionals. -/
theorem deltaAtOne_one_conv (D : CoefficientFunctional) : conv (deltaAtOne 1) D = D := by
  rw [deltaAtOne_conv, one_smul]

/-!
## The product and the convolution with a density
-/

/-- Above `x = 1` the convolution with a coefficient functional that depends only on the values
of the test function on `(-∞, 1]` and vanishes on the zero test function is zero. -/
theorem convolve_of_one_lt {D : CoefficientFunctional} (hD : DependsOn D (Iic 1))
    (hD0 : D 0 = 0) (f : ℝ → ℝ) {x : ℝ} (hx : 1 < x) : convolve D f x = 0 := by
  rw [convolve_def]
  exact (hD fun w hw => mellinTestFunction_of_lt f (lt_of_le_of_lt hw hx)).trans hD0

/-- **The product of coefficient functionals convolves as an iterated convolution**,
`(C ⋆ D) ⊗ f = C ⊗ (D ⊗ f)`. The left factor `C` only has to depend on the values of the test
function at positive momentum fractions, and the right factor `D` on its values on `(-∞, 1]`,
as `ofRegular K`, `deltaAtOne c` and the plus distributions do (they depend only on `(0, 1]`),
and `D` has to be positively homogeneous. No linearity or continuity is needed. -/
theorem convolve_conv {C D : CoefficientFunctional} (hC : DependsOn C (Ioi 0))
    (hD : DependsOn D (Iic 1)) (hDsmul : ∀ c : ℝ, 0 < c → ∀ φ, D (c • φ) = c * D φ)
    (f : ℝ → ℝ) (x : ℝ) : convolve (conv C D) f x = convolve C (convolve D f) x := by
  rw [convolve_def, conv_apply, convolve_def]
  refine hC fun z (hz : 0 < z) => ?_
  have hdil : (fun w => mellinTestFunction f x (z * w)) = z⁻¹ • mellinTestFunction f (x / z) :=
    funext fun w => mellinTestFunction_mul f x hz w
  rw [hdil, hDsmul _ (inv_pos.mpr hz)]
  rcases le_or_gt x z with hxz | hzx
  · rw [mellinTestFunction_of_le _ hxz, convolve_def, inv_mul_eq_div]
  · -- `D 0 = 0` by homogeneity, so the convolution vanishes above `1`.
    rw [mellinTestFunction_of_lt _ hzx, ← convolve_def D f,
      convolve_of_one_lt hD (apply_zero_of_smul hDsmul) f ((one_lt_div hz).mpr hzx), mul_zero]

/-- The product of a functional depending only on the values of the test function on `s` with
one depending only on its values on `t` depends only on its values on any set `u` containing the
products `z * w` of `z ∈ s` and `w ∈ t`. -/
theorem dependsOn_conv {C D : CoefficientFunctional} {s t u : Set ℝ} (hC : DependsOn C s)
    (hD : DependsOn D t) (hu : ∀ z ∈ s, ∀ w ∈ t, z * w ∈ u) : DependsOn (conv C D) u :=
  fun _ _ h => hC fun z hz => hD fun w hw => h _ (hu z hz w hw)

end CoefficientFunctional

namespace Convolution

open EpsilonEridani.QFT.Factorization.CoefficientFunctional

/-- **The embedding of collinear kernels.** For `0 < x`, the integral operator `convolveAt` of a
kernel equal to `z⁻¹ * C (x / z)` for `x ≤ z` and `0 < z` and zero elsewhere
(`IsCollinearKernel K C`) is the convolution with the coefficient functional `ofRegular C`. -/
theorem IsCollinearKernel.convolveAt_eq_convolve_ofRegular
    {K : Kernel} {C : ℝ → ℝ} (h : IsCollinearKernel K C) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convolveAt K f x = convolve (ofRegular C) f x := by
  rw [convolve_ofRegular_eq_mellinConv C f hx]
  rcases le_or_gt x 1 with hx1 | hx1
  · exact h.convolveAt_eq_mellinConv_of_mem f ⟨hx, hx1⟩
  · rw [h.convolveAt_eq, convolveAt_collinearKernel_eq_zero_of_one_lt C f hx1,
      mellinConv_apply_eq_zero_of_notMem C f fun h => not_le.mpr hx1 h.2]

end Convolution

end Factorization
end QFT
end EpsilonEridani
