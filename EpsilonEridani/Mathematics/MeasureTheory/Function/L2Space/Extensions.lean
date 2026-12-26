/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Extensions to `Mathlib.MeasureTheory.Function.L2Space`

* `MeasureTheory.MemLp.integral_norm_sq_eq_zero_iff`: a square-integrable function has vanishing
  mean squared norm exactly when it vanishes almost everywhere.
* `MeasureTheory.MemLp.integral_norm_sub_sq_eq_zero_iff`: two square-integrable functions have
  vanishing mean squared distance exactly when they agree almost everywhere.
* `MeasureTheory.MemLp.integrable_norm_inner_sq_prod`: the squared norm `‖⟪f x, g y⟫‖²` of the
  inner product of two square-integrable functions of independent variables is integrable.
* `MeasureTheory.MemLp.integral_integral_norm_inner_sq_eq_sum_sum`: `∫∫ ‖⟪f x, f y⟫‖²` is the sum of
  the squared norms of the entries of the second moment matrix of `f` in an orthonormal basis.
* `MeasureTheory.MemLp.sq_integral_norm_sq_le_finrank_mul_integral_integral_norm_inner_sq`: for a
  square-integrable function with values in an inner product space of dimension `d`,
  `(∫ ‖f‖²)² ≤ d ∫∫ ‖⟪f x, f y⟫‖²`. This is the Welch bound with integrals in place of finite sums;
  the finite version is TauCeti's
  `TauCeti.sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq`.

## References

* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform.
  Theory 20 (1974), 397–399.
-/

public section

open Module
open scoped InnerProductSpace

namespace MeasureTheory

variable {α F : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {f g : α → F}

/-- A square-integrable function has `∫ ‖f‖² dμ = 0` if and only if it vanishes almost
everywhere. -/
theorem MemLp.integral_norm_sq_eq_zero_iff (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)]
  exact Filter.eventually_congr (.of_forall fun x ↦ by simp)

/-- Two square-integrable functions have `∫ ‖f - g‖² dμ = 0` if and only if they agree almost
everywhere. -/
theorem MemLp.integral_norm_sub_sq_eq_zero_iff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x - g x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] g := by
  rw [← sub_ae_eq_zero]
  exact (hf.sub hg).integral_norm_sq_eq_zero_iff

/-- For square-integrable functions `f` and `g` with values in an inner product space, the squared
norm `‖⟪f x, g y⟫‖²` of the inner product is integrable for the product measure. -/
theorem MemLp.integrable_norm_inner_sq_prod {𝕜 α β E : Type*} [RCLike 𝕜] {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {f : α → E} {g : β → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (fun p : α × β ↦ ‖⟪f p.1, g p.2⟫_𝕜‖ ^ 2) (μ.prod ν) :=
  (hf.op_fst_snd continuous_inner
    ⟨1, fun a b ↦ by simpa only [one_mul] using norm_inner_le_norm a b⟩ hg).integrable_norm_pow
      two_ne_zero

/-- For a square-integrable function `f` with values in a finite-dimensional inner product space and
an orthonormal basis `b`, the double integral `∫∫ ‖⟪f x, f y⟫‖² ∂μ ∂μ` is the sum of the squared
norms of the matrix entries `∫ ⟪b i, f x⟫ ⟪f x, b j⟫ ∂μ`. This is the squared Hilbert–Schmidt norm
of the second moment operator `u ↦ ∫ ⟪f x, u⟫ • f x ∂μ`. -/
theorem MemLp.integral_integral_norm_inner_sq_eq_sum_sum {𝕜 α E ι : Type*} [RCLike 𝕜] [Fintype ι]
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {f : α → E} (hf : MemLp f 2 μ) (b : OrthonormalBasis ι 𝕜 E) :
    ∫ x, ∫ y, ‖⟪f x, f y⟫_𝕜‖ ^ 2 ∂μ ∂μ =
      ∑ i, ∑ j, ‖∫ x, ⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜 ∂μ‖ ^ 2 := by
  have hint (i j) : Integrable (fun x ↦ ⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜) μ :=
    (hf.const_inner (b i)).integrable_mul (hf.inner_const (b j))
  let T (i j) : 𝕜 := ∫ x, ⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜 ∂μ
  have hT (i j) : ((‖T i j‖ ^ 2 : ℝ) : 𝕜) = T i j * T j i := by
    have hconj : T j i = starRingEnd 𝕜 (T i j) := by
      simp only [T, ← integral_conj, map_mul, inner_conj_symm, mul_comm]
    rw [hconj, RCLike.mul_conj, RCLike.ofReal_pow]
  have hexp (x y : α) : ((‖⟪f x, f y⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, (⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜) * (⟪b j, f y⟫_𝕜 * ⟪f y, b i⟫_𝕜) := by
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, inner_conj_symm, ← b.sum_inner_mul_inner (f x),
      ← b.sum_inner_mul_inner (f y), mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner (x : α) : ∫ y, ∑ i, ∑ j, (⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜) *
      (⟪b j, f y⟫_𝕜 * ⟪f y, b i⟫_𝕜) ∂μ =
        ∑ i, ∑ j, (⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜) * T j i := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    simp only [integral_const_mul, T]
  change _ = ∑ i, ∑ j, ‖T i j‖ ^ 2
  apply RCLike.ofReal_injective (K := 𝕜)
  simp only [← integral_ofReal, hexp, RCLike.ofReal_sum, hT, hinner]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  simp only [integral_mul_const, T]

/-- **The Welch bound for integrals.** A square-integrable function `f` with values in an inner
product space of dimension `d` over `𝕜` satisfies
`(∫ ‖f x‖² ∂μ)² ≤ d ∫∫ ‖⟪f x, f y⟫‖² ∂μ ∂μ`. The left side is the squared trace, and the double
integral the squared Hilbert–Schmidt norm, of the second moment operator
`u ↦ ∫ ⟪f x, u⟫ • f x ∂μ`. -/
theorem MemLp.sq_integral_norm_sq_le_finrank_mul_integral_integral_norm_inner_sq {𝕜 α E : Type*}
    [RCLike 𝕜] {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) ^ 2 ≤ finrank 𝕜 E * ∫ x, ∫ y, ‖⟪f x, f y⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  set b := stdOrthonormalBasis 𝕜 E
  -- The second moment operator, given by its matrix in the basis `b`.
  let A : End 𝕜 E := Matrix.toLin b.toBasis b.toBasis
    (.of fun i j ↦ ∫ x, ⟪b i, f x⟫_𝕜 * ⟪f x, b j⟫_𝕜 ∂μ)
  have htrace : LinearMap.trace 𝕜 E A = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    simp only [A, Matrix.trace_toLin_eq, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [← integral_ofReal, ← integral_finsetSum _ fun i _ ↦
      (hf.const_inner (b i)).integrable_mul (hf.inner_const (b i))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [mul_comm ⟪b _, f x⟫_𝕜, b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_pow]
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E A ^ 2 =
      ∫ x, ∫ y, ‖⟪f x, f y⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
    simp only [hf.integral_integral_norm_inner_sq_eq_sum_sum b, A,
      ← LinearMap.frobenius_norm_toMatrix _ b b, LinearMap.toMatrix_toLin,
      Matrix.frobenius_norm_sq_eq_sum_norm_sq, Matrix.of_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (LinearMap.norm_trace_le_sqrt_finrank_mul_frobenius A) 2
  rwa [htrace, RCLike.norm_of_nonneg (integral_nonneg fun x ↦ by positivity), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), hfrob] at h

end MeasureTheory
