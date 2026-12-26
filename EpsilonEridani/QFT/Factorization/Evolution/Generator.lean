/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.MeasurableExtensions
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace

/-!
# The DGLAP generator and its moment-space form

The right-hand side of the DGLAP system is the operator `A : f ↦ P ⊗ f`, acting on a vector of
densities `f = (f_t)` indexed by the parton species through a matrix `P = (P_st)` of kernels,

  `(A f)_s (x) = ∑_t (P_st ⊗ f_t) (x)`.

The leading-order kernels are distributions, not functions: `P_qq` and `P_gg` carry a plus
distribution `[1 / (1 - z)]₊` and a `δ(1 - z)` term. So the entries of `P` are coefficient
functionals (`EpsilonEridani.QFT.Factorization.CoefficientFunctional`), each acting on a density
by the collinear convolution `CoefficientFunctional.convolve`. For integrable kernels this is the
`dglapOperator` of `EpsilonEridani.QFT.Factorization.Evolution.Basic`
(`dglapGenerator_ofRegular_eq_dglapOperator`); for the leading-order kernels it is the operator
that the function-valued `dglapOperator` cannot express.

The Mellin transform intertwines `A` with multiplication by the matrix of kernel moments:

  `M[A f](N) = γ(N) M[f](N)`.

This is the convolution theorem of `KernelForm.mellinDis_convolve_pairing_ofReal` applied entry
by entry, and it is what turns the integro-differential DGLAP system into the linear ordinary
differential equations of `Evolution/MomentSpace.lean`. That module indexes moments by the power
of `z` (`momentumMomentIndex = 1`, `valenceMomentIndex = 0`) rather than as `mellinDis` does here
(quark number at `N = 1`, momentum at `N = 2`), so the index `N` here, including the natural
indices `n ≥ 2` below, is its index `N - 1`. For the leading-order kernel matrix
`loKernelMatrix`, whose flavour structure is `Particles.Parton.Species.flavorBlindMatrix`, the
moment matrix at a real index `σ > 1` is the flavour-blind matrix of the four kernel moments; at
natural indices `n ≥ 2` it is that of the four anomalous dimensions `gammaQQ`, `gammaQG`,
`gammaGQ` and `gammaGG`. Through the singlet decomposition of
`EpsilonEridani.Particles.Parton.SingletDecomposition`, when `n_f` (`c.nF`) is the number of quark
flavours `card Flavor`, the quark singlet and gluon moments of `A f` are `γ^S(n)` (`gammaS`)
applied to those of `f`; and every non-singlet combination of the moments of `A f` is `γ_qq(n)`
times the same combination of the moments of `f`.

The hypotheses are those of the convolution theorem: the transforms of the densities converge at
the index, and, for the entries with a plus part, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t`
converges absolutely as a double integral over the unit square. That holds for every density
`x ^ (-α) g x` with `g` Lipschitz on `(0, 1]` and `α < σ`
(`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith` in
`CoefficientFunctional`).

## Main definitions

* `dglapGenerator C f`: the action `(C ⊗ f)_s = ∑_t C_st ⊗ f_t` of a matrix of coefficient
  functionals on a vector of densities.
* `loKernelMatrix c`: the leading-order kernel matrix on the parton species, with the per-flavour
  kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind channels.
* `dglapGeneratorRhsLogScale C αs f i x τ`: the right-hand side
  `(α_s(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)` of the evolution equation of the generator of `C`.
* `IsDGLAPGeneratorLogScaleEquation C αs f`: the family `f` solves the evolution equation of the
  generator of `C` in the log scale on `0 < x ≤ 1`. It is direction-free: the spacelike and the
  timelike evolution differ only in the kernel matrix `C`.

## Main results

* `dglapGenerator_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_dglapGenerator`, `mellinDisConvergent_dglapGenerator`: entrywise convolution
  theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
* `mellinDis_dglapGenerator_flavorBlindMatrix`: for the flavour-blind matrix of any four kernels
  in normal form whose regular parts converge at a real index `σ`, `M[C ⊗ f](σ)` is the
  flavour-blind matrix of their moments applied to `M[f](σ)`;
  `mellinDisConvergent_dglapGenerator_flavorBlindMatrix` gives its convergence at any complex
  index. Entries without a plus part need no double-integral hypothesis.
* `dglapGenerator_zero`, `dglapGenerator_add`, `dglapGenerator_smul`, `dglapGenerator_neg`,
  `dglapGenerator_sub`: linearity in the matrix.
* `mellinDis_dglapGenerator_loKernelMatrix`: at a real index `σ > 1`, `M[A f](σ)` is the
  flavour-blind matrix of the moments `M[P_qq](σ)`, `M[P_qg](σ)`, `M[P_gq](σ)`, `M[P_gg](σ)`
  applied to `M[f](σ)`; `mellinDisConvergent_dglapGenerator_loKernelMatrix` gives its
  convergence at every complex index with `1 < Re N`.
* `mellinDis_dglapGenerator_loKernelMatrix_natCast`: at natural `n ≥ 2` that matrix is the
  flavour-blind matrix of `γ_qq(n)`, `γ_qg(n)`, `γ_gq(n)`, `γ_gg(n)`
  (`flavorBlindMatrix_moment_natCast_eq_gamma`).
* `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`: when `n_f` (`c.nF`) is the number of
  quark flavours `card Flavor`, the singlet sector evolves by `γ^S(n)`.
* `dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector`: every non-singlet
  combination evolves by `γ_qq(n)`, with no gluon mixing.
* `dependsOn_flavorBlindMatrix_pairing`, `flavorBlindMatrix_pairing_apply_smul`,
  `flavorBlindMatrix_pairing_apply_sub`: the entries of the flavour-blind matrix of any four
  kernels in normal form depend only on the test function on `(0, 1]`, are homogeneous, and are
  subtractive where the defining integrals converge.
* `IsDGLAPGeneratorLogScaleEquation.sub`: the difference of two solutions with the same kernels
  and coupling is a solution, where the kernels act linearly; `loKernelMatrix_apply_sub` is that
  linearity for the leading-order kernels, `loKernelMatrix_apply_mellinTestFunction_sub` its form
  for the test functions of two densities, and
  `IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix` the resulting statement for them, in
  which only the integrals of the plus distribution are required to converge.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinMoment`: under a domination of the
  right-hand side, almost everywhere in `x` and locally uniformly in the scale, the moments of a
  solution are differentiable in the log scale with derivative the moment of the right-hand
  side.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`: when the Mellin transform
  intertwines the generator with the matrix of a moment-space system, the moments of a solution
  solve that system.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Parton.Species

/-! ### The generator of a matrix of coefficient functionals -/

section General

variable {ι : Type*} [Fintype ι]

/-- The action of a matrix `C = (C_st)` of coefficient functionals on a vector `f = (f_t)` of
densities: `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`, with each entry acting by the collinear
convolution `CoefficientFunctional.convolve`. For the matrix of splitting kernels this is the
right-hand side of the DGLAP system, without the coupling. -/
noncomputable def dglapGenerator (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : ℝ :=
  ∑ t, CoefficientFunctional.convolve (C s t) (f t) x

/-- Unfolding lemma for `dglapGenerator`, whose body is not exposed. -/
theorem dglapGenerator_apply (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : dglapGenerator C f s x = ∑ t, CoefficientFunctional.convolve (C s t) (f t) x :=
  (rfl)

/-- The zero matrix generates the zero vector. -/
@[simp]
theorem dglapGenerator_zero (f : ι → ℝ → ℝ) : dglapGenerator (0 : Matrix ι ι _) f = 0 := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.zero_apply, CoefficientFunctional.convolve_zero,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The generator is additive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_add (C D : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C + D) f = dglapGenerator C f + dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.add_apply, CoefficientFunctional.convolve_add,
    Finset.sum_add_distrib, Pi.add_apply]

/-- The generator is homogeneous in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_smul (a : ℝ) (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (a • C) f = a • dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.smul_apply, CoefficientFunctional.convolve_smul,
    ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

/-- The generator commutes with negation of the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_neg (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (-C) f = -dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.neg_apply, CoefficientFunctional.convolve_neg,
    Finset.sum_neg_distrib, Pi.neg_apply]

/-- The generator is subtractive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_sub (C D : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C - D) f = dglapGenerator C f - dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.sub_apply, CoefficientFunctional.convolve_sub,
    Finset.sum_sub_distrib, Pi.sub_apply]

/-- If every entry `C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N`, so does
the component `(C ⊗ f)_s`. -/
theorem mellinDisConvergent_dglapGenerator {C : Matrix ι ι CoefficientFunctional}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ι)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N) :
    Convolution.MellinDisConvergent (dglapGenerator C f s) N := by
  rw [funext (dglapGenerator_apply C f s)]
  exact Convolution.mellinDisConvergent_finsetSum Finset.univ fun t _ => hconv t

/-- **The moment transform intertwines the generator with a moment matrix.** If every entry
`C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N` equal to `m_st M[f_t](N)`,
then `M[(C ⊗ f)_s](N) = (m *ᵥ M[f](N))_s`. -/
theorem mellinDis_dglapGenerator {C : Matrix ι ι CoefficientFunctional} {f : ι → ℝ → ℝ} {N : ℂ}
    {m : Matrix ι ι ℂ} (s : ι)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N)
    (hmul : ∀ t, Convolution.mellinDis (CoefficientFunctional.convolve (C s t) (f t)) N =
      m s t * Convolution.mellinDis (f t) N) :
    Convolution.mellinDis (dglapGenerator C f s) N =
      (m *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  have h := Convolution.mellinDis_finsetSum Finset.univ
    (fun t => CoefficientFunctional.convolve (C s t) (f t)) N fun t _ => hconv t
  rw [funext (dglapGenerator_apply C f s)]
  simp only [mulVec, dotProduct, ← hmul]
  exact h

end General

/-- **Integrable kernels.** For a matrix of integrable splitting functions `P_st` at the scale
`Q2`, acting through `CoefficientFunctional.ofRegular`, the generator is the DGLAP operator
`dglapOperator P f` of `EpsilonEridani.QFT.Factorization.Evolution.Basic` at every positive
momentum fraction. -/
theorem dglapGenerator_ofRegular_eq_dglapOperator {Flavor : Type} [Fintype Flavor]
    (P : SplittingKernel Flavor) (f : Particles.Parton.PDF.Pdf Flavor) (Q2 : ℝ) (s : Flavor)
    {x : ℝ} (hx : 0 < x) :
    dglapGenerator (Matrix.of fun s t => CoefficientFunctional.ofRegular fun y => P s t y Q2)
        (fun t z => f t z Q2) s x =
      dglapOperator P f s x Q2 := by
  rw [dglapGenerator_apply, dglapOperator]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.of_apply]
  exact ((Convolution.isCollinearKernel_collinearKernel _).convolveAt_eq_convolve_ofRegular _
    hx).symm

/-! ### The leading-order generator -/

section LeadingOrder

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order splitting-kernel matrix on the parton species: `P_qq` between a quark (or
antiquark) and itself, the per-flavour `P_qg` from the gluon to each quark and antiquark, `P_gq`
from each quark and antiquark to the gluon, `P_gg` from the gluon to itself, and zero between
different quark species. The entry in row `s` and column `t` is the kernel for finding `s` inside
`t`, acting on test functions by `KernelForm.pairing`. -/
noncomputable def loKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing

/-- Unfolding lemma for `loKernelMatrix`, whose body is not exposed. -/
theorem loKernelMatrix_def :
    loKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing :=
  (rfl)

/-- Every entry of the flavour-blind matrix of four kernels in normal form depends only on the
values of the test function on `(0, 1]`. -/
theorem dependsOn_flavorBlindMatrix_pairing (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    DependsOn (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t)
      (Ioc 0 1) :=
  flavorBlindMatrix_induction (p := fun C : CoefficientFunctional => DependsOn C (Ioc 0 1))
    (fun _ _ _ => rfl)
    Pqq.dependsOn_pairing Pqg.dependsOn_pairing Pgq.dependsOn_pairing Pgg.dependsOn_pairing s t

/-- Every entry of the flavour-blind matrix of four kernels in normal form is homogeneous on
arbitrary test functions. -/
@[simp]
theorem flavorBlindMatrix_pairing_apply_smul (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor)
    (a : ℝ) (φ : ℝ → ℝ) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (a • φ) =
      a * flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ :=
  flavorBlindMatrix_induction (p := fun C : CoefficientFunctional => C (a • φ) = a * C φ)
    (mul_zero a).symm
    (Pqq.pairing_apply_smul a φ) (Pqg.pairing_apply_smul a φ)
    (Pgq.pairing_apply_smul a φ) (Pgg.pairing_apply_smul a φ) s t

/-- Every entry of the flavour-blind matrix of four kernels in normal form is subtractive on test
functions against which the regular parts are integrable, provided that the entry has no plus part
or the integrands of both test functions against `[1 / (1 - z)]₊` converge. -/
theorem flavorBlindMatrix_pairing_apply_sub {Pqq Pqg Pgq Pgg : KernelForm} (s t : Species Flavor)
    {φ ψ : ℝ → ℝ}
    (hqqφ : IntervalIntegrable (fun z => Pqq.regular z * φ z) volume 0 1)
    (hqqψ : IntervalIntegrable (fun z => Pqq.regular z * ψ z) volume 0 1)
    (hqgφ : IntervalIntegrable (fun z => Pqg.regular z * φ z) volume 0 1)
    (hqgψ : IntervalIntegrable (fun z => Pqg.regular z * ψ z) volume 0 1)
    (hgqφ : IntervalIntegrable (fun z => Pgq.regular z * φ z) volume 0 1)
    (hgqψ : IntervalIntegrable (fun z => Pgq.regular z * ψ z) volume 0 1)
    (hggφ : IntervalIntegrable (fun z => Pgg.regular z * φ z) volume 0 1)
    (hggψ : IntervalIntegrable (fun z => Pgg.regular z * ψ z) volume 0 1)
    (hplus : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (φ - ψ) =
      flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ -
        flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t ψ :=
  flavorBlindMatrix_induction₂
    (p := fun (C : CoefficientFunctional) (a : ℝ) => a = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1 → C (φ - ψ) = C φ - C ψ)
    (fun _ => (sub_zero 0).symm)
    (Pqq.pairing_apply_sub hqqφ hqqψ) (Pqg.pairing_apply_sub hqgφ hqgψ)
    (Pgq.pairing_apply_sub hgqφ hgqψ) (Pgg.pairing_apply_sub hggφ hggψ) s t hplus

/-- Every entry of the leading-order kernel matrix depends only on the values of the test function
on `(0, 1]`. -/
theorem dependsOn_loKernelMatrix (s t : Species Flavor) :
    DependsOn (loKernelMatrix c s t) (Ioc 0 1) := by
  rw [loKernelMatrix_def]
  exact dependsOn_flavorBlindMatrix_pairing _ _ _ _ s t

/-- Every entry of the leading-order kernel matrix is homogeneous on arbitrary test functions. -/
@[simp]
theorem loKernelMatrix_apply_smul (s t : Species Flavor) (a : ℝ) (φ : ℝ → ℝ) :
    loKernelMatrix c s t (a • φ) = a * loKernelMatrix c s t φ := by
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_pairing_apply_smul _ _ _ _ s t a φ

/-- Every entry of the leading-order kernel matrix is subtractive on test functions `φ` for which
`φ z / z` is integrable on `[0, 1]` and the integrand against `[1 / (1 - z)]₊` converges. -/
theorem loKernelMatrix_apply_sub (s t : Species Flavor) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hψ : IntervalIntegrable (fun z => ψ z / z) volume 0 1)
    (hφ' : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hψ' : IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    loKernelMatrix c s t (φ - ψ) = loKernelMatrix c s t φ - loKernelMatrix c s t ψ := by
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_pairing_apply_sub s t
    (intervalIntegrable_pqq_regular_mul c hφ.of_div_id)
    (intervalIntegrable_pqq_regular_mul c hψ.of_div_id)
    (intervalIntegrable_pqg_regular_mul c hφ.of_div_id)
    (intervalIntegrable_pqg_regular_mul c hψ.of_div_id)
    (intervalIntegrable_pgq_regular_mul c hφ) (intervalIntegrable_pgq_regular_mul c hψ)
    (intervalIntegrable_pgg_regular_mul c hφ) (intervalIntegrable_pgg_regular_mul c hψ)
    (Or.inr ⟨hφ', hψ'⟩)

/-- Every entry of the leading-order kernel matrix is subtractive on the test functions at
`0 < x ≤ 1` of two densities for which the integral of the plus distribution `[1 / (1 - z)]₊` in
the convolution converges; the remaining integrals then converge as well. -/
theorem loKernelMatrix_apply_mellinTestFunction_sub (s t : Species Flavor) {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction f x z - f x)) volume 0 1)
    (hg : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction g x z - g x)) volume 0 1) :
    loKernelMatrix c s t
        (Convolution.mellinTestFunction f x - Convolution.mellinTestFunction g x) =
      loKernelMatrix c s t (Convolution.mellinTestFunction f x) -
        loKernelMatrix c s t (Convolution.mellinTestFunction g x) := by
  rw [← Convolution.mellinTestFunction_one f hx.2] at hf
  rw [← Convolution.mellinTestFunction_one g hx.2] at hg
  exact loKernelMatrix_apply_sub c s t
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hf))
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hg)) hf hg

/-- Every entry of the flavour-blind matrix of four kernels in normal form convolves with a
density into one with a convergent Mellin transform at an index `N` at which the regular parts and
the density converge, provided that the entry has no plus part or the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`. -/
private theorem mellinDisConvergent_convolve_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) (s t : Species Flavor)
    (hint : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) (f t)) N :=
  flavorBlindMatrix_induction₂
    (p := fun (C : CoefficientFunctional) (a : ℝ) => a = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1) →
        Convolution.MellinDisConvergent (CoefficientFunctional.convolve C (f t)) N)
    (fun _ => CoefficientFunctional.mellinDisConvergent_convolve_zero (f t) N)
    (Pqq.mellinDisConvergent_convolve_pairing hqq (hf t))
    (Pqg.mellinDisConvergent_convolve_pairing hqg (hf t))
    (Pgq.mellinDisConvergent_convolve_pairing hgq (hf t))
    (Pgg.mellinDisConvergent_convolve_pairing hgg (hf t)) s t hint

/-- The convolution theorem for every entry of the flavour-blind matrix of four kernels in normal
form, at a real index `σ` at which the regular parts and the density converge, provided that the
entry has no plus part or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at
`σ`: the moment matrix is the flavour-blind matrix of the kernel moments. -/
private theorem mellinDis_convolve_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular σ)
    (hqg : Convolution.MellinDisConvergent Pqg.regular σ)
    (hgq : Convolution.MellinDisConvergent Pgq.regular σ)
    (hgg : Convolution.MellinDisConvergent Pgg.regular σ)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ) (s t : Species Flavor)
    (hint : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) (f t)) σ =
      flavorBlindMatrix (Pqq.moment σ : ℂ) (Pqg.moment σ) (Pgq.moment σ) (Pgg.moment σ) s t *
        Convolution.mellinDis (f t) σ :=
  flavorBlindMatrix_induction₃
    (p := fun (C : CoefficientFunctional) (a : ℝ) (m : ℂ) => a = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1) →
        Convolution.mellinDis (CoefficientFunctional.convolve C (f t)) σ =
          m * Convolution.mellinDis (f t) σ)
    (fun _ => by rw [CoefficientFunctional.mellinDis_convolve_zero, zero_mul])
    (Pqq.mellinDis_convolve_pairing_ofReal hqq (hf t))
    (Pqg.mellinDis_convolve_pairing_ofReal hqg (hf t))
    (Pgq.mellinDis_convolve_pairing_ofReal hgq (hf t))
    (Pgg.mellinDis_convolve_pairing_ofReal hgg (hf t)) s t hint

variable [Fintype Flavor]

/-- For four kernels in normal form whose regular parts converge at an index `N`, if the
transforms of the densities converge at `N` and, for every entry with a plus part, the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`, then every component of the
generator of their flavour-blind matrix has a convergent Mellin transform at `N`. -/
theorem mellinDisConvergent_dglapGenerator_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent
      (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s) N :=
  mellinDisConvergent_dglapGenerator s
    fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t)

/-- **A flavour-blind generator in moment space, at a real index.** For four kernels in normal
form whose regular parts converge at a real index `σ`, if the transforms of the densities converge
at `σ` and, for every entry with a plus part, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t`
converges absolutely at `σ`, then the Mellin transform at `σ` of the generator of their
flavour-blind matrix is the flavour-blind matrix of the kernel moments `M[P_qq](σ)`, `M[P_qg](σ)`,
`M[P_gq](σ)`, `M[P_gg](σ)` applied to `M[f](σ)`. -/
theorem mellinDis_dglapGenerator_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular σ)
    (hqg : Convolution.MellinDisConvergent Pqg.regular σ)
    (hgq : Convolution.MellinDisConvergent Pgq.regular σ)
    (hgg : Convolution.MellinDisConvergent Pgg.regular σ)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis
        (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
        σ) =
      flavorBlindMatrix (Pqq.moment σ : ℂ) (Pqg.moment σ) (Pgq.moment σ) (Pgg.moment σ) *ᵥ
        fun t => Convolution.mellinDis (f t) σ :=
  funext fun s => mellinDis_dglapGenerator s
    (fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))
    (fun t => mellinDis_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))

/-- At an index `N` with `1 < Re N`, at which the transforms of the densities converge and the
Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t` converge absolutely, every component of the
leading-order generator `A f` has a convergent Mellin transform. -/
theorem mellinDisConvergent_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent (dglapGenerator (loKernelMatrix c) f s) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loKernelMatrix_def]
  exact mellinDisConvergent_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pqg_regular c hN0)
    (mellinDisConvergent_pgq_regular c hN) (mellinDisConvergent_pgg_regular c hN) hf
    (fun _ t => Or.inr (hint t)) s

/-- **The leading-order generator in moment space, at a real index.** For `σ > 1`, if the
transforms of the densities converge at `σ` and the Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t`
converge absolutely, then `M[A f](σ)` is the flavour-blind matrix of the kernel moments
`M[P_qq](σ)`, `M[P_qg](σ)`, `M[P_gq](σ)`, `M[P_gg](σ)` applied to `M[f](σ)`. -/
theorem mellinDis_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) σ) =
      flavorBlindMatrix ((pqq c).moment σ : ℂ) ((pqg c).moment σ) ((pgq c).moment σ)
          ((pgg c).moment σ) *ᵥ
        fun t => Convolution.mellinDis (f t) σ := by
  have hσ0 : (0 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  rw [loKernelMatrix_def]
  exact mellinDis_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hσ0) (mellinDisConvergent_pqg_regular c hσ0)
    (mellinDisConvergent_pgq_regular c hσ1) (mellinDisConvergent_pgg_regular c hσ1) hf
    fun _ t => Or.inr (hint t)

/-- **The moment transform intertwines the leading-order generator with the anomalous-dimension
matrix.** At a natural index `n ≥ 2`, under the hypotheses of
`mellinDis_dglapGenerator_loKernelMatrix`, `M[A f](n) = γ(n) M[f](n)`, with `γ(n)` the
flavour-blind matrix of the anomalous dimensions `γ_qq(n)`, `γ_qg(n)`, `γ_gq(n)` and `γ_gg(n)`. -/
theorem mellinDis_dglapGenerator_loKernelMatrix_natCast {f : Species Flavor → ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      flavorBlindMatrix (gammaQQ c n) (gammaQG c n) (gammaGQ c n) (gammaGG c n) *ᵥ
        fun t => Convolution.mellinDis (f t) n := by
  have hn1ℕ : 1 < n := by omega
  have h := mellinDis_dglapGenerator_loKernelMatrix c (σ := n) (Nat.one_lt_cast.mpr hn1ℕ)
    (by simpa only [Complex.ofReal_natCast] using hf)
    (by simpa only [Complex.ofReal_natCast] using hint)
  simp only [Complex.ofReal_natCast] at h
  rw [h, flavorBlindMatrix_moment_natCast_eq_gamma c hn]

/-- **The singlet sector evolves by `γ^S`.** When `n_f` is the number of quark flavours, at a
natural index `n ≥ 2` and under the hypotheses of `mellinDis_dglapGenerator_loKernelMatrix`, the
quark singlet and gluon moments of `A f` are the singlet anomalous-dimension matrix `γ^S(n)`
applied to those of `f`. -/
theorem singletGluon_mellinDis_dglapGenerator_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {f : Species Flavor → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    singletGluon (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      gammaS c n *ᵥ singletGluon fun t => Convolution.mellinDis (f t) n := by
  rw [mellinDis_dglapGenerator_loKernelMatrix_natCast c hn hf hint,
    singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf]

/-- **Non-singlet combinations evolve by `γ_qq`.** At a natural index `n ≥ 2` and under the
hypotheses of `mellinDis_dglapGenerator_loKernelMatrix`, for every non-singlet `w` (such as a
valence combination `q_i - qbar_i` of a quark and its antiquark, or a flavour difference) the
combination `w ⬝ᵥ M[A f](n)` of the moments of `A f` is `γ_qq(n)` times the same combination of
the moments of `f`: the gluon does not mix with it. -/
theorem dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector
    {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector) {f : Species Flavor → ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (w ⬝ᵥ fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      gammaQQ c n * (w ⬝ᵥ fun t => Convolution.mellinDis (f t) n) := by
  rw [mellinDis_dglapGenerator_loKernelMatrix_natCast c hn hf hint,
    dotProduct_flavorBlindMatrix_mulVec_of_mem_nonSingletSector _ _ _ _ hw]

end LeadingOrder

/-! ### The evolution equation of a generator -/

section Equation

variable {ι : Type} [Fintype ι]

/-- The right-hand side of the DGLAP equation in the log scale `τ = log Q²` for the generator of
a matrix `C` of coefficient functionals, acting on a family `f i x Q²`:

`dglapGeneratorRhsLogScale C αs f i x τ = (αs(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)`.

The prefactor follows `dglapRhsLogScale`. -/
noncomputable def dglapGeneratorRhsLogScale (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) (i : ι) (x τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator C (fun j w => f j w (Real.exp τ)) i x

/-- Unfolding lemma for `dglapGeneratorRhsLogScale`, whose body is not exposed. -/
theorem dglapGeneratorRhsLogScale_def (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) (i : ι) (x τ : ℝ) :
    dglapGeneratorRhsLogScale C αs f i x τ =
      αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator C (fun j w => f j w (Real.exp τ)) i x :=
  (rfl)

/-- The DGLAP evolution equation in the log scale `τ = log Q²` for the generator of a matrix `C`
of coefficient functionals: for every index `i` and momentum fraction `0 < x ≤ 1`, the function
`s ↦ f i x (exp s)` has derivative `dglapGeneratorRhsLogScale C αs f i x τ` at every `τ`.

The equation does not depend on the direction of the evolution: that is carried by `C`. At
leading order, for example, the matrix of spacelike kernels evolves densities and its
transpose evolves the fragmentation functions of the partons into one hadron. The equation is
imposed for `0 < x ≤ 1`, the interval on which `CoefficientFunctional.convolve` is the
collinear convolution. -/
def IsDGLAPGeneratorLogScaleEquation (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ,
    HasDerivAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) τ

/-- Characterisation of `IsDGLAPGeneratorLogScaleEquation`, whose body is not exposed. -/
theorem isDGLAPGeneratorLogScaleEquation_iff {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ} :
    IsDGLAPGeneratorLogScaleEquation C αs f ↔ ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ,
      HasDerivAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) τ :=
  Iff.rfl

/-- A solution of the generator equation has, at every `0 < x ≤ 1` and every log scale `τ`, the
right-hand side of the equation as its derivative in the log scale. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs f)
    (i : ι) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (τ : ℝ) :
    HasDerivAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) τ :=
  isDGLAPGeneratorLogScaleEquation_iff.mp hf i x hx τ

/-- The `deriv` form of the generator equation at `0 < x ≤ 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.deriv_eq {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs f)
    (i : ι) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (τ : ℝ) :
    deriv (fun s => f i x (Real.exp s)) τ = dglapGeneratorRhsLogScale C αs f i x τ :=
  (hf.hasDerivAt i hx τ).deriv

/-- **The difference of two solutions is a solution.** If `f` and `g` solve the generator equation
of the same matrix `C` with the same coupling, then so does `f - g`, provided that every entry of
`C` is subtractive on the test functions of `f` and `g`, at every `0 < x ≤ 1` and every scale.
Coefficient functionals are not linear on all test functions, because the integrals defining them
need not converge; for the leading-order kernels the condition is supplied by
`loKernelMatrix_apply_mellinTestFunction_sub`. -/
theorem IsDGLAPGeneratorLogScaleEquation.sub {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {f g : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs f)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs g)
    (hC : ∀ i j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ,
      C i j (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x -
          Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x) =
        C i j (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x) -
          C i j (Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x)) :
    IsDGLAPGeneratorLogScaleEquation C αs (f - g) := by
  intro i x hx τ
  convert (hf.hasDerivAt i hx τ).sub (hg.hasDerivAt i hx τ) using 1
  simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply,
    CoefficientFunctional.convolve_def, Pi.sub_apply, Convolution.mellinTestFunction_sub]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => hC i j x hx τ)

/-- **The difference of two leading-order solutions is a solution.** If `f` and `g` solve the
generator equation of the leading-order kernels with the same coupling, then so does `f - g`,
provided that the integral of the plus distribution `[1 / (1 - z)]₊` in the convolution converges
for both families, at every `0 < x ≤ 1` and every scale; the remaining integrals then converge as
well. -/
theorem IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix {Flavor : Type} [Fintype Flavor]
    [DecidableEq Flavor] (c : ColorFactors) {αs : RunningCoupling}
    {f g : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f)
    (hg : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs g)
    (hfi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x z - f j x (Real.exp τ)))
      volume 0 1)
    (hgi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x z - g j x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs (f - g) :=
  hf.sub hg fun i j x hx τ =>
    loKernelMatrix_apply_mellinTestFunction_sub c i j hx (hfi j x hx τ) (hgi j x hx τ)

/-- **Differentiation of the moments under the integral sign.** Let `f` solve the generator
equation of `C`. If the moment integrands `x ^ n f_i(x, e^s)` are almost everywhere strongly
measurable on `(0, 1]` at every scale `s` near `τ` and integrable at `τ`, and for almost every
`x ∈ (0, 1]` the moment integrand `x ^ n` times the right-hand side is dominated by an integrable
`bound x`, uniformly for `s` in a ball around `τ`, then the `n`-th moment `mellinMoment f n i` is
differentiable in the log scale at `τ` with derivative the `n`-th moment of the right-hand
side. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinMoment
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f) {n : ℕ} {i : ι} {τ : ℝ}
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => PDF.mellinMoment f n i (Real.exp s))
      (∫ x in Ioc (0 : ℝ) 1, x ^ n * dglapGeneratorRhsLogScale C αs f i x τ) τ := by
  have hdiff (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
      HasDerivAt (fun s => x ^ n * f i x (Real.exp s))
        (x ^ n * dglapGeneratorRhsLogScale C αs f i x s) s :=
    (hf.hasDerivAt i hx s).const_mul _
  have hdiff' : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ Metric.ball τ ε,
      HasDerivAt (fun s => x ^ n * f i x (Real.exp s))
        (x ^ n * dglapGeneratorRhsLogScale C αs f i x s) s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s _ => hdiff x hx s
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => x ^ n * f i x (Real.exp s))
    (F' := fun s x => x ^ n * dglapGeneratorRhsLogScale C αs f i x s)
    (Metric.ball_mem_nhds τ hε) hmeas hint
    (aestronglyMeasurable_of_hasDerivAt hmeas
      (hdiff'.mono fun x hx => hx τ (Metric.mem_ball_self hε)))
    (hbound.mono fun x hx s hs => by
      rw [Real.norm_eq_abs]
      exact hx s hs) hb hdiff'
  simpa only [PDF.mellinMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one]
    using key.2

/-- **The moments of a solution of the generator equation solve the moment-space system.** Let
`f` solve the generator equation of `C` with running coupling `αs`, and let `S` be a moment-space
system with log-scale coupling `τ ↦ αs(e^τ)`. Suppose that at every log scale the moment
integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the moment integrand of the right-hand side
is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly in the
scale, and the Mellin transform at `n + 1` intertwines the generator of `C` with `S.gamma n`.
Then the `n`-th moment vector `momentVector f n`, `τ ↦ (mellinMoment f n j (e^τ))_j`, solves `S`
at index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f) {n : ℕ} {S : DglapMomentSystem ι}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      S.gamma n *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolution S n (momentVector f n) := by
  intro i τ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i τ
  have hA := hf.hasDerivAt_mellinMoment
    (Filter.Eventually.of_forall fun s => (hint i s).aestronglyMeasurable) (hint i τ) hε hb hbd
  -- The moment of the right-hand side is the coupling times the moment of the generator.
  have hpull : ∫ x in Ioc (0 : ℝ) 1, x ^ n * dglapGeneratorRhsLogScale C αs f i x τ =
      αs (Real.exp τ) / (2 * Real.pi) *
        ∫ x in Ioc (0 : ℝ) 1, x ^ n * dglapGenerator C (fun j w => f j w (Real.exp τ)) i x := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [dglapGeneratorRhsLogScale_def]
    ring
  -- The moment of the generator is its Mellin transform at `n + 1`, which `hC` evaluates.
  have hgen := congrFun (hC τ) i
  rw [Convolution.mellinDis_natCast_add_one_eq_ofReal] at hgen
  simp only [Convolution.mellinDis_eq_mellinMoment] at hgen
  have hvalue : ((∫ x in Ioc (0 : ℝ) 1, x ^ n * dglapGeneratorRhsLogScale C αs f i x τ : ℝ) : ℂ) =
      momentRhs S n τ (momentVector f n τ) i := by
    rw [hpull, Complex.ofReal_mul, hgen]
    simp only [momentRhs, momentVector_apply, hα, Matrix.mulVec, dotProduct]
  rw [← hvalue]
  simp only [momentVector_apply]
  exact hA.ofReal_comp

end Equation

end Evolution
end Factorization
end QFT
end EpsilonEridani
