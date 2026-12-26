/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.FragmentationSumRule
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# Leading-order timelike evolution of fragmentation functions

The fragmentation functions `D_h^i(z, Q²)` of the parton species `i` into a hadron `h` evolve in
the log scale `τ = log Q²` by the timelike DGLAP equation

  `∂_τ D_h^i(z) = (α_s / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z)`,

where the timelike kernel `P^T_ij` describes a parton `i` that produces a parton `j` carrying
the fraction `z` of its momentum, `j` then fragmenting into `h`. The equation is linear in the
family at fixed `h`, and the hadron is a spectator.

At leading order each timelike splitting kernel is the spacelike kernel of the same splitting
(Gribov–Lipatov): the kernel for `i` to produce `j` is the kernel `P_ji` for finding `j` inside
`i`. The timelike equation sums over the produced parton `j` at fixed parent `i`, whereas the
spacelike one sums over the parent at fixed produced parton, so the timelike kernel matrix is
the *transpose* of the spacelike `loKernelMatrix`. This file does not derive that coincidence:
it imposes it by defining `loTimelikeKernelMatrix` as that transpose, and
`loTimelikeKernelMatrix_eq_transpose` is the unfolding lemma. On the
parton species its flavour-blind channels are exchanged: a quark fragments through a gluon by
`P_gq`, and the gluon fragments through each quark and antiquark by `P_qg`. The difference
between the two directions lives entirely in the kernel. So the timelike equation is the
direction-free generator equation `IsDGLAPGeneratorLogScaleEquation` of `Generator`, applied to
the fragmentation functions of each hadron with the kernel matrix `loTimelikeKernelMatrix`.

The Mellin transform intertwines the leading-order timelike generator with the transpose of the
leading-order anomalous-dimension matrix
(`mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`). Integrating the generator equation
of `loTimelikeKernelMatrix` against `z ^ n` therefore turns the `n`-th moments of a solution, such
as the fragmentation functions into one hadron, into a solution of the moment-space system of
`MomentSpace`, at index `n`, with the matrix `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the
Mellin index `n + 1`
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix`), the
instance of the direction-free `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`
at the timelike kernels. Its step under the integral sign is
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinMoment`, so the hypotheses are a
domination of the right-hand side, almost everywhere in `z` and locally uniformly in the scale,
the integrability of the moment integrands, and the absolute convergence of the Mellin integrands
of the plus distribution. At the momentum index this discharges the moment-space hypothesis of
`sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two`: a family solving the leading-order
timelike equation in `z` satisfies the momentum sum rule at every positive scale once it does at
one (`sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation`).

The equation is imposed for `0 < z ≤ 1`, the interval on which the moments integrate and on
which `CoefficientFunctional.convolve` is the collinear convolution `∫_z^1 (dy / y) P(y) D(z / y)`;
at `z ≤ 0` its value is not that of a convolution.

## Main definitions

* `loTimelikeKernelMatrix c`: the leading-order timelike kernel matrix on the parton species.
* `IsLOTimelikeDGLAPLogScaleEquation c αs D`: for every hadron `h`, the fragmentation functions
  `D h` solve the generator equation with the kernel matrix `loTimelikeKernelMatrix c` on
  `0 < z ≤ 1`.

## Main statements

* `loTimelikeKernelMatrix_eq_flavorBlindMatrix`: the channels of the leading-order timelike
  kernel matrix.
* `mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`: at a natural index `n ≥ 2` the Mellin
  transform of the timelike generator is `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` applied
  to the transforms of the family.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix`: the
  `n`-th moments, `n ≥ 1`, of a solution of the generator equation of `loTimelikeKernelMatrix`
  solve the transposed leading-order moment-space system.
* `sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation`: the momentum sum rule is conserved
  by the leading-order timelike evolution in `z`.

## References

* V. N. Gribov and L. N. Lipatov, *e+e- pair annihilation and deep inelastic ep scattering in
  perturbation theory*, Sov. J. Nucl. Phys. **15** (1972) 675.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. **81** (1982) 1, §4 and §6.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §9.2.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix Filter QCD Particles.Fragmentation Particles.Parton
  Particles.Parton.Species

/-! ### The leading-order timelike kernel matrix -/

section KernelMatrix

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order timelike splitting-kernel matrix on the parton species. The entry in row
`i` and column `j` is the kernel for the parton `i` to produce the parton `j`, which at leading
order is the spacelike kernel for finding `j` inside `i`. The matrix is defined as the transpose
of `loKernelMatrix`, which imposes that leading-order coincidence rather than deriving it. Its
flavour-blind channels are `P_qq` between a quark (or antiquark) and itself, `P_gq` from each
quark and antiquark to the gluon, the per-flavour `P_qg` from the gluon to each quark and
antiquark, `P_gg` from the gluon to itself, and zero between different quark species
(`loTimelikeKernelMatrix_eq_flavorBlindMatrix`). -/
noncomputable def loTimelikeKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  (loKernelMatrix c)ᵀ

/-- The unfolding lemma for `loTimelikeKernelMatrix`, whose body is not exposed: by definition,
the leading-order timelike kernel matrix is the transpose of the spacelike one. -/
theorem loTimelikeKernelMatrix_eq_transpose :
    loTimelikeKernelMatrix (Flavor := Flavor) c = (loKernelMatrix c)ᵀ :=
  (rfl)

/-- The leading-order timelike kernel matrix in channel form: the flavour-blind matrix of the
kernels `P_qq`, `P_gq`, `P_qg`, `P_gg`, each acting on test functions by `KernelForm.pairing`. -/
theorem loTimelikeKernelMatrix_eq_flavorBlindMatrix :
    loTimelikeKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pgq c).pairing (pqg c).pairing (pgg c).pairing := by
  rw [loTimelikeKernelMatrix_eq_transpose, loKernelMatrix_def, transpose_flavorBlindMatrix]

/-- Entrywise form of `loTimelikeKernelMatrix_eq_transpose`. -/
@[simp]
theorem loTimelikeKernelMatrix_apply (i j : Species Flavor) :
    loTimelikeKernelMatrix c i j = loKernelMatrix c j i := by
  rw [loTimelikeKernelMatrix_eq_transpose, transpose_apply]

variable [Fintype Flavor]

/-- **The leading-order timelike generator in moment space, at a real index.** For `σ > 1`, if
the transforms of the family `f` converge at `σ` and the Mellin integrands of
`[1 / (1 - z)]₊ ⊗ f_t` converge absolutely, then the transform at `σ` of
`dglapGenerator (loTimelikeKernelMatrix c) f` is the flavour-blind matrix of the kernel moments
`M[P_qq](σ)`, `M[P_gq](σ)`, `M[P_qg](σ)`, `M[P_gg](σ)` applied to `M[f](σ)`. -/
theorem mellinDis_dglapGenerator_loTimelikeKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loTimelikeKernelMatrix c) f s) σ) =
      flavorBlindMatrix ((pqq c).moment σ : ℂ) ((pgq c).moment σ) ((pqg c).moment σ)
          ((pgg c).moment σ) *ᵥ
        fun t => Convolution.mellinDis (f t) σ := by
  have hσ0 : (0 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  rw [loTimelikeKernelMatrix_eq_flavorBlindMatrix]
  exact mellinDis_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hσ0) (mellinDisConvergent_pgq_regular c hσ1)
    (mellinDisConvergent_pqg_regular c hσ0) (mellinDisConvergent_pgg_regular c hσ1) hf
    fun _ t => Or.inr (hint t)

/-- **The moment transform intertwines the leading-order timelike generator with the transposed
anomalous-dimension matrix.** At a natural index `n ≥ 2`, under the hypotheses of
`mellinDis_dglapGenerator_loTimelikeKernelMatrix`, the transform at `n` of
`dglapGenerator (loTimelikeKernelMatrix c) f` is `γ(n)ᵀ M[f](n)`, where `γ(n)ᵀ` is the
flavour-blind matrix of `γ_qq(n)`, `γ_gq(n)`, `γ_qg(n)` and `γ_gg(n)`. -/
theorem mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast {f : Species Flavor → ℝ → ℝ}
    {n : ℕ} (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loTimelikeKernelMatrix c) f s) n) =
      flavorBlindMatrix (gammaQQ c n) (gammaGQ c n) (gammaQG c n) (gammaGG c n) *ᵥ
        fun t => Convolution.mellinDis (f t) n := by
  have hn1ℕ : 1 < n := by omega
  have h := mellinDis_dglapGenerator_loTimelikeKernelMatrix c (σ := n) (Nat.one_lt_cast.mpr hn1ℕ)
    (by simpa only [Complex.ofReal_natCast] using hf)
    (by simpa only [Complex.ofReal_natCast] using hint)
  simp only [Complex.ofReal_natCast] at h
  rw [h, ← transpose_flavorBlindMatrix ((pqq c).moment n : ℂ),
    flavorBlindMatrix_moment_natCast_eq_gamma c hn, transpose_flavorBlindMatrix]

end KernelMatrix

/-! ### The leading-order timelike evolution equation -/

section LeadingOrder

variable (c : ColorFactors) {Hadron Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- The leading-order timelike DGLAP evolution equation in the log scale `τ = log Q²`: for every
hadron `h`, the fragmentation functions `D_h^i` of the partons into `h` solve the generator
equation `IsDGLAPGeneratorLogScaleEquation` with the kernel matrix `loTimelikeKernelMatrix c`.
That is, for `0 < z ≤ 1`,

`∂_τ D_h^i(z, e^τ) = (α_s(e^τ) / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z, e^τ)`,

the kernel `P^T_ij` being that for the parton `i` to produce the parton `j`. The hadron is a
spectator, and the equation is that of the spacelike evolution with the kernel matrix
transposed. -/
def IsLOTimelikeDGLAPLogScaleEquation (αs : RunningCoupling) (D : Frag Hadron (Species Flavor)) :
    Prop :=
  ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs (D h)

variable {c} in
/-- Characterisation of `IsLOTimelikeDGLAPLogScaleEquation`, whose body is not exposed. -/
theorem isLOTimelikeDGLAPLogScaleEquation_iff {αs : RunningCoupling}
    {D : Frag Hadron (Species Flavor)} :
    IsLOTimelikeDGLAPLogScaleEquation c αs D ↔
      ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs (D h) :=
  Iff.rfl

variable {c} in
/-- For each hadron `h`, a solution of the leading-order timelike equation solves the generator
equation of `loTimelikeKernelMatrix c` in its parton index. -/
theorem IsLOTimelikeDGLAPLogScaleEquation.isDGLAPGeneratorLogScaleEquation
    {αs : RunningCoupling} {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs D) (h : Hadron) :
    IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs (D h) :=
  isLOTimelikeDGLAPLogScaleEquation_iff.mp hD h

variable {c} in
/-- **The moments of a solution of the leading-order timelike generator equation solve the
transposed moment-space system.** Let `f` solve the generator equation of
`loTimelikeKernelMatrix c` with running coupling `αs`, for instance the fragmentation functions
`D h` into one hadron of a solution of `IsLOTimelikeDGLAPLogScaleEquation`, and let `S` be a
moment-space system with log-scale coupling `τ ↦ αs(e^τ)` whose matrix at the index `n ≥ 1` is
`flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`. Suppose that at
every log scale the moment integrands `z ^ n f_j(z)` are integrable on `(0, 1]`, the Mellin
integrands of `[1 / (1 - z)]₊ ⊗ f_j` converge absolutely at `n + 1`, and the moment integrand of
the right-hand side is dominated, at almost every `z ∈ (0, 1]`, by an integrable bound locally
uniformly in the scale. Then the `n`-th moment vector `momentVector f n`,
`τ ↦ (mellinMoment f n j (e^τ))_j`, solves `S` at index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs f) {n : ℕ}
    (hn : 1 ≤ n) {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaGQ c (n + 1))
      (gammaQG c (n + 1)) (gammaGG c (n + 1)))
    (hint : ∀ j τ, IntegrableOn (fun z => z ^ n * f j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => f j z (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z ^ n * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs f i z s| ≤ bound z) :
    IsMomentSolution S n (momentVector f n) := by
  refine hf.isMomentSolution_momentVector hα hint hbound fun τ => ?_
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hfconv (t : Species Flavor) :
      Convolution.MellinDisConvergent (fun w => f t w (Real.exp τ)) ((n + 1 : ℕ) : ℂ) := by
    rw [hcast]
    exact Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t τ)
  have hmellin := mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast c (n := n + 1)
    (by omega) hfconv fun t => by rw [hcast]; exact hplus t τ
  rw [hcast] at hmellin
  rw [hS]
  exact hmellin

variable {c} in
/-- **The momentum sum rule is conserved by the leading-order timelike evolution in `z`.** Let
`D` solve the leading-order timelike equation with a running coupling `αs` continuous in the log
scale, with `n_f` the number of quark flavours. Suppose that for every hadron `h`, at every log
scale, the first-moment integrands `z D_h^j(z)` are integrable on `(0, 1]`, the Mellin integrands
of `[1 / (1 - z)]₊ ⊗ D_h^j` converge absolutely at `N = 2`, and the first-moment integrand of the
right-hand side is dominated, at almost every `z ∈ (0, 1]`, by an integrable bound locally
uniformly in the scale. Then the momentum sum rule
`∑_h ∫₀¹ z D_h^i(z, Q²) dz = 1` at one positive squared scale `Q2₀` gives it at every positive
squared scale `Q2`. -/
theorem sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation [Fintype Hadron]
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling}
    (hα : Continuous fun τ => αs (Real.exp τ)) {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs D)
    (hint : ∀ h j τ, IntegrableOn (fun z => z * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ h j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ h i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs (D h) i z s| ≤ bound z)
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) (h₀ : ∀ i, ∑ h, zMoment D 1 h i Q2₀ = 1)
    (i : Species Flavor) :
    ∑ h, zMoment D 1 h i Q2 = 1 := by
  let S : DglapMomentSystem (Species Flavor) :=
    ⟨fun _ => flavorBlindMatrix (gammaQQ c 2) (gammaGQ c 2) (gammaQG c 2) (gammaGG c 2),
      fun τ => αs (Real.exp τ), hα⟩
  -- By construction `S` has the constant matrix `γ(2)ᵀ` and the log-scale coupling of `αs`.
  have hSγ (N : ℂ) : S.gamma N =
      flavorBlindMatrix (gammaQQ c 2) (gammaGQ c 2) (gammaQG c 2) (gammaGG c 2) := rfl
  have hSα : S.alphaSLogScale = fun τ => αs (Real.exp τ) := rfl
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  refine sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two c hnf (S := S) (hSγ _)
    (fun h => ?_) hQ2₀ hQ2 h₀ i
  have key := (hD.isDGLAPGeneratorLogScaleEquation h
    ).isMomentSolution_momentVector_loTimelikeKernelMatrix le_rfl (S := S) hSα
    ((hSγ _).trans (by rw [h2])) (by simpa only [pow_one] using hint h)
    (by rw [h2]; exact hplus h) (by simpa only [pow_one] using hbound h)
  -- The moment vector of `D h` is its family of `z`-moments.
  rw [momentumMomentIndex_eq_one]
  simpa only [Nat.cast_one, zMoment_eq_mellinMoment, ← momentVector_apply] using key

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani
