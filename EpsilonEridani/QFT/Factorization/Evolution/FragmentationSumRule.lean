/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Symmetries
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace

/-!
# The momentum sum rule of fragmentation under timelike evolution

The fragmentation functions `D_h^i(z, Q²)` of a parton `i` into the hadrons `h` evolve in the
scale with the *timelike* kernels, and the evolution runs in the opposite index to that of the
parton densities: a quark fragments either directly or by first radiating a gluon that then
fragments, so

  `∂_τ D_h^i = (α_s / 2π) ∑_j P_ji ⊗ D_h^j`,

with `P_ji` the kernel for `i → j`. At leading order the timelike kernels are the spacelike ones,
so in moment space the fragmentation functions into a fixed hadron solve the system whose
anomalous-dimension matrix is the *transpose* of the flavour-blind matrix of the parton densities.
At the momentum index this is

  `flavorBlindMatrix (γ_qq(2)) (γ_gq(2)) (γ_qg(2)) (γ_gg(2))`,

with the quark-from-gluon and gluon-from-quark channels exchanged.

The momentum sum rule `∑_h ∫₀¹ z D_h^i(z, Q²) dz = 1` asks for every parton `i` that the
hadron-summed first moments form the constant vector one. That vector is fixed by the evolution
exactly when the rows of the timelike matrix sum to zero, which are the columns of the spacelike
matrix: the timelike sum rule is conserved by the same momentum conservation of the splittings
that conserves the momentum sum rule of the parton densities. The evolution operator of the
transposed system is the transpose of the spacelike one, so its row sums are the column sums of
the spacelike operator, which `sumRule_conserved` fixes to one
(`sum_eq_one_of_isMomentSolution_of_sum_eq_zero`). The kernel-moment condition holds at leading
order by the closed-form moments of the four kernels (`one_vecMul_flavorBlindMatrix_two_eq_zero`).

The conservation is a statement about the sum over all hadrons at fixed parton, not about each
combination of partons. A non-singlet combination `w ⬝ᵥ D` of the fragmentation moments evolves
alone, with the quark-quark anomalous dimension as its rate, and at the momentum index that rate
is `γ_qq(2) = -(4/3) C_F`. Its first moment is therefore not conserved wherever it, the coupling
and `C_F` are non-zero. The difference of the favoured and the unfavoured combination of a net
valence flavour of a hadron is such a non-singlet combination, so its moments evolve alone at the
quark-quark rate.

The first moment `zMoment D 1` sits at the moment-space index `momentumMomentIndex = 1` of
`MomentSpace`, which is the literature's `N = 2` at which the anomalous dimensions are evaluated.
The scale argument of `zMoment` is the squared scale `Q²`, so the scale variables `Q2₀` and `Q2`
below are squared scales, and the log scale of the moment-space system is `τ = log Q²`.

## Scope

This file does not derive the moment-space system from a `z`-space timelike evolution equation.
That the first moments of the fragmentation functions solve a moment-space system is the
hypothesis `hD`. That its anomalous-dimension matrix is the leading-order timelike one is the
hypothesis `hS`, which encodes the leading-order coincidence of the timelike and spacelike kernels.
The reduction of the leading-order timelike equation in `z` to that system, by the Mellin
convolution theorem and differentiation under the moment integral, is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix` in
`Evolution/Timelike.lean`, and the conservation it then gives is
`sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation` there. What this file proves is
the conservation of the sum rule by any moment-space system with vanishing row sums, the
kernel-moment condition at `N = 2` for the leading-order timelike matrix, the decoupling of the
non-singlet combinations, among them the favoured-minus-unfavoured combination of a net valence
flavour, and the non-conservation of the non-singlet first moments.

## Main statements

* `sum_zMoment_one_eq_one_of_isMomentSolution`: if the first moments of the fragmentation
  functions into each hadron solve a moment-space system with vanishing row sums, the momentum sum
  rule at one positive squared scale gives it at every positive squared scale.
* `sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two`: the same for a moment-space system
  whose matrix at the momentum index is the leading-order timelike one, with no hypothesis on the
  anomalous dimensions beyond `n_f` being the number of quark flavours.
* `IsMomentSolution.hasDerivAt_dotProduct_of_mem_nonSingletSector`: a non-singlet combination of a
  solution of a flavour-blind system evolves alone, at the rate of the quark-quark entry.
* `IsMomentSolution.hasDerivAt_zMoment_favored_sub_zMoment_unfavored`: at a net valence flavour,
  the difference of the moments of the favoured and the unfavoured combination evolves alone, at the
  rate of the quark-quark entry.
* `IsMomentSolution.deriv_dotProduct_ne_zero_of_gamma_eq_flavorBlindMatrix_two`: at leading order
  and at the momentum index, a non-vanishing non-singlet first moment is not conserved.

## References

* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. **81** (1982) 1, §4.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §9.2.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Matrix Particles.Fragmentation Particles.Parton Particles.Parton.Species

/-! ### Conservation of the momentum sum rule -/

/-- **The fragmentation momentum sum rule is scale independent.** If, for every hadron `h`, the
first moments `∫₀¹ z D_h^i(z, Q²) dz` solve a moment-space system at the momentum index whose
anomalous-dimension matrix has vanishing row sums, then the momentum sum rule
`∑_h ∫₀¹ z D_h^i(z, Q²) dz = 1` for every parton `i` at one positive squared scale `Q2₀ = Q₀²`
gives it at every positive squared scale `Q2 = Q²`. -/
theorem sum_zMoment_one_eq_one_of_isMomentSolution {Hadron ι : Type} [Fintype Hadron]
    [Fintype ι] {S : DglapMomentSystem ι}
    (hrow : ∀ i, ∑ j, S.gamma momentumMomentIndex i j = 0) {D : Frag Hadron ι}
    (hD : ∀ h, IsMomentSolution S momentumMomentIndex fun τ i =>
      ((zMoment D 1 h i (Real.exp τ) : ℝ) : ℂ))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) (h₀ : ∀ i, ∑ h, zMoment D 1 h i Q2₀ = 1)
    (i : ι) :
    ∑ h, zMoment D 1 h i Q2 = 1 := by
  have key := sum_eq_one_of_isMomentSolution_of_sum_eq_zero hrow hD (τ₀ := Real.log Q2₀)
    (funext fun j => by simpa [Real.exp_log hQ2₀] using congrArg (fun x : ℝ => (x : ℂ)) (h₀ j))
    (Real.log Q2)
  have hi := congrFun key i
  simp only [Finset.sum_apply, Real.exp_log hQ2, Pi.one_apply] at hi
  exact_mod_cast hi

/-- **The momentum sum rule is conserved by leading-order timelike evolution.** If, for every
hadron `h`, the first moments of the fragmentation functions of the parton species into `h` solve
a moment-space system whose anomalous-dimension matrix at the momentum index is the leading-order
timelike matrix, the transpose of the flavour-blind matrix of the four leading-order anomalous
dimensions at `N = 2`, and `n_f` is the number of quark flavours, then the momentum sum rule at
one positive squared scale `Q2₀` gives it at every positive squared scale `Q2`. -/
theorem sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two (c : QCD.ColorFactors)
    {Hadron Flavor : Type} [Fintype Hadron] [Fintype Flavor] [DecidableEq Flavor]
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {S : DglapMomentSystem (Species Flavor)}
    (hS : S.gamma momentumMomentIndex =
      flavorBlindMatrix (gammaQQ c 2) (gammaGQ c 2) (gammaQG c 2) (gammaGG c 2))
    {D : Frag Hadron (Species Flavor)}
    (hD : ∀ h, IsMomentSolution S momentumMomentIndex fun τ i =>
      ((zMoment D 1 h i (Real.exp τ) : ℝ) : ℂ))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) (h₀ : ∀ i, ∑ h, zMoment D 1 h i Q2₀ = 1)
    (i : Species Flavor) :
    ∑ h, zMoment D 1 h i Q2 = 1 := by
  refine sum_zMoment_one_eq_one_of_isMomentSolution (fun k => ?_) hD hQ2₀ hQ2 h₀ i
  have hk := congrFun (one_vecMul_flavorBlindMatrix_two_eq_zero c hnf) k
  rw [hS, ← transpose_flavorBlindMatrix]
  simpa [vecMul, dotProduct] using hk

/-! ### Non-singlet combinations -/

/-- **Non-singlet combinations evolve alone.** For a moment-space system on the parton species
whose anomalous-dimension matrix at `N` is flavour blind, a non-singlet combination `w ⬝ᵥ F` of a
solution `F` evolves with no contribution from the singlet or the gluon: its derivative in the log
scale is the coupling `α_s / (2π)` times the quark-quark entry `qq` times `w ⬝ᵥ F` itself. This
is `IsMomentSolution.hasDerivAt_dotProduct_of_vecMul_eq_smul`, since a non-singlet `w` is a left
eigenvector of a flavour-blind matrix with eigenvalue `qq`.

The transpose of a flavour-blind matrix is flavour blind with the same quark-quark entry, so this
applies to the parton densities and to the fragmentation functions alike. -/
theorem IsMomentSolution.hasDerivAt_dotProduct_of_mem_nonSingletSector {Flavor : Type}
    [Fintype Flavor] [DecidableEq Flavor] {S : DglapMomentSystem (Species Flavor)} {N : ℂ}
    {qq qg gq gg : ℂ} (hS : S.gamma N = flavorBlindMatrix qq qg gq gg)
    {F : ℝ → Species Flavor → ℂ} (hF : IsMomentSolution S N F) {w : Species Flavor → ℂ}
    (hw : w ∈ nonSingletSector) (τ : ℝ) :
    HasDerivAt (fun s => w ⬝ᵥ F s)
      (((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) * qq * (w ⬝ᵥ F τ)) τ := by
  refine hF.hasDerivAt_dotProduct_of_vecMul_eq_smul ?_ τ
  rw [hS, ← mulVec_transpose, transpose_flavorBlindMatrix,
    flavorBlindMatrix_mulVec_eq_smul_of_mem_nonSingletSector _ _ _ _ hw]

/-- **The favoured-minus-unfavoured combination evolves without gluon mixing.** Let the
`n`-th `z`-moments of the fragmentation functions of the parton species into the hadron `h` solve
a moment-space system whose anomalous-dimension matrix at `N` is flavour blind. At a net valence
flavour `i` of `h`, the difference of the moments of the favoured and the unfavoured combination
is a non-singlet combination (`favoredSubUnfavoredVector_mem_nonSingletSector`), so it evolves
alone: its derivative in the log scale is the coupling `α_s / (2π)` times the quark-quark entry
`qq` times the difference itself. No integrability of the moment integrands is needed, since at
a net valence flavour each combination is a single species. Where the quark and the antiquark of
`i` are both valence constituents of `h`, or neither is, the combination is not non-singlet
(`favoredSubUnfavoredVector_mem_nonSingletSector_iff`). -/
theorem IsMomentSolution.hasDerivAt_zMoment_favored_sub_zMoment_unfavored {Hadron Flavor : Type}
    [Fintype Flavor] [DecidableEq Flavor] {S : DglapMomentSystem (Species Flavor)} {N : ℂ}
    {qq qg gq gg : ℂ} (hS : S.gamma N = flavorBlindMatrix qq qg gq gg)
    {D : Frag Hadron (Species Flavor)} {n : ℕ} {h : Hadron}
    (hD : IsMomentSolution S N fun τ s => ((zMoment D n h s (Real.exp τ) : ℝ) : ℂ))
    {valence : Hadron → Finset (Species Flavor)} {i : Flavor}
    (hi : IsNetValenceFlavor valence h i) (τ : ℝ) :
    HasDerivAt (fun τ => ((zMoment (favored valence D) n h i (Real.exp τ) -
        zMoment (unfavored valence D) n h i (Real.exp τ) : ℝ) : ℂ))
      (((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) * qq *
        ((zMoment (favored valence D) n h i (Real.exp τ) -
          zMoment (unfavored valence D) n h i (Real.exp τ) : ℝ) : ℂ)) τ := by
  have key : ∀ τ, ((zMoment (favored valence D) n h i (Real.exp τ) -
      zMoment (unfavored valence D) n h i (Real.exp τ) : ℝ) : ℂ) =
        favoredSubUnfavoredVector valence h i ⬝ᵥ
          fun s => ((zMoment D n h s (Real.exp τ) : ℝ) : ℂ) := fun τ => by
    rw [zMoment_favored_sub_zMoment_unfavored_of_isNetValenceFlavor hi, ← Complex.ofRealHom_eq_coe,
      RingHom.map_dotProduct, map_comp_favoredSubUnfavoredVector]
    simp only [Function.comp_def, Complex.ofRealHom_eq_coe]
  simp only [key]
  exact hD.hasDerivAt_dotProduct_of_mem_nonSingletSector hS
    (favoredSubUnfavoredVector_mem_nonSingletSector hi) τ

/-- **Non-singlet first moments are not conserved.** At leading order and at the momentum index,
where the quark-quark anomalous dimension is `γ_qq(2) = -(4/3) C_F`, a non-singlet combination
`w ⬝ᵥ F` of a solution has a non-vanishing derivative in the log scale wherever it, the coupling
and `C_F` are non-zero. The other three entries of the flavour-blind matrix are arbitrary, so this
holds for the spacelike and the timelike system alike. -/
theorem IsMomentSolution.deriv_dotProduct_ne_zero_of_gamma_eq_flavorBlindMatrix_two
    (c : QCD.ColorFactors) {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]
    {S : DglapMomentSystem (Species Flavor)} {N : ℂ} {qg gq gg : ℂ}
    (hS : S.gamma N = flavorBlindMatrix (gammaQQ c 2) qg gq gg) {F : ℝ → Species Flavor → ℂ}
    (hF : IsMomentSolution S N F) {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector)
    {τ : ℝ} (hc : c.cF ≠ 0) (hα : S.alphaSLogScale τ ≠ 0) (hwF : w ⬝ᵥ F τ ≠ 0) :
    deriv (fun s => w ⬝ᵥ F s) τ ≠ 0 := by
  rw [(hF.hasDerivAt_dotProduct_of_mem_nonSingletSector hS hw τ).deriv, gammaQQ_two]
  have hα' : ((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero hα (by positivity)
  have hc' : -(4 / 3 * (c.cF : ℂ)) ≠ 0 := by
    simpa using hc
  exact mul_ne_zero (mul_ne_zero hα' hc') hwF

end Evolution
end Factorization
end QFT
end EpsilonEridani
