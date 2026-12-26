/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Normed.Operator.LinearIsometryExtensions
public import EpsilonEridani.Mathematics.Topology.Algebra.Module.Equiv.AutomorphismGroup
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.Basic
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.FieldStrength
import EpsilonEridani.Mathematics.Analysis.Fourier.SchwartzExtensions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The equation-of-motion relation for the scalar quark correlator

The forward correlator with scalar Dirac structure `Γ = 1` defines the chiral-odd twist-three
distribution `e(x)`, and the vector structure `Γ = γ·n̂` the unpolarized distribution `f₁(x)`. The
Dirac equation relates them through a quark-gluon-quark matrix element:

`x M e(x) = m f₁(x) - ½ · (three-parton term)`,

where `m` is the quark mass and `M` the hadron mass. There is no other two-parton term.

The relation is proved from its form in position space. For the bilocal
`S(s) = ⟨v| ψ‾(0) 𝒲 ψ(s n) |u⟩` between states of equal momentum,

`S'(s) = -i m ⟨v| ψ‾(0) /n 𝒲 ψ(s n) |u⟩ + (i/2) G(s)`,

`G(s) = ∑ i, ∫₀ˢ dt ⟨v| ψ‾(-t n) /n /e_i 𝒲 g F^{+i}(0) 𝒲 ψ((s - t) n) |u⟩`,

with `n = L.nMinus` for a light-cone basis `L`, `/n = γ⁺`, and `e_i` an orthonormal frame of the
transverse plane. The proof writes `1 = ½ (γ⁺γ⁻ + γ⁻γ⁺)`. The Dirac equation on `ψ` gives the
derivative of the first term and the Dirac equation on `ψ‾` that of the second. The transverse
covariant derivatives they produce add up to a total transverse derivative, which vanishes for
states of equal momentum, and the variation of the straight link, which inserts the field strength
at every point of the link (`TMD.GaugeLink.hasDerivAt_parallelogramLink`).

In momentum fraction the derivative becomes multiplication by `-i x`. The relation is stated for the
correlators as tempered distributions, so no integrability of the profiles is needed beyond
integrability against Schwartz functions, and it holds at `x = 0` without dividing by `x`.

## Conventions and hypotheses

The fields, links and states are those of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the
fields are operator-valued only through their action on external states, and the link is an external
classical link with `W = P exp(-i g ∫ A)`. The Dirac equation is `SatisfiesDiracEquationAt`. The
field strength is tied to the link by `TMD.GaugeLink.HasFieldStrengthAt`, for which
`g F^{+i} = -g F(n, e_i)`, because lowering the transverse index costs a sign in the metric
`(+, -, -, -)`.

Fields and links are covariant under translations up to a unitary colour rotation `τ c`: the
field satisfies `ψ(z + c) T(c) = τ(c) ψ(z)` and the link satisfies
`𝒲[a + c, b + c] τ(c) = τ(c) 𝒲[a, b]`. With `τ = 1` this is strict translation covariance.
This restricts the external link to homogeneous backgrounds: the rotation `τ c` does not depend on
position. When the represented links and rotations commute with each other, as for `U(1)`, the link
around every parallelogram is then trivial and the three-parton term vanishes, so a nonzero term
needs a non-commuting background, such as a constant non-abelian potential.

## Main definitions

* `HigherTwist.quarkGluonQuarkLinkIntegral`: the three-parton term `G(s)`.

## Main results

* `HigherTwist.quarkGluonQuarkLinkIntegral_smul_ofLightFront_eq_sum_integral_lightConeProfile`: the
  three-parton term in terms of the light-cone profile that defines `F(x₁, x₂)`.
* `HigherTwist.hasDerivAt_quarkBilocal_gamma_inl_zero`: the relation in position space.
* `HigherTwist.smulLeftCLM_quarkCorrelator_gamma_inl_zero_apply`: **the equation-of-motion
  relation** for the scalar correlator, as an identity of tempered distributions.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*, Nucl. Phys.
  B **375** (1992) 527: the distribution `e(x)` and its decomposition by the equations of motion.
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for polarized
  deep-inelastic leptoproduction*, Nucl. Phys. B **461** (1996) 197: the relation
  `x e = x e_int + (m/M) f₁`, with `e_int` the interaction-dependent part of `e`.
* K. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the equation-of-motion relations with three-parton correlators.
* I. I. Balitsky and V. M. Braun, *Evolution equations for QCD string operators*, Nucl. Phys. B
  **311** (1989) 541: derivatives of light-ray operators.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory
open Fermion Fermion.Dirac
open LinearMap.BilinForm (LightConeBasis)
open Lorentz.Vector (minkowskiProduct basis)
open LightFront (ofLightFront)
open scoped Lorentz.Vector InnerProductSpace ComplexConjugate SchwartzMap

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]

variable (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)

/-- The quark bilocal as a function of the values `χ`, `φ` of the two fields: the bilocal of the
identity field, whose states are the spinors themselves. -/
private def pairing (X : Module.End ℂ Dirac) (M : Module.End ℂ C) (χ φ : QuarkSpinor C) : ℂ :=
  GPD.quarkBilocalOfOperator (Flavor := Unit) (H := QuarkSpinor C) (fun _ _ => LinearMap.id) X () M
    0 0 χ φ

private theorem pairing_eq_sum (X : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (χ φ : QuarkSpinor C) :
    pairing X M χ φ = ∑ k, ⟪χ (chiralBasis.coord k), M (φ (chiralBasis.coord k ∘ₗ X))⟫_ℂ := by
  simp [pairing, GPD.quarkBilocalOfOperator_def]

private theorem pairing_neg_spin (X : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (χ φ : QuarkSpinor C) : pairing (-X) M χ φ = -pairing X M χ φ := by
  rw [← neg_one_smul ℂ X, pairing, GPD.quarkBilocalOfOperator_smul_spin, neg_one_mul, pairing]

private theorem quarkBilocal_eq_pairing (X : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    GPD.quarkBilocal W ρ ψ X f a b v u =
      pairing X (ρ (W a b)).toLinearEquiv.toLinearMap (ψ f a v) (ψ f b u) := by
  simp [pairing_eq_sum, GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def,
    GPD.quarkBilocalOfOperator_def]

private theorem conj_pairing (X : Module.End ℂ Dirac) (g : G) (χ φ : QuarkSpinor C) :
    conj (pairing X (ρ g).toLinearEquiv.toLinearMap χ φ) =
      pairing (chiralAdjoint X) (ρ g⁻¹).toLinearEquiv.toLinearMap φ χ := by
  have h := GPD.quarkBilocalOfLink_swap (Flavor := Unit) (H := QuarkSpinor C) ρ
    (fun _ _ => LinearMap.id) X () g 0 0 χ φ
  simpa only [pairing, GPD.quarkBilocalOfLink_def] using h.symm

/-- The derivative of the bilocal along the link direction is the covariant derivative of the
field. -/
private theorem hasDerivAt_pairing_ket {a b n : Lorentz.Vector}
    (hab : ∀ r : ℝ, W a b * W b (b + r • n) = W a (b + r • n)) {φ : Lorentz.Vector → QuarkSpinor C}
    {D : QuarkSpinor C}
    (hD : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W b (b + r • n)) (φ (b + r • n) ℓ)) (D ℓ) 0)
    (X : Module.End ℂ Dirac) (χ : QuarkSpinor C) :
    HasDerivAt (fun r : ℝ => pairing X (ρ (W a (b + r • n))).toLinearEquiv.toLinearMap χ
      (φ (b + r • n))) (pairing X (ρ (W a b)).toLinearEquiv.toLinearMap χ D) 0 := by
  simp only [pairing_eq_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (((innerSL ℂ (χ (chiralBasis.coord k))) ∘L
    (continuousLinearMapOfClassMonoidHom (ρ (W a b)))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD (chiralBasis.coord k ∘ₗ X))
  simpa [Function.comp_def, ← hab, map_mul] using h

/-- If displacing both fields and the link between them along `e` leaves the pairing unchanged, the
covariant derivatives of the two fields along `e` add up to minus the variation `R` of the link. -/
private theorem pairing_add_pairing_eq_neg {a w e : Lorentz.Vector}
    {χ φ : Lorentz.Vector → QuarkSpinor C} {Dχ Dφ : QuarkSpinor C} {R : C →L[ℂ] C}
    (hχ : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W a (a + r • e)) (χ (a + r • e) ℓ)) (Dχ ℓ) 0)
    (hφ : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W (a + w) (a + w + r • e)) (φ (a + w + r • e) ℓ))
      (Dφ ℓ) 0)
    (hR : HasDerivAt (fun r : ℝ => ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      (W.parallelogramLink a w (r • e))) R 0) (X : Module.End ℂ Dirac)
    (hc : ∀ r : ℝ, pairing X (ρ (W (a + r • e) (a + w + r • e))).toLinearEquiv.toLinearMap
      (χ (a + r • e)) (φ (a + w + r • e)) =
        pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap (χ a) (φ (a + w))) :
    pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap (χ a) Dφ +
      pairing X (ρ (W a (a + w))).toLinearEquiv.toLinearMap Dχ (φ (a + w)) =
      -pairing X (R.toLinearMap ∘ₗ (ρ (W a (a + w))).toLinearEquiv.toLinearMap) (χ a)
        (φ (a + w)) := by
  have hd : HasDerivAt (fun r : ℝ => pairing X
      (ρ (W (a + r • e) (a + w + r • e))).toLinearEquiv.toLinearMap
      (χ (a + r • e)) (φ (a + w + r • e)))
      (∑ k, (⟪χ a (chiralBasis.coord k), (R (ρ (W a (a + w)) (φ (a + w) (chiralBasis.coord k ∘ₗ X)))
          + ρ (W a (a + w)) (Dφ (chiralBasis.coord k ∘ₗ X)))⟫_ℂ +
        ⟪Dχ (chiralBasis.coord k), ρ (W a (a + w)) (φ (a + w) (chiralBasis.coord k ∘ₗ X))⟫_ℂ))
      0 := by
    simp only [pairing_eq_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h₁ := ((continuousLinearMapOfClassMonoidHom (R := ℂ)
      (ρ (W a (a + w)))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hφ (chiralBasis.coord k ∘ₗ X))
    have hR' := (ContinuousLinearMap.restrictScalarsL ℂ C C ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hR
    have h₂ := (hχ (chiralBasis.coord k)).inner ℂ (hR'.clm_apply h₁)
    convert h₂ using 1
    · funext r
      simp only [W.apply_add_add_eq_inv_mul_parallelogramLink_mul a w, map_mul, map_inv]
      simp [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.inner_map_eq_flip]
    · simp
  have h0 := hd.unique (by simpa only [hc] using hasDerivAt_const (0 : ℝ) _)
  simp only [pairing_eq_sum, inner_add_right, Finset.sum_add_distrib] at h0 ⊢
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe]
  linear_combination h0

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-- The Dirac equation contracted with `γ⁺`: for the insertion `γ⁺γ⁻`, the covariant derivative
along `n = L.nMinus` is a mass term plus the transverse covariant derivatives. -/
private theorem exists_deriv_of_dirac {e : Fin 2 → Lorentz.Vector} (he : ∀ i, e i ∈ L.transverse)
    (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
    {m : ℝ} {φ : Lorentz.Vector → QuarkSpinor C} {x : Lorentz.Vector}
    (h : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m φ x) :
    ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
      (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (φ (x + s • v) ℓ)) (D v ℓ) 0) ∧
      ∀ (M : Module.End ℂ C) (χ : QuarkSpinor C),
        pairing (vectorSpinInsertion L.nMinus * gammaMatrix L.nPlus) M χ (D L.nMinus) =
          -(Complex.I * m) * pairing (vectorSpinInsertion L.nMinus) M χ (φ x) +
          ∑ i, pairing (vectorSpinInsertion L.nMinus * gammaMatrix (e i)) M χ (D (e i)) := by
  obtain ⟨D, hD, hE⟩ := (satisfiesDiracEquationAt_iff_lightCone L).1 h
  refine ⟨D, fun v ℓ => by simpa using hD v ℓ, fun M χ => ?_⟩
  have key (ℓ : Module.Dual ℂ Dirac) :
      D L.nMinus (ℓ ∘ₗ (vectorSpinInsertion L.nMinus * gammaMatrix L.nPlus)) =
        (-(Complex.I * m)) • φ x (ℓ ∘ₗ vectorSpinInsertion L.nMinus) +
          ∑ i, D (e i) (ℓ ∘ₗ (vectorSpinInsertion L.nMinus * gammaMatrix (e i))) := by
    let ℓ' := ℓ ∘ₗ vectorSpinInsertion L.nMinus
    have hs := sum_minkowskiMatrix_smul_transverseProj_eq_neg_sum L (QuarkSpinor.slashBilin D ℓ')
      (by simp) he hee
    simp only [QuarkSpinor.slashBilin_apply] at hs
    have h0 : ℓ' ∘ₗ gammaMatrix L.nMinus = 0 := by
      simp only [ℓ', vectorSpinInsertion_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
        mul_assoc, L.gammaMatrix_nMinus_mul_self_eq_zero, mul_zero, LinearMap.comp_zero]
    have hE' := hE ℓ'
    simp only [h0, map_zero, add_zero, map_smul, LinearMap.smul_apply] at hE'
    simp only [hs] at hE'
    simp only [ℓ', LinearMap.comp_assoc, ← Module.End.mul_eq_comp] at hE'
    have hI := congrArg (fun z => (-Complex.I) • z) hE'
    simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hI
    rw [← hI]
    abel
  simp only [pairing_eq_sum, key, map_add, map_smul, map_sum, inner_add_right, inner_smul_right,
    inner_sum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The three-parton term of the equation of motion for the scalar bilocal,
`∑ i, ∫₀ˢ dt ⟨v| ψ‾(-t n) /n /e_i 𝒲 g F^{+i}(0) 𝒲 ψ((s - t) n) |u⟩`: the field strength inserted at
every point of the link of length `s` along `n`, contracted with the frame `e`. Each term is
translated so that the field strength sits at the origin. -/
def quarkGluonQuarkLinkIntegral (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (e : Fin 2 → Lorentz.Vector) (v u : H) (s : ℝ) : ℂ :=
  ∑ i, ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ
    (vectorSpinInsertion n * gammaMatrix (e i)) F f .straight .straight n 0
      (-t • n) 0 ((s - t) • n) i v u

theorem quarkGluonQuarkLinkIntegral_def (F : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (e : Fin 2 → Lorentz.Vector) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u s =
      ∑ i, ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ
        (vectorSpinInsertion n * gammaMatrix (e i)) F f .straight .straight n 0
          (-t • n) 0 ((s - t) • n) i v u := (rfl)

/-- The three-parton term vanishes for a link of length zero. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_zero (F : Lorentz.Vector → Fin 2 → Module.End ℂ C)
    (n : Lorentz.Vector) (e : Fin 2 → Lorentz.Vector) (v u : H) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u 0 = 0 := by
  simp [quarkGluonQuarkLinkIntegral_def]

/-- Rescaling the field strength rescales the three-parton term. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_smul_fieldStrength (z : ℂ)
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (e : Fin 2 → Lorentz.Vector) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f (z • F) n e v u s =
      z * quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_smul_fieldStrength,
    intervalIntegral.integral_const_mul, Finset.mul_sum]

/-- The three-parton term is additive in the field strength when both integrands are integrable
along the link. -/
theorem quarkGluonQuarkLinkIntegral_add_fieldStrength
    {F F' : Lorentz.Vector → Fin 2 → Module.End ℂ C} {n : Lorentz.Vector}
    {e : Fin 2 → Lorentz.Vector} {v u : H} {s : ℝ}
    (hF : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ
      (vectorSpinInsertion n * gammaMatrix (e i)) F f .straight .straight n 0
        (-t • n) 0 ((s - t) • n) i v u) volume 0 s)
    (hF' : ∀ i, IntervalIntegrable (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ
      (vectorSpinInsertion n * gammaMatrix (e i)) F' f .straight .straight n 0
        (-t • n) 0 ((s - t) • n) i v u) volume 0 s) :
    quarkGluonQuarkLinkIntegral W ρ ψ f (F + F') n e v u s =
      quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u s +
        quarkGluonQuarkLinkIntegral W ρ ψ f F' n e v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_add_fieldStrength,
    intervalIntegral.integral_add (hF _) (hF' _), Finset.sum_add_distrib]

/-- **Hermiticity of the three-parton term.** For a frame orthogonal to `n`, complex conjugation
exchanges the states, reverses the link and replaces the field strength at the origin by its
adjoint. -/
theorem quarkGluonQuarkLinkIntegral_swap {F F' : Lorentz.Vector → Fin 2 → Module.End ℂ C}
    (hF : ∀ i x y, ⟪F' 0 i x, y⟫_ℂ = ⟪x, F 0 i y⟫_ℂ) {n : Lorentz.Vector}
    {e : Fin 2 → Lorentz.Vector} (hne : ∀ i, ⟪e i, n⟫ₘ = 0) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F' n e u v (-s) =
      conj (quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u s) := by
  simp only [quarkGluonQuarkLinkIntegral_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap (t : ℝ) : conj (quarkGluonQuarkTrilocal W ρ ψ (vectorSpinInsertion n *
      gammaMatrix (e i)) F f .straight .straight n 0 (-t • n) 0 ((s - t) • n) i v u) =
      -quarkGluonQuarkTrilocal W ρ ψ (vectorSpinInsertion n * gammaMatrix (e i)) F' f
        .straight .straight n 0 (-(t - s) • n) 0 ((-s - (t - s)) • n) i u v := by
    rw [← quarkGluonQuarkTrilocal_swap W ρ ψ _ F f .straight .straight (hF i),
      chiralAdjoint_vectorSpinInsertion_mul_gammaMatrix,
      vectorSpinInsertion_mul_gammaMatrix_eq_neg_of_minkowskiProduct_eq_zero (hne i),
      ← neg_one_smul ℂ, quarkGluonQuarkTrilocal_smul_spin, neg_one_mul]
    congr 3 <;> module
  rw [← intervalIntegral.intervalIntegral_conj]
  simp only [hswap]
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => quarkGluonQuarkTrilocal W ρ ψ
      (vectorSpinInsertion n * gammaMatrix (e i)) F' f .straight .straight n 0 (-t • n) 0
        ((-s - t) • n) i u v), sub_self, zero_sub]

/-- Gauge invariance of the three-parton term. -/
@[simp]
theorem quarkGluonQuarkLinkIntegral_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (n : Lorentz.Vector)
    (e : Fin 2 → Lorentz.Vector) (v u : H) (s : ℝ) :
    quarkGluonQuarkLinkIntegral (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z)) f
      (fun z i => (ρ (Ω z)).toLinearEquiv.toLinearMap ∘ₗ F z i ∘ₗ
        (ρ (Ω z)).toLinearEquiv.symm.toLinearMap) n e v u s =
      quarkGluonQuarkLinkIntegral W ρ ψ f F n e v u s := by
  simp only [quarkGluonQuarkLinkIntegral_def, quarkGluonQuarkTrilocal_gaugeLink_smul]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (v u : MomentumEigenstate T p) {τ : Lorentz.Vector → C ≃ₗᵢ[ℂ] C} {W ρ ψ f}

/-- Along any rescaling `c n₀` of the light-front direction `n₀ = ofLightFront 0 1 0`, the
three-parton term integrates the light-cone profile whose Fourier transform is the
quark-gluon-quark correlator `F(x₁, x₂)`. The normalized direction `n̂` with `P · n̂ = 1` is such a
rescaling when it is proportional to `n₀`. -/
theorem quarkGluonQuarkLinkIntegral_smul_ofLightFront_eq_sum_integral_lightConeProfile
    (F : Lorentz.Vector → Fin 2 → Module.End ℂ C) (e : Fin 2 → Lorentz.Vector) (c s : ℝ) :
    quarkGluonQuarkLinkIntegral W ρ ψ f F (c • ofLightFront 0 1 0) e v.val u.val s =
      ∑ i, ∫ t in (0 : ℝ)..c * s, quarkGluonQuarkLightConeProfile W ρ ψ
        (vectorSpinInsertion (ofLightFront 0 1 0) * gammaMatrix (e i)) F f i v u
          (-t, c * s - t) := by
  rw [quarkGluonQuarkLinkIntegral_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := s)
    (fun t => quarkGluonQuarkLightConeProfile W ρ ψ
      (vectorSpinInsertion (ofLightFront 0 1 0) * gammaMatrix (e i)) F f i v u (-t, c * s - t)) c
  rw [mul_zero] at h
  rw [← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e₁ : -t • c • ofLightFront 0 1 0 = -(c * t) • ofLightFront 0 1 0 := by module
  have e₂ : (s - t) • c • ofLightFront 0 1 0 = (c * s - c * t) • ofLightFront 0 1 0 := by module
  simp only [quarkGluonQuarkLightConeProfile_def, quarkGluonQuarkTrilocal_straight, e₁, e₂,
    vectorSpinInsertion_smul, smul_mul_assoc, GPD.quarkBilocalOfOperator_smul_spin,
    Complex.real_smul]

/-- For a translation-covariant link, moving a field strength `A` inserted at the origin of the link
from `-t n` to `(s - t) n` by `t n` inserts the rotated field strength at `t n` in the link from `0`
to `s n`. -/
private theorem insertion_apply_of_covariant {n : Lorentz.Vector}
    (hW : ∀ c a b, ρ (W (a + c) (b + c)) = τ c * ρ (W a b) * (τ c)⁻¹) (A : C →L[ℂ] C)
    (s t : ℝ) (x : C) :
    ρ (W 0 (t • n)) (τ (t • n) (A ((τ (t • n))⁻¹
        (ρ (W (t • n) 0) (ρ (W 0 (s • n)) (τ (t • n) x)))))) =
      τ (t • n) (ρ (W (-t • n) 0) (A (ρ (W 0 ((s - t) • n)) x))) := by
  have h₁ : ρ (W 0 (t • n)) * τ (t • n) = τ (t • n) * ρ (W (-t • n) 0) := by
    have := hW (t • n) (-t • n) 0
    rw [neg_smul, neg_add_cancel, zero_add] at this
    rw [this, neg_smul, inv_mul_cancel_right]
  have h₂ : (τ (t • n))⁻¹ * (ρ (W (t • n) 0) * (ρ (W 0 (s • n)) * τ (t • n))) =
      ρ (W 0 ((s - t) • n)) := by
    have h := hW (t • n) 0 ((s - t) • n)
    have hl : W (t • n) 0 * W 0 (s • n) = W (t • n) (s • n) := by
      simpa [W.apply_swap_eq_inv 0 (t • n)] using (W.apply_add_smul_add_smul 0 n t s).symm
    have es : (s - t) • n + t • n = s • n := by module
    rw [zero_add, es] at h
    rw [← mul_assoc (ρ _), ← map_mul, hl, h, inv_mul_cancel_right, inv_mul_cancel_left]
  have h₂' := LinearIsometryEquiv.congr_fun h₂ x
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at h₂'
  rw [h₂']
  exact LinearIsometryEquiv.congr_fun h₁ _

/-- The variation of the link between two states of equal momentum is the quark-gluon-quark
trilocal integrated over the position of the field strength. -/
private theorem exists_hasDerivAt_parallelogramLink_pairing_eq [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2}
    (X : Module.End ℂ Dirac)
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0) (s : ℝ) :
    ∃ R : C →L[ℂ] C,
      HasDerivAt (fun r : ℝ => ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
        (W.parallelogramLink 0 (s • n) (r • e))) R 0 ∧
      pairing X (R.toLinearMap ∘ₗ (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap) (ψ f 0 v.val)
        (ψ f (s • n) u.val) = -(Complex.I * ∫ t in (0 : ℝ)..s,
          quarkGluonQuarkTrilocal W ρ ψ X (fun z i => (F z i).toLinearMap) f .straight .straight n 0
            (-t • n) 0 ((s - t) • n) i v.val u.val) := by
  let J : (C ≃ₗᵢ[ℂ] C) →* (C →L[ℂ] C) := continuousLinearMapOfClassMonoidHom
  have hJ (g : C ≃ₗᵢ[ℂ] C) : J g = (g : C →L[ℂ] C) := by
    ext
    simp [J]
  have hW' (c a b : Lorentz.Vector) : ρ (W (a + c) (b + c)) = τ c * ρ (W a b) * (τ c)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact LinearIsometryEquiv.ext (hW c a b)
  let E (t : ℝ) : C →L[ℂ] C := J (τ (t • n)) * -F 0 i * J (τ (t • n))⁻¹
  have hE (t : ℝ) : W.HasFieldStrengthAt (J.comp ρ) n e (E t) (0 + t • n) := by
    simpa only [← map_inv, J.coe_toHomUnits] using hF.translate (J.toHomUnits (τ (t • n)))
      fun a b => by simp only [J, MonoidHom.comp_apply, hW', map_mul, ← map_inv,
        MonoidHom.coe_toHomUnits]
  have hb (t : ℝ) : ‖(J.comp ρ) (W 0 (0 + t • n)) * E t * (J.comp ρ) (W (0 + t • n) 0)‖ ≤
      ‖F 0 i‖ := by
    simp only [E, MonoidHom.comp_apply, hJ,
      ContinuousLinearMap.opNorm_mul_linearIsometryEquiv,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_mul, norm_neg, le_refl]
  have hi := TMD.GaugeLink.intervalIntegrable_mul_mul_of_hasFieldStrengthAt (s := s)
    (fun t _ => hE t) fun t _ => hb t
  refine ⟨_, TMD.GaugeLink.hasDerivAt_parallelogramLink (fun t _ => hE t) hi, ?_⟩
  let Λ : (C →L[ℂ] C) →L[ℂ] ℂ := ∑ k, (innerSL ℂ (ψ f 0 v.val (chiralBasis.coord k))) ∘L
    ContinuousLinearMap.apply ℂ C
      (ρ (W 0 (s • n)) (ψ f (s • n) u.val (chiralBasis.coord k ∘ₗ X)))
  have hΛ (R : C →L[ℂ] C) : pairing X
      (R.toLinearMap ∘ₗ (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap) (ψ f 0 v.val)
        (ψ f (s • n) u.val) = Λ R := by
    simp [pairing_eq_sum, Λ, sum_apply]
  rw [hΛ, map_smul, ← Λ.intervalIntegral_comp_comm hi, smul_eq_mul, ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  -- Translate the trilocal by `t n`, which moves the field strength from the origin to `t n`.
  have ht := GPD.quarkBilocalOfOperator_add_add ψ X f v u (τ (t • n)).toLinearIsometry
    (M := (ρ (W (-t • n) 0)).toLinearEquiv.toLinearMap ∘ₗ (F 0 i).toLinearMap ∘ₗ
      (ρ (W 0 ((s - t) • n))).toLinearEquiv.toLinearMap)
    (M' := -((((J.comp ρ) (W 0 (0 + t • n)) * E t * (J.comp ρ) (W (0 + t • n) 0)).toLinearMap) ∘ₗ
      (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap)) (-t • n) ((s - t) • n) (t • n)
    (fun x => by simpa [E, J] using insertion_apply_of_covariant hW' (F 0 i) s t x)
    (hψ _ _ _) (hψ _ _ _)
  have ea : -t • n + t • n = 0 := by module
  have eb : (s - t) • n + t • n = s • n := by module
  rw [ea, eb] at ht
  simp only [quarkGluonQuarkTrilocal_straight, ← ht, ← hΛ]
  simp [pairing_eq_sum, GPD.quarkBilocalOfOperator_def]

/-- For covariant fields and links the Dirac equation on a momentum eigenstate holds at every point
once it holds at the origin. -/
private theorem satisfiesDiracEquationAt_of_zero {m : ℝ}
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (h : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z u.val) 0) (c : Lorentz.Vector) :
    SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z u.val) c := by
  rw [← zero_add c]
  refine h.translate ((Complex.exp (↑⟪p, c⟫ₘ * Complex.I))⁻¹ •
    continuousLinearMapOfClassMonoidHom (R := ℂ) (τ c)) (fun z ℓ => ?_) fun a b y => ?_
  · have hz := hψ c z u.val ℓ
    rw [u.property c, map_smul, LinearMap.smul_apply] at hz
    simp [← hz, smul_smul]
  · simp [hW]

/-- The derivative of the bilocal along the link direction, taken on the bra field after a
translation. -/
private theorem hasDerivAt_quarkBilocal_of_bra {n : Lorentz.Vector} {D : QuarkSpinor C}
    (X : Module.End ℂ Dirac)
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hD : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W 0 (0 + r • n)) (ψ f (0 + r • n) v.val ℓ)) (D ℓ) 0)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => GPD.quarkBilocal W ρ ψ X f 0 (s • n + r • n) v.val u.val)
      (-conj (pairing (chiralAdjoint X) (ρ (W (s • n) 0)).toLinearEquiv.toLinearMap
        (ψ f (s • n) u.val) D)) 0 := by
  have h : HasDerivAt (fun r : ℝ => GPD.quarkBilocal W ρ ψ (chiralAdjoint X) f (s • n) (0 + r • n)
      u.val v.val) (pairing (chiralAdjoint X) (ρ (W (s • n) 0)).toLinearEquiv.toLinearMap
        (ψ f (s • n) u.val) D) 0 := by
    simp only [quarkBilocal_eq_pairing]
    refine hasDerivAt_pairing_ket W ρ (φ := fun z => ψ f z v.val) (fun r => ?_) hD
      (chiralAdjoint X) (ψ f (s • n) u.val)
    have h := W.apply_add_smul_add_smul 0 n s r
    simp only [zero_add] at h ⊢
    rw [h, W.apply_swap_eq_inv 0 (s • n)]
  have h' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.scomp (0 : ℝ) (by simpa only [neg_zero] using h) (hasDerivAt_neg (0 : ℝ)))
  refine (h'.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun r => ?_)
  have ht := GPD.quarkBilocal_add_add W ρ ψ X f v u (τ (r • n)).toLinearIsometry (0 + -r • n)
    (s • n) (r • n) (hW _ _ _) (hψ _ _ _) (hψ _ _ _)
  have e₀ : (0 : Lorentz.Vector) + -r • n + r • n = 0 := by module
  rw [e₀] at ht
  refine ht.trans ?_
  simpa using GPD.quarkBilocal_swap W ρ ψ (chiralAdjoint X) f (s • n) (0 + -r • n) u.val v.val

/-- The covariant derivatives of the two fields along a direction `e` combine into a total
derivative, which vanishes between states of equal momentum, and the variation of the link. -/
private theorem pairing_add_pairing_eq_I_mul_integral [CompleteSpace C]
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {n e : Lorentz.Vector} {i : Fin 2} {s : ℝ}
    {Dv Du : QuarkSpinor C} (X : Module.End ℂ Dirac)
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) n e
      (-F 0 i) 0)
    (hDv : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W 0 (0 + r • e)) (ψ f (0 + r • e) v.val ℓ)) (Dv ℓ) 0)
    (hDu : ∀ ℓ, HasDerivAt (fun r : ℝ => ρ (W (s • n) (s • n + r • e))
      (ψ f (s • n + r • e) u.val ℓ)) (Du ℓ) 0) :
    pairing X (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap (ψ f 0 v.val) Du +
      pairing X (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap Dv (ψ f (s • n) u.val) =
      Complex.I * ∫ t in (0 : ℝ)..s, quarkGluonQuarkTrilocal W ρ ψ X
        (fun z i => (F z i).toLinearMap) f .straight .straight n 0 (-t • n) 0 ((s - t) • n) i
          v.val u.val := by
  obtain ⟨R, hR, hRe⟩ := exists_hasDerivAt_parallelogramLink_pairing_eq v u X hψ hW hF s
  have h := pairing_add_pairing_eq_neg W ρ (a := 0) (w := s • n) (e := e)
    (χ := fun z => ψ f z v.val) (φ := fun z => ψ f z u.val) hDv
    (by simpa only [zero_add] using hDu) hR X (fun r => by
      simp only [← quarkBilocal_eq_pairing]
      exact GPD.quarkBilocal_add_add W ρ ψ X f v u (τ (r • e)).toLinearIsometry _ _ _ (hW _ _ _)
        (hψ _ _ _) (hψ _ _ _))
  simp only [zero_add] at h
  exact h.trans (by rw [hRe, neg_neg])

variable {L}

/-- **The equation of motion of the scalar bilocal in position space.** Between states of equal
momentum, the derivative of `⟨v| ψ‾(0) 𝒲 ψ(s n) |u⟩` along the link is `-i m` times the vector
bilocal plus `i/2` times the three-parton term. The field and the link are translation covariant up
to a unitary colour rotation `τ`, the field satisfies the Dirac equation at the origin on both
states, `F 0 i` is the field strength `g F^{+i}` of the link at the origin, and `e` is an
orthonormal frame of the transverse plane. -/
theorem hasDerivAt_quarkBilocal_gamma_inl_zero [CompleteSpace C] {m : ℝ}
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {e : Fin 2 → Lorentz.Vector}
    (he : ∀ i, e i ∈ L.transverse) (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : ∀ i, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      L.nMinus (e i) (-F 0 i) 0)
    (hv : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z v.val) 0)
    (hu : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z u.val) 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ => GPD.quarkBilocal W ρ ψ (gamma (Sum.inl 0)) f 0 (s • L.nMinus)
      v.val u.val)
      (-(Complex.I * m) * GPD.quarkBilocal W ρ ψ (vectorSpinInsertion L.nMinus) f 0
          (s • L.nMinus) v.val u.val +
        Complex.I / 2 * quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap)
          L.nMinus e v.val u.val s) s := by
  set n := L.nMinus with hn
  obtain ⟨Du, hDu, hEu⟩ := exists_deriv_of_dirac W ρ L he hee
    (satisfiesDiracEquationAt_of_zero u hψ hW hu (s • n))
  obtain ⟨Dv, hDv, hEv⟩ := exists_deriv_of_dirac W ρ L he hee hv
  -- The derivative on the ket field, for `Γ = γ⁺γ⁻`.
  have h₁ : HasDerivAt (fun r : ℝ => GPD.quarkBilocal W ρ ψ
      (vectorSpinInsertion n * gammaMatrix L.nPlus) f 0 (s • n + r • n) v.val u.val)
      (pairing (vectorSpinInsertion n * gammaMatrix L.nPlus)
        (ρ (W 0 (s • n))).toLinearEquiv.toLinearMap (ψ f 0 v.val) (Du n)) 0 := by
    simp only [quarkBilocal_eq_pairing]
    refine hasDerivAt_pairing_ket W ρ (φ := fun z => ψ f z u.val) (fun r => ?_) (hDu n)
      (vectorSpinInsertion n * gammaMatrix L.nPlus) (ψ f 0 v.val)
    have h := W.apply_add_smul_add_smul 0 n s (s + r)
    simp only [zero_add, add_smul] at h
    rw [h, mul_inv_cancel_left]
  -- The derivative on the bra field, for `Γ = γ⁻γ⁺`.
  have h₂ := hasDerivAt_quarkBilocal_of_bra v u (vectorSpinInsertion L.nPlus * gammaMatrix n) hψ hW
    (hDv n) s
  rw [chiralAdjoint_vectorSpinInsertion_mul_gammaMatrix] at h₂
  have hanti (i : Fin 2) : vectorSpinInsertion (e i) * gammaMatrix n =
      -(vectorSpinInsertion n * gammaMatrix (e i)) :=
    vectorSpinInsertion_mul_gammaMatrix_eq_neg_of_minkowskiProduct_eq_zero (by
      rw [Lorentz.Vector.minkowskiProduct_symm, hn]
      simp [(L.mem_transverse_iff.1 (he i)).1])
  have hT (i : Fin 2) := pairing_add_pairing_eq_I_mul_integral v u
    (vectorSpinInsertion n * gammaMatrix (e i)) hψ hW (hF i) (hDv (e i)) (hDu (e i))
  have hd := (((h₁.fun_add h₂).const_mul (2 : ℂ)⁻¹).congr_deriv
    (g' := -(Complex.I * m) * GPD.quarkBilocal W ρ ψ (vectorSpinInsertion n) f 0 (s • n)
        v.val u.val + Complex.I / 2 * quarkGluonQuarkLinkIntegral W ρ ψ f
          (fun z i => (F z i).toLinearMap) n e v.val u.val s) (by
      rw [hEu, hEv, map_add, map_mul, map_sum]
      simp only [conj_pairing, chiralAdjoint_vectorSpinInsertion_mul_gammaMatrix,
        chiralAdjoint_vectorSpinInsertion, ← W.apply_swap_eq_inv (s • n) 0, hanti,
        pairing_neg_spin, quarkBilocal_eq_pairing, quarkGluonQuarkLinkIntegral_def,
        Fin.sum_univ_two, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, ← hn]
      linear_combination (2 : ℂ)⁻¹ * hT 0 + (2 : ℂ)⁻¹ * hT 1))
  have hd' := HasDerivAt.comp_sub_const s s (by simpa only [sub_self] using hd)
  refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  have er : s • n + (r - s) • n = r • n := by module
  simp only [er]
  conv_lhs => rw [L.gamma_inl_zero_eq_inv_two_smul_vectorSpinInsertion_mul_gammaMatrix_add]
  rw [GPD.quarkBilocal_smul_spin, GPD.quarkBilocal_add_spin]

/-- **The equation-of-motion relation for the scalar correlator**, `x M e(x) = m f₁(x) - ½ 𝒢(x)`,
as an identity of tempered distributions in the momentum fraction. In the forward limit the
scalar correlator times `x` is the quark mass times the vector correlator, minus half the Fourier
transform `𝒢`, with measure `ds/(4π)`, of the three-parton term `quarkGluonQuarkLinkIntegral`. The
field and the link are translation covariant up to a unitary colour rotation `τ`, the field
satisfies the Dirac equation at the origin on both states, `F 0 i` is the field strength `g F^{+i}`
of the link at the origin, and `e` is an orthonormal frame of the transverse plane. The scalar and
vector profiles have representatives `DS` and `DV`, and the three-parton term is integrable against
Schwartz functions. -/
theorem smulLeftCLM_quarkCorrelator_gamma_inl_zero_apply [CompleteSpace C] {M m : ℝ}
    (K : GPD.OffForwardKinematics 3 M) (hK : K.pPrime = K.p)
    (hL : L.nMinus = K.normalizedLightConeDirection)
    (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)
    {F : Lorentz.Vector → Fin 2 → C →L[ℂ] C} {e : Fin 2 → Lorentz.Vector}
    (he : ∀ i, e i ∈ L.transverse) (hee : ∀ i j, ⟪e i, e j⟫ₘ = if i = j then -1 else 0)
    (hψ : ∀ c z w ℓ, ψ f (z + c) (T (Multiplicative.ofAdd c) w) ℓ = τ c (ψ f z w ℓ))
    (hW : ∀ c a b x, ρ (W (a + c) (b + c)) (τ c x) = τ c (ρ (W a b) x))
    (hF : ∀ i, W.HasFieldStrengthAt ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ)
      L.nMinus (e i) (-F 0 i) 0)
    (hv : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z v.val) 0)
    (hu : SatisfiesDiracEquationAt W ((continuousLinearMapOfClassMonoidHom (R := ℂ)).comp ρ) m
      (fun z => ψ f z u.val) 0)
    {DS DV : 𝓢'(ℝ, ℂ)}
    (hS : GPD.RepresentsQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u DS)
    (hV : GPD.RepresentsQuarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u DV)
    (hG : ∀ φ : 𝓢(ℝ, ℂ), Integrable fun s => φ s * quarkGluonQuarkLinkIntegral W ρ ψ f
      (fun z i => (F z i).toLinearMap) L.nMinus e v.val u.val s) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
        (GPD.quarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K v u DS hS) φ =
      m * GPD.quarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u
          DV hV φ -
        (8 * (Real.pi : ℂ))⁻¹ * ∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap) L.nMinus e
            v.val u.val s := by
  set Gl := quarkGluonQuarkLinkIntegral W ρ ψ f (fun z i => (F z i).toLinearMap) L.nMinus e
    v.val u.val
  have hprof (X : Module.End ℂ Dirac) (s : ℝ) : GPD.quarkLightConeProfile W ρ ψ X f K v u s =
      GPD.quarkBilocal W ρ ψ X f 0 (s • L.nMinus) v.val u.val := by
    rw [hL]
    exact GPD.quarkLightConeProfile_eq_quarkBilocal_of_pPrime_eq W ρ ψ X f K v u hK
      (fun c => (τ c).toLinearIsometry) hψ hW s
  have hSi := fun φ => ((GPD.representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hS φ).1
  have hVi := fun φ => ((GPD.representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hV φ).1
  have hd (s : ℝ) : HasDerivAt (GPD.quarkLightConeProfile W ρ ψ (gamma (Sum.inl 0)) f K v u)
      (-(Complex.I * m) * GPD.quarkLightConeProfile W ρ ψ
        (vectorSpinInsertion K.normalizedLightConeDirection) f K v u s +
          Complex.I / 2 * Gl s) s := by
    rw [funext (hprof _), hprof, ← hL]
    simpa only [MomentumEigenstate.val_cast] using
      hasDerivAt_quarkBilocal_gamma_inl_zero (v.cast hK) u he hee hψ hW hF
        (by simpa only [MomentumEigenstate.val_cast] using hv) hu s
  obtain ⟨g, hg⟩ := φ.exists_forall_integral_exp_mul_eq
  rw [TemperedDistribution.smulLeftCLM_apply_apply, GPD.quarkCorrelator_apply,
    GPD.quarkCorrelator_apply,
    φ.integral_integral_exp_mul_smulLeftCLM_mul_eq_mul_deriv hd hSi fun φ => by
      convert ((hVi φ).const_mul (-(Complex.I * m))).add ((hG φ).const_mul (Complex.I / 2)) using 2
      simp only [Pi.add_apply]
      ring]
  simp only [hg]
  have hs (s : ℝ) : g s * (-(Complex.I * m) * GPD.quarkLightConeProfile W ρ ψ
        (vectorSpinInsertion K.normalizedLightConeDirection) f K v u s + Complex.I / 2 * Gl s) =
      -(Complex.I * m) * (g s * GPD.quarkLightConeProfile W ρ ψ
        (vectorSpinInsertion K.normalizedLightConeDirection) f K v u s) +
          Complex.I / 2 * (g s * Gl s) := by ring
  simp only [hs]
  rw [integral_add ((hVi g).const_mul _) ((hG g).const_mul _), integral_const_mul,
    integral_const_mul]
  have h8 : (8 * (Real.pi : ℂ))⁻¹ = (4 * (Real.pi : ℂ))⁻¹ * 2⁻¹ := by
    rw [← mul_inv]
    ring
  rw [h8]
  linear_combination (-(4 * (Real.pi : ℂ))⁻¹ * m * ∫ s, g s * GPD.quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u s) * Complex.I_mul_I +
    ((4 * (Real.pi : ℂ))⁻¹ * 2⁻¹ * ∫ s, g s * Gl s) * Complex.I_mul_I

end EpsilonEridani.Particles.Parton.HigherTwist
