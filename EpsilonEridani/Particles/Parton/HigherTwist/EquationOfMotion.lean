/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import EpsilonEridani.Particles.Parton.GPD.LocalOperator
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.Analysis.Fourier.SchwartzExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntegralEqImproperExtensions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equation-of-motion relations for quark light-cone correlators

The bad component `ψ₋` of a quark field is not independent: by the Dirac equation
`2i D⁺ ψ₋ = (i/D_T + m) γ⁺ ψ₊`. Inside a light-cone correlator the derivative along the link becomes
the momentum fraction `x`, so `x` times a correlator containing `ψ₋` is a sum of correlators of good
components, one with a transverse covariant derivative and one with a quark mass. These are the
equation-of-motion relations between twist-three and leading-twist functions. They are stated in
this multiplied form, which also holds where the momentum fraction vanishes.

The field-theoretic model is the one of `EpsilonEridani.Particles.Parton.GPD.Correlator`: the quark
field maps external states to colour-valued Dirac spinors, the link is external, and the spin
endomorphism `A` represents `γ⁰Γ`. The bra field sits at the left end of the link. The relation is
derived in three steps.

* In position space, `hasDerivAt_quarkBilocal_mul_badProjector` gives the derivative of the bilocal
  of the bad component along the link. No property of the states is used.
* In momentum space, for off-forward states of skewness `ξ`,
  `(x + ξ) Φ[A P₋] = ½ (Φ_D[A] + m Φ[A γ⁺])`. This is
  `smulLeftCLM_quarkCorrelator_mul_badProjector_apply` for tempered distributions and
  `add_skewness_mul_regularQuarkCorrelator_mul_badProjector` pointwise, for integrable profiles.
  Both are cases of `integral_add_skewness_mul_quarkLightConeProfile_mul_badProjector`, the
  position-space equation integrated against a weight.
* In a forward matrix element, an insertion pairing good with bad components is `A P₋` plus its
  adjoint. With `E = Φ_D[A] + m Φ[A γ⁺]` this gives `x Φ_{vu}[A] = ½ (E_{vu} + conj E_{uv})` between
  two states of equal momentum (`mul_regularQuarkCorrelator_eq_add_conj_of_p_eq_pPrime`), and
  `x Φ[A] = Re E` between a state and itself (`mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime`).
  Both are pointwise, for integrable profiles.

The twist-three structures `1`, `γ_T γ⁵` and `iσ^{+-} γ⁵` give the relations for `e`, `g_T` and
`h_L`. Their mass terms are the leading-twist structures `γ⁺`, `iσ^{T+} γ⁵` and `γ⁺γ⁵`, of `f₁`,
`h₁` and `g₁`, each with coefficient exactly `m`.

The term `Φ_D` is the correlator of `ψ†(a) A 𝒲[a, b] i/D_T γ⁺ ψ(b)`, with the derivative acting on a
quark field at the end of the link. Trading it for transverse moments and for correlators with a
field-strength insertion between the quark fields needs the transverse derivative of the link, and
is not done here.

Translation covariance along the light-cone direction is a hypothesis on the link and on the fields
in the two external states. With it, a profile is a phase times a matrix element of the
one-parameter group of transports along the link. For a continuous link in a finite-dimensional
colour space that is an almost periodic function, which is integrable only if it vanishes. The
pointwise statements therefore have content for models whose colour space `C` also carries the
state left behind by the annihilated quark. These include all the forward relations, in particular
those for `e`, `g_T` and `h_L`. The statements in position space and, for tempered distributions,
the off-forward relation for `A P₋` have no such restriction.

## References

* R. L. Jaffe and X.-D. Ji, *Chiral-odd parton distributions and Drell-Yan processes*,
  Nucl. Phys. B375 (1992) 527.
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for polarized
  deep-inelastic leptoproduction*, Nucl. Phys. B461 (1996) 197.
* A. Bacchetta, M. Diehl, K. Goeke, A. Metz, P. J. Mulders and M. Schlegel, *Semi-inclusive deep
  inelastic scattering at small transverse momentum*, JHEP 0702 (2007) 093.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LinearMap.BilinForm GPD
open scoped InnerProductSpace ComplexConjugate FourierTransform

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C) (m : ℝ)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-! ### The transverse Dirac bilocal -/

/-- The bilocal `ψ†(a) A 𝒲[a, b] i/D_T γ⁺ ψ(b)`, in which the transverse Dirac operator acts on
the good component of the quark field at `b`. -/
def quarkBilocalTransverseDirac (a b : Lorentz.Vector) (v u : H) : ℂ :=
  Complex.I * ∑ μ : Fin 1 ⊕ Fin 3, quarkBilocalCovariantDeriv W ρ ψ
    (A * (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)) f
    (L.transverseProj (minkowskiMatrix μ μ • basis μ)) a b v u

theorem quarkBilocalTransverseDirac_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b v u =
      Complex.I * ∑ μ : Fin 1 ⊕ Fin 3, quarkBilocalCovariantDeriv W ρ ψ
        (A * (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)) f
        (L.transverseProj (minkowskiMatrix μ μ • basis μ)) a b v u := (rfl)

/-- The transverse Dirac bilocal is additive in the spin insertion, for a quark field whose
transport to `b` is differentiable at `b` along the transverse directions. -/
theorem quarkBilocalTransverseDirac_add_spin (A' : Module.End ℂ Dirac) (a b : Lorentz.Vector)
    (v u : H) (hd : ∀ w ∈ L.transverse, ∀ ℓ : Module.Dual ℂ Dirac,
      DifferentiableAt ℝ (fun s : ℝ => ρ (W b (b + s • w)) (ψ f (b + s • w) u ℓ)) 0) :
    quarkBilocalTransverseDirac L W ρ ψ (A + A') f a b v u =
      quarkBilocalTransverseDirac L W ρ ψ A f a b v u +
        quarkBilocalTransverseDirac L W ρ ψ A' f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, add_mul,
    quarkBilocalCovariantDeriv_add_spin W ρ ψ _ f _ _ a b v u
      (hd _ (L.isProj_transverseProj.map_mem _)), Finset.sum_add_distrib, mul_add]

/-- The transverse Dirac bilocal vanishes for the zero spin insertion. -/
@[simp]
theorem quarkBilocalTransverseDirac_zero_spin (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ 0 f a b v u = 0 := by
  simp [quarkBilocalTransverseDirac_def]

/-- Rescaling the spin insertion rescales the transverse Dirac bilocal. -/
@[simp]
theorem quarkBilocalTransverseDirac_smul_spin (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ (c • A) f a b v u =
      c * quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, smul_mul_assoc,
    quarkBilocalCovariantDeriv_smul_spin, ← Finset.mul_sum, mul_left_comm]

/-- The transverse Dirac bilocal is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalTransverseDirac_smul_bra (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b (c • v) u =
      conj c * quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, quarkBilocalCovariantDeriv_smul_bra,
    ← Finset.mul_sum, mul_left_comm]

/-- The transverse Dirac bilocal is linear in the ket. -/
@[simp]
theorem quarkBilocalTransverseDirac_smul_ket (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b v (c • u) =
      c * quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, quarkBilocalCovariantDeriv_smul_ket,
    ← Finset.mul_sum, mul_left_comm]

/-- Simultaneous gauge transformation of the link and quark fields preserves the transverse Dirac
bilocal. -/
@[simp]
theorem quarkBilocalTransverseDirac_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalTransverseDirac L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a b v u = quarkBilocalTransverseDirac L W ρ ψ A f a b v u := by
  simp only [quarkBilocalTransverseDirac_def, quarkBilocalCovariantDeriv_gaugeLink_smul]

/-- Pairing the source of the light-cone constraint with the quark field at `a` gives the
transverse Dirac bilocal and the mass term. -/
private theorem sum_inner_badComponentSource (a b : Lorentz.Vector) (v u : H) :
    ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (badComponentSource L W ρ m
        (fun z => ψ f z u) b (chiralBasis.coord i ∘ₗ A))⟫_ℂ =
      (2 * Complex.I)⁻¹ * (quarkBilocalTransverseDirac L W ρ ψ A f a b v u +
        m * quarkBilocal W ρ ψ (A * gammaMatrix L.nMinus) f a b v u) := by
  -- Keep explicit proofs of composition rewrites so the kernel need not reduce gamma matrices.
  simp -implicitDefEqProofs only [badComponentSource_apply, quarkBilocalTransverseDirac_def,
    quarkBilocalCovariantDeriv_def, quarkBilocal_def, quarkBilocalOfLink_def,
    quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, map_smul, map_add, map_sum, inner_smul_right,
    inner_add_right, inner_sum, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]

/-- **The equation of motion on the light cone.** Along the light-like direction `n₋` the
derivative of the bilocal of the bad quark component is given by the transverse Dirac bilocal and
the mass term, `2i ∂_t ψ†(x) A 𝒲 ψ₋(x + t n₋) = ψ†(x) A 𝒲 (i/D_T + m) γ⁺ ψ(x + t n₋)`. -/
theorem hasDerivAt_quarkBilocal_mul_badProjector {x : Lorentz.Vector} {t : ℝ} (v : H) {u : H}
    (h : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u) (x + t • L.nMinus)) :
    HasDerivAt (fun s : ℝ => quarkBilocal W ρ ψ (A * L.badProjector) f x (x + s • L.nMinus) v u)
      ((2 * Complex.I)⁻¹ * (quarkBilocalTransverseDirac L W ρ ψ A f x (x + t • L.nMinus) v u +
        m * quarkBilocal W ρ ψ (A * gammaMatrix L.nMinus) f x (x + t • L.nMinus) v u)) t := by
  have hd (i) := (hasDerivAt_const t (ψ f x v (chiralBasis.coord i))).inner ℂ
    (h.hasDerivAt_badComponent L (chiralBasis.coord i ∘ₗ A))
  rw [← sum_inner_badComponentSource]
  simpa -implicitDefEqProofs only [quarkBilocal_def, quarkBilocalOfLink_def,
    quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, HigherTwist.QuarkSpinor.badComponent_apply,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, inner_zero_left, add_zero] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i

/-! ### Light-cone profiles and correlators -/

variable {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- When the link and the fields obey translation covariance, shifting both endpoints of the
transverse Dirac bilocal gives the relative translation phase of the two states. -/
theorem quarkBilocalTransverseDirac_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (a b c : Lorentz.Vector)
    (hlink : ∀ x y, W (x + c) (y + c) = W x y)
    (hbra : ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) = ψ f a v.val)
    (hket : ∀ z, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) = ψ f z u.val) :
    quarkBilocalTransverseDirac L W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocalTransverseDirac L W ρ ψ A f (a + c) (b + c) v.val u.val := by
  rw [quarkBilocalTransverseDirac_def, quarkBilocalTransverseDirac_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    quarkBilocalCovariantDeriv_translate W ρ ψ _ f v u _ a b c hlink hbra hket

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- The transverse Dirac bilocal at symmetric endpoints along the normalized light-cone direction,
between the outgoing state of momentum `p'` and the incoming state of momentum `p`. -/
def transverseDiracLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocalTransverseDirac L W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection) v.val u.val

theorem transverseDiracLightConeProfile_def (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ A f K v u s =
      quarkBilocalTransverseDirac L W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection) v.val u.val := (rfl)

/-- The profile is additive in the spin insertion, for a quark field whose transport to the right
endpoint is differentiable there along the transverse directions. -/
theorem transverseDiracLightConeProfile_add_spin (A' : Module.End ℂ Dirac) (s : ℝ)
    (hd : ∀ w ∈ L.transverse,
      ∀ ℓ : Module.Dual ℂ Dirac, DifferentiableAt ℝ (fun r : ℝ =>
        ρ (W ((s / 2) • K.normalizedLightConeDirection)
            ((s / 2) • K.normalizedLightConeDirection + r • w))
          (ψ f ((s / 2) • K.normalizedLightConeDirection + r • w) u.val ℓ)) 0) :
    transverseDiracLightConeProfile L W ρ ψ (A + A') f K v u s =
      transverseDiracLightConeProfile L W ρ ψ A f K v u s +
        transverseDiracLightConeProfile L W ρ ψ A' f K v u s := by
  simp only [transverseDiracLightConeProfile_def,
    quarkBilocalTransverseDirac_add_spin L W ρ ψ A f A' _ _ _ _ hd]

/-- The profile vanishes for the zero spin insertion. -/
@[simp]
theorem transverseDiracLightConeProfile_zero_spin (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ 0 f K v u s = 0 := by
  simp [transverseDiracLightConeProfile_def]

/-- Rescaling the spin insertion rescales the profile. -/
@[simp]
theorem transverseDiracLightConeProfile_smul_spin (c : ℂ) (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ (c • A) f K v u s =
      c * transverseDiracLightConeProfile L W ρ ψ A f K v u s := by
  simp [transverseDiracLightConeProfile_def]

/-- Simultaneous gauge transformation of the link and quark fields preserves the profile. -/
@[simp]
theorem transverseDiracLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (s : ℝ) :
    transverseDiracLightConeProfile L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u s = transverseDiracLightConeProfile L W ρ ψ A f K v u s := by
  simp only [transverseDiracLightConeProfile_def, quarkBilocalTransverseDirac_gaugeLink_smul]

/-- The function of the momentum fraction `x` representing the correlator of the transverse Dirac
bilocal, for an integrable profile: the Fourier transform `momentumFractionFourier` of the profile,
in the normalisation of `GPD.regularQuarkCorrelator`. -/
def regularTransverseDiracCorrelator
    (_h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) : ℂ :=
  momentumFractionFourier (transverseDiracLightConeProfile L W ρ ψ A f K v u) x

theorem regularTransverseDiracCorrelator_def
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ A f K v u h x =
      momentumFractionFourier (transverseDiracLightConeProfile L W ρ ψ A f K v u) x := (rfl)

/-- The transverse Dirac correlator as a light-cone Fourier integral. -/
theorem regularTransverseDiracCorrelator_eq_integral
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        transverseDiracLightConeProfile L W ρ ψ A f K v u s :=
  momentumFractionFourier_eq_integral _ x

/-- The profile of a sum of two spin insertions with integrable profiles is integrable. -/
theorem integrable_transverseDiracLightConeProfile_add_spin {A' : Module.End ℂ Dirac}
    (hd : ∀ (s : ℝ), ∀ w ∈ L.transverse,
      ∀ ℓ : Module.Dual ℂ Dirac, DifferentiableAt ℝ (fun r : ℝ =>
        ρ (W ((s / 2) • K.normalizedLightConeDirection)
            ((s / 2) • K.normalizedLightConeDirection + r • w))
          (ψ f ((s / 2) • K.normalizedLightConeDirection + r • w) u.val ℓ)) 0)
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (h' : Integrable (transverseDiracLightConeProfile L W ρ ψ A' f K v u)) :
    Integrable (transverseDiracLightConeProfile L W ρ ψ (A + A') f K v u) :=
  (h.add h').congr (.of_forall fun s =>
    (transverseDiracLightConeProfile_add_spin L W ρ ψ A f K v u A' s (hd s)).symm)

/-- The transverse Dirac correlator is additive in the spin insertion. -/
theorem regularTransverseDiracCorrelator_add_spin {A' : Module.End ℂ Dirac}
    (hd : ∀ (s : ℝ), ∀ w ∈ L.transverse,
      ∀ ℓ : Module.Dual ℂ Dirac, DifferentiableAt ℝ (fun r : ℝ =>
        ρ (W ((s / 2) • K.normalizedLightConeDirection)
            ((s / 2) • K.normalizedLightConeDirection + r • w))
          (ψ f ((s / 2) • K.normalizedLightConeDirection + r • w) u.val ℓ)) 0)
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (h' : Integrable (transverseDiracLightConeProfile L W ρ ψ A' f K v u)) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ (A + A') f K v u
        (integrable_transverseDiracLightConeProfile_add_spin L W ρ ψ A f K v u hd h h') x =
      regularTransverseDiracCorrelator L W ρ ψ A f K v u h x +
        regularTransverseDiracCorrelator L W ρ ψ A' f K v u h' x := by
  have hP : transverseDiracLightConeProfile L W ρ ψ (A + A') f K v u =
      transverseDiracLightConeProfile L W ρ ψ A f K v u +
        transverseDiracLightConeProfile L W ρ ψ A' f K v u :=
    funext fun s => transverseDiracLightConeProfile_add_spin L W ρ ψ A f K v u A' s (hd s)
  simp only [regularTransverseDiracCorrelator_def, hP, momentumFractionFourier_add h h']

/-- The profile of the zero spin insertion is integrable, being zero. -/
theorem integrable_transverseDiracLightConeProfile_zero_spin :
    Integrable (transverseDiracLightConeProfile L W ρ ψ 0 f K v u) :=
  (integrable_zero _ _ _).congr (.of_forall fun s =>
    (transverseDiracLightConeProfile_zero_spin L W ρ ψ f K v u s).symm)

/-- The transverse Dirac correlator vanishes for the zero spin insertion. -/
@[simp]
theorem regularTransverseDiracCorrelator_zero_spin (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ 0 f K v u
      (integrable_transverseDiracLightConeProfile_zero_spin L W ρ ψ f K v u) x = 0 := by
  have hP : transverseDiracLightConeProfile L W ρ ψ 0 f K v u = 0 :=
    funext (transverseDiracLightConeProfile_zero_spin L W ρ ψ f K v u)
  simp only [regularTransverseDiracCorrelator_def, hP, momentumFractionFourier_zero]

/-- Rescaling the spin insertion preserves integrability of the profile. -/
theorem integrable_transverseDiracLightConeProfile_smul_spin
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (c : ℂ) :
    Integrable (transverseDiracLightConeProfile L W ρ ψ (c • A) f K v u) :=
  (h.const_mul c).congr (.of_forall fun s =>
    (transverseDiracLightConeProfile_smul_spin L W ρ ψ A f K v u c s).symm)

/-- Rescaling the spin insertion rescales the transverse Dirac correlator. -/
@[simp]
theorem regularTransverseDiracCorrelator_smul_spin
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u)) (c : ℂ) (x : ℝ) :
    regularTransverseDiracCorrelator L W ρ ψ (c • A) f K v u
        (integrable_transverseDiracLightConeProfile_smul_spin L W ρ ψ A f K v u h c) x =
      c * regularTransverseDiracCorrelator L W ρ ψ A f K v u h x := by
  have hP : transverseDiracLightConeProfile L W ρ ψ (c • A) f K v u =
      c • transverseDiracLightConeProfile L W ρ ψ A f K v u :=
    funext (transverseDiracLightConeProfile_smul_spin L W ρ ψ A f K v u c)
  simp only [regularTransverseDiracCorrelator_def, hP, momentumFractionFourier_smul]

/-- A simultaneous gauge transformation of the link and quark fields preserves integrability of
the transverse Dirac profile. -/
theorem integrable_transverseDiracLightConeProfile_gaugeLink_smul
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (Ω : Lorentz.Vector → G) :
    Integrable (transverseDiracLightConeProfile L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u) :=
  h.congr (.of_forall fun s =>
    (transverseDiracLightConeProfile_gaugeLink_smul L W ρ ψ A f K v u Ω s).symm)

/-- Simultaneous gauge transformation of the link and quark fields preserves the transverse Dirac
correlator. -/
@[simp]
theorem regularTransverseDiracCorrelator_gaugeLink_smul
    (h : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (Ω : Lorentz.Vector → G) (x : ℝ) :
    regularTransverseDiracCorrelator L (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u (integrable_transverseDiracLightConeProfile_gaugeLink_smul L W ρ ψ A f K v u h Ω)
      x = regularTransverseDiracCorrelator L W ρ ψ A f K v u h x := by
  simp only [regularTransverseDiracCorrelator_eq_integral,
    transverseDiracLightConeProfile_gaugeLink_smul]

variable {L W ρ m ψ A f K v u}

section Translation

variable
  (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
    (b + t • K.normalizedLightConeDirection) = W a b)
  (hv : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) v.val) = ψ f z v.val)
  (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
include hW hv hu

/-- Moving the left endpoint of the transverse Dirac profile to the origin gives the phase
`exp(i ξ s)`. -/
theorem transverseDiracLightConeProfile_eq_exp_mul_quarkBilocalTransverseDirac (s : ℝ) :
    transverseDiracLightConeProfile L W ρ ψ A f K v u s =
      Complex.exp (↑(K.skewness * s) * Complex.I) * quarkBilocalTransverseDirac L W ρ ψ A f 0
        (s • K.normalizedLightConeDirection) v.val u.val := by
  rw [transverseDiracLightConeProfile_def, quarkBilocalTransverseDirac_translate L W ρ ψ A f v u
    _ _ ((s / 2) • K.normalizedLightConeDirection) (hW _) (hv _ _) (hu _),
    K.conj_exp_pPrime_mul_exp_p, ← add_smul, ← add_smul, neg_add_cancel, add_halves, zero_smul,
    mul_right_comm, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_comm s]

/-- The equation of motion for the light-cone profile of the bad quark component. The first term
is the derivative of the relative translation phase of the two states. -/
theorem hasDerivAt_quarkLightConeProfile_mul_badProjector
    (hn : L.nMinus = K.normalizedLightConeDirection) {s : ℝ}
    (h : SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection)) :
    HasDerivAt (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u)
      (K.skewness * Complex.I * quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s +
        (2 * Complex.I)⁻¹ * (transverseDiracLightConeProfile L W ρ ψ A f K v u s +
          m * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s)) s := by
  rw [← hn, ← zero_add (s • L.nMinus)] at h
  have hB := hasDerivAt_quarkBilocal_mul_badProjector L W ρ m ψ A f v.val h
  have hE : HasDerivAt (fun s : ℝ => Complex.exp (↑(K.skewness * s) * Complex.I))
      (Complex.exp (↑(K.skewness * s) * Complex.I) * (K.skewness * Complex.I)) s :=
    (Real.hasDerivAt_cexp_mul_I K.skewness s).congr_deriv (by ring)
  have hP := hE.mul hB
  simp only [zero_add, hn] at hP
  rw [funext (quarkLightConeProfile_eq_exp_mul_quarkBilocal W ρ ψ (A * L.badProjector) f K v u
    hW hv hu)]
  refine hP.congr_deriv ?_
  rw [transverseDiracLightConeProfile_eq_exp_mul_quarkBilocalTransverseDirac hW hv hu,
    quarkLightConeProfile_eq_exp_mul_quarkBilocal W ρ ψ _ f K v u hW hv hu, hn]
  ring

/-- The equation of motion for the profile of the bad quark component, integrated against a weight
`g` with derivative `i g'`. For `g = exp(i x s)` the function `g'` is `x g`, and for the light-cone
Fourier integral of a test function `φ` it is that of `x φ(x)`. -/
theorem integral_add_skewness_mul_quarkLightConeProfile_mul_badProjector
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    {g g' : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (Complex.I * g' s) s)
    (hbad : Integrable fun s => g s * quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s)
    (hbad' : Integrable fun s =>
      g' s * quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s)
    (hD : Integrable fun s => g s * transverseDiracLightConeProfile L W ρ ψ A f K v u s)
    (hm : Integrable fun s =>
      g s * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s) :
    ∫ s, (g' s + K.skewness * g s) *
        quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s =
      2⁻¹ * ((∫ s, g s * transverseDiracLightConeProfile L W ρ ψ A f K v u s) +
        m * ∫ s, g s * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s) := by
  have hr (s : ℝ) : g s * ((2 * Complex.I)⁻¹ *
      (transverseDiracLightConeProfile L W ρ ψ A f K v u s +
        m * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s)) =
      (2 * Complex.I)⁻¹ * (g s * transverseDiracLightConeProfile L W ρ ψ A f K v u s +
        m * (g s * quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u s)) := by
    ring
  have hparts := integral_deriv_add_mul_mul_eq_neg_integral_mul
    (fun s => hasDerivAt_quarkLightConeProfile_mul_badProjector (A := A) hW hv hu hn (h s)) hg
    hbad (by simpa only [mul_assoc] using hbad'.const_mul Complex.I)
    ((hbad.const_mul (K.skewness * Complex.I)).congr (.of_forall fun s => by ring))
    (((hD.add (hm.const_mul (m : ℂ))).const_mul (2 * Complex.I)⁻¹).congr
      (.of_forall fun s => (hr s).symm))
  have hl (s : ℝ) : (Complex.I * g' s + g s * (K.skewness * Complex.I)) *
      quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s =
      Complex.I * ((g' s + K.skewness * g s) *
        quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u s) := by
    ring
  simp only [hl, hr, integral_const_mul] at hparts
  rw [integral_add hD (hm.const_mul _), integral_const_mul, mul_inv, Complex.inv_I] at hparts
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  linear_combination hparts

/-- **The equation of motion in momentum space.** The momentum fraction `x + ξ` of the quark field
at the right end, times the correlator of the bad component of that field, is half the sum of the
transverse Dirac correlator and the mass term. -/
theorem add_skewness_mul_regularQuarkCorrelator_mul_badProjector
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K v u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u)) (x : ℝ) :
    ((x : ℂ) + K.skewness) *
        regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K v u hbad x =
      2⁻¹ * (regularTransverseDiracCorrelator L W ρ ψ A f K v u hD x +
        m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K v u hm x) := by
  have hphase {φ : ℝ → ℂ} (hφ : Integrable φ) :
      Integrable (fun s : ℝ => Complex.exp (↑(x * s) * Complex.I) * φ s) :=
    by simpa only [smul_eq_mul, mul_comm x] using hφ.cexp_mul_I_smul x
  have hparts := integral_add_skewness_mul_quarkLightConeProfile_mul_badProjector
    (A := A) hW hv hu hn h (Real.hasDerivAt_cexp_mul_I x) (hphase hbad)
    (by simpa only [mul_assoc] using (hphase hbad).const_mul (x : ℂ))
    (hphase hD) (hphase hm)
  simp only [← add_mul, mul_assoc, integral_const_mul] at hparts
  simp only [regularQuarkCorrelator_eq_integral, regularTransverseDiracCorrelator_eq_integral]
  linear_combination (4 * (Real.pi : ℂ))⁻¹ * hparts

/-- **The equation of motion as an identity of tempered distributions in the momentum fraction**,
tested against a Schwartz function `φ`. The profiles need not be integrable. The first term on the
right is the pairing of `φ` with the correlator of the transverse Dirac bilocal, written as in
`GPD.quarkCorrelator_apply`. -/
theorem smulLeftCLM_quarkCorrelator_mul_badProjector_apply
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    {Dbad Dm : TemperedDistribution ℝ ℂ}
    (hbad : RepresentsQuarkLightConeProfile W ρ ψ (A * L.badProjector) f K v u Dbad)
    (hD : ∀ φ : SchwartzMap ℝ ℂ,
      Integrable fun s => φ s * transverseDiracLightConeProfile L W ρ ψ A f K v u s)
    (hm : RepresentsQuarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K v u Dm)
    (φ : SchwartzMap ℝ ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) + K.skewness)
        (quarkCorrelator W ρ ψ (A * L.badProjector) f K v u Dbad hbad) φ =
      2⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ * (∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          transverseDiracLightConeProfile L W ρ ψ A f K v u s) +
        m * quarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K v u Dm hm φ) := by
  have hx : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hxξ : (fun x : ℝ => (x : ℂ) + K.skewness).HasTemperateGrowth := by fun_prop
  -- The light-cone Fourier integral of a test function is again a test function.
  have hF {q : ℝ → ℂ} (hq : ∀ χ : SchwartzMap ℝ ℂ, Integrable fun s => χ s * q s)
      (χ : SchwartzMap ℝ ℂ) :
      Integrable fun s : ℝ => (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * χ x) * q s := by
    refine ((hq (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi) (by positivity))) χ))).const_mul (2 * (Real.pi : ℂ))).congr
      (.of_forall fun s => ?_)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply]
    rw [mul_assoc (2 * (Real.pi : ℂ))⁻¹, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero hpi)]
  have hbad' := fun χ => ((representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hbad χ).1
  have hm' := fun χ => ((representsQuarkLightConeProfile_iff W ρ ψ _ f K v u).1 hm χ).1
  have hparts := integral_add_skewness_mul_quarkLightConeProfile_mul_badProjector
    (A := A) hW hv hu hn h φ.hasDerivAt_integral_cexp_mul_I_mul (hF hbad' φ)
    (by simpa only [SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul] using
      hF hbad' (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ))
    (hF hD φ) (hF hm' φ)
  have hphase (χ : SchwartzMap ℝ ℂ) (s : ℝ) :
      Integrable fun x : ℝ => Complex.exp (↑(x * s) * Complex.I) * χ x :=
    χ.integrable.cexp_mul_I_smul s
  have hsplit (s : ℝ) : ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) *
      (((x : ℂ) + K.skewness) * φ x) =
      (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) +
        K.skewness * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x := by
    have hxφ := hphase (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ) s
    simp only [SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul] at hxφ
    simp only [add_mul, mul_add, mul_left_comm _ (K.skewness : ℂ)]
    rw [integral_add hxφ ((hphase φ s).const_mul _), integral_const_mul]
  rw [TemperedDistribution.smulLeftCLM_apply_apply, quarkCorrelator_apply, quarkCorrelator_apply]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hxξ, smul_eq_mul, hsplit, hparts]
  ring

end Translation

/-! ### Forward matrix elements and the twist-three structures -/

section Forward

variable {v u : MomentumEigenstate T K.p} (hp : K.p = K.pPrime)

/-- If the adjoint of `A P₋` is `A P₊`, integrability of the profiles of `A P₋` in a forward matrix
element and in the one with the two states exchanged gives integrability of the profile of `A`. -/
theorem integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hvu : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (v.cast hp) u))
    (huv : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) v)) :
    Integrable (quarkLightConeProfile W ρ ψ A f K (v.cast hp) u) := by
  have h := integrable_quarkLightConeProfile_add_spin W ρ ψ _ f K (v.cast hp) u hvu
    (integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ _ f K v u hp huv)
  rwa [hA, ← mul_add, L.badProjector_add_goodProjector, mul_one] at h

/-- **The forward equation-of-motion relation between two states of equal momentum**, for a
correlator pairing good with bad quark components: with `E = Φ_D[A] + m Φ[A γ⁺]` and `Φ_D` the
correlator of the transverse Dirac operator, `x Φ_{vu}[A](x) = ½ (E_{vu}(x) + conj E_{uv}(x))`. The
two states may differ in their spin. The condition on `A` says that `A` is self-adjoint and has no
matrix elements between two good or two bad spinors; it holds for the twist-three structures `1`,
`γ_T γ⁵` and `iσ^{+-} γ⁵`. -/
theorem mul_regularQuarkCorrelator_eq_add_conj_of_p_eq_pPrime
    (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
      (b + t • K.normalizedLightConeDirection) = W a b)
    (hv : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) v.val) = ψ f z v.val)
    (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (hEv : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z v.val)
      (s • K.normalizedLightConeDirection))
    (hEu : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hvu : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (v.cast hp) u))
    (huv : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) v))
    (hDvu : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (v.cast hp) u))
    (hDuv : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (u.cast hp) v))
    (hmvu : Integrable
      (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K (v.cast hp) u))
    (hmuv : Integrable
      (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) v)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ A f K (v.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp hA hvu huv) x =
      2⁻¹ * ((regularTransverseDiracCorrelator L W ρ ψ A f K (v.cast hp) u hDvu x +
          m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K (v.cast hp) u hmvu x) +
        conj (regularTransverseDiracCorrelator L W ρ ψ A f K (u.cast hp) v hDuv x +
          m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) v
            hmuv x)) := by
  have hξ : K.skewness = 0 := by
    rw [K.skewness_def, K.delta_eq_zero_iff.2 hp]
    simp
  have hvu' := add_skewness_mul_regularQuarkCorrelator_mul_badProjector hW
    (by simpa only [MomentumEigenstate.val_cast] using hv) hu hn hEu hvu hDvu hmvu x
  have huv' := congrArg conj (add_skewness_mul_regularQuarkCorrelator_mul_badProjector hW
    (by simpa only [MomentumEigenstate.val_cast] using hu) hv hn hEv huv hDuv hmuv x)
  have hsum : regularQuarkCorrelator W ρ ψ A f K (v.cast hp) u
      (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp hA hvu huv) x =
      regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K (v.cast hp) u hvu x +
        conj (regularQuarkCorrelator W ρ ψ (A * L.badProjector) f K (u.cast hp) v huv x) := by
    rw [← regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime, ← regularQuarkCorrelator_add_spin]
    simp only [hA, ← mul_add, L.badProjector_add_goodProjector, mul_one]
  rw [hξ, Complex.ofReal_zero, add_zero] at hvu' huv'
  rw [map_mul, map_mul, Complex.conj_ofReal, map_inv₀, map_ofNat] at huv'
  rw [hsum, mul_add, hvu', huv', ← mul_add]

/-- **The equation-of-motion relation for a correlator pairing good with bad quark components**, in
a forward matrix element between a state and itself: `x Φ[A](x) = Re (Φ_D[A](x) + m Φ[A γ⁺](x))`.
This is the case of equal states of `mul_regularQuarkCorrelator_eq_add_conj_of_p_eq_pPrime`. -/
theorem mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime
    (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
      (b + t • K.normalizedLightConeDirection) = W a b)
    (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
    (hn : L.nMinus = K.normalizedLightConeDirection)
    (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
      (s • K.normalizedLightConeDirection))
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) u))
    (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp hA hbad hbad) x =
      ((regularTransverseDiracCorrelator L W ρ ψ A f K (u.cast hp) u hD x +
        m * regularQuarkCorrelator W ρ ψ (A * gammaMatrix L.nMinus) f K (u.cast hp) u hm x).re
          : ℂ) := by
  rw [mul_regularQuarkCorrelator_eq_add_conj_of_p_eq_pPrime hp hW hu hu hn h h hA hbad hbad hD hD
    hm hm, Complex.add_conj]
  push_cast
  ring

variable
  (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
    (b + t • K.normalizedLightConeDirection) = W a b)
  (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
    (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
  (hn : L.nMinus = K.normalizedLightConeDirection)
  (h : ∀ s : ℝ, SatisfiesDiracEquationAt W ρ m (fun z => ψ f z u.val)
    (s • K.normalizedLightConeDirection))
include hW hu hn h

/-- The relation with a mass insertion `B = A γ⁺` that is itself self-adjoint. -/
private theorem mul_regularQuarkCorrelator_eq_re_add {B : Module.End ℂ Dirac}
    (hA : chiralAdjoint (A * L.badProjector) = A * L.goodProjector)
    (hAB : A * gammaMatrix L.nMinus = B) (hB : chiralAdjoint B = B)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (A * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ A f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ B f K (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp hA hbad hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ A f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ B f K (u.cast hp) u hm x := by
  subst hAB
  rw [mul_regularQuarkCorrelator_eq_re_of_p_eq_pPrime hp hW hu hn h hA hbad hD hm,
    Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
    ofReal_re_regularQuarkCorrelator_of_p_eq_pPrime _ _ _ _ _ _ _ hp hB]

/-- **The equation-of-motion relation for the scalar correlator.** The mass term is the vector
correlator with coefficient `m`. In the normalisation where the scalar correlator is `M e(x)` and
the vector correlator is `f₁(x)`, for a hadron of mass `M`, this reads
`x e(x) = (m/M) f₁(x) + Re Φ_D(x) / M`. -/
theorem mul_regularQuarkCorrelator_gamma_inl_zero_of_p_eq_pPrime
    (hbad : Integrable (quarkLightConeProfile W ρ ψ
      (gamma (Sum.inl 0) * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (gamma (Sum.inl 0)) f K
      (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (vectorSpinInsertion L.nMinus) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0)) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp
          L.chiralAdjoint_gamma_inl_zero_mul_badProjector hbad hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (gamma (Sum.inl 0)) f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion L.nMinus) f K (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    L.chiralAdjoint_gamma_inl_zero_mul_badProjector (vectorSpinInsertion_apply _).symm
    (chiralAdjoint_vectorSpinInsertion _) hbad hD hm x

/-- **The equation-of-motion relation for the transverse axial correlator.** For a transverse vector
`t` the mass term is the correlator of the leading-twist structure `iσ^{t+} γ⁵`. In a transversely
polarised nucleon the two correlators are proportional to `g_T(x)` and to the transversity
`h₁(x)`. -/
theorem mul_regularQuarkCorrelator_vectorSpinInsertion_mul_gamma5_of_p_eq_pPrime
    {t : Lorentz.Vector} (ht : t ∈ L.transverse)
    (hbad : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion t * gamma5 * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (vectorSpinInsertion t * gamma5) f K
      (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ
      (Complex.I • (gamma (Sum.inl 0) * sigmaMatrix t L.nMinus * gamma5)) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion t * gamma5) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp
          (L.chiralAdjoint_vectorSpinInsertion_mul_gamma5_mul_badProjector ht) hbad hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (vectorSpinInsertion t * gamma5) f K
          (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ
          (Complex.I • (gamma (Sum.inl 0) * sigmaMatrix t L.nMinus * gamma5)) f K
          (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    (L.chiralAdjoint_vectorSpinInsertion_mul_gamma5_mul_badProjector ht)
    (L.vectorSpinInsertion_mul_gamma5_mul_gammaMatrix_nMinus (L.mem_transverse_iff.1 ht).1)
    (chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5 _ _) hbad hD hm x

/-- **The equation-of-motion relation for the longitudinal tensor correlator.** The mass term is the
correlator of the leading-twist structure `γ⁺γ⁵`. In a longitudinally polarised nucleon the two
correlators are proportional to `h_L(x)` and to the helicity distribution `g₁(x)`. -/
theorem mul_regularQuarkCorrelator_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_of_p_eq_pPrime
    (hbad : Integrable (quarkLightConeProfile W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
      sigmaMatrix L.nMinus L.nPlus * gamma5) * L.badProjector) f K (u.cast hp) u))
    (hD : Integrable (transverseDiracLightConeProfile L W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
      sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u))
    (hm : Integrable (quarkLightConeProfile W ρ ψ (vectorSpinInsertion L.nMinus * gamma5) f K
      (u.cast hp) u)) (x : ℝ) :
    x * regularQuarkCorrelator W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
        sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u
        (integrable_quarkLightConeProfile_of_mul_badProjector_of_p_eq_pPrime hp
          L.chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_badProjector
          hbad hbad) x =
      (regularTransverseDiracCorrelator L W ρ ψ (Complex.I • (gamma (Sum.inl 0) *
          sigmaMatrix L.nMinus L.nPlus * gamma5)) f K (u.cast hp) u hD x).re +
        m * regularQuarkCorrelator W ρ ψ (vectorSpinInsertion L.nMinus * gamma5) f K
          (u.cast hp) u hm x :=
  mul_regularQuarkCorrelator_eq_re_add hp hW hu hn h
    L.chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_badProjector
    L.I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5_mul_gammaMatrix_nMinus
    (chiralAdjoint_vectorSpinInsertion_mul_gamma5 _) hbad hD hm x

end Forward

end EpsilonEridani.Particles.Parton.HigherTwist
