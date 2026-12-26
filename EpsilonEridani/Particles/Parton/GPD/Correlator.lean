/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Orbit
public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Particles.Parton.MomentumFractionFourier
public import EpsilonEridani.Particles.Parton.QuarkSpinor
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.Chirality
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import EpsilonEridani.Mathematics.Analysis.Fourier.SchwartzExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic

/-!
# Straight-link quark light-cone correlators

The quark field maps external states to colour-valued Dirac spinors, using the
`QuarkSpinor` model. The spin endomorphism represents `γ⁰Γ`, and the Hermitian
pairing supplies the conjugation in the Dirac adjoint. `TMD.GaugeLink` gives the straight
transport from `b` to `a` as an external classical (c-number) link. Where the link is the
identity, as in light-cone gauge along the link direction, the formula reduces to the
link-free quark matrix element used in QCD. The bilocal is built from
`quarkBilocalOfOperator`, which takes the colour operator between the two fields as an argument,
through its case `quarkBilocalOfLink`, which takes the link element; their expansion, rescaling,
conjugation, spin-congruence, chirality-split, antiunitary-transformation, identity-link and gauge
lemmas serve
every choice of link, such as the link along a staple path, and every colour insertion between
links.

The light-cone separation is `z = s n̂`, with `P · n̂ = 1`. The two fields are evaluated at
`-z/2` and `z/2` and Fourier transformed with phase `exp(i x s)` and measure `ds/(4π)`.
For the vector insertion, `γ⁺ dz⁻` becomes `γ·n̂ ds`. Rescaling the original direction
leaves this normalized formula invariant. The external states belong to the translation
eigenspaces of the outgoing and incoming hadron momenta. For a scalar channel with a
Lorentz-invariant profile, the correlator factors through skewness and momentum transfer at
fixed scale. The momentum-fraction correlator uses Mathlib’s inverse Fourier transform on
tempered distributions when the bilocal profile has a tempered representative. The pointwise
inverse Fourier formula applies to integrable profiles.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate Matrix FourierTransform SchwartzMap

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-- The flavour-`f` quark bilocal between bra `v` and ket `u` with a colour operator `M` standing
between the field at `a` and the field at `b`. The spin endomorphism `A` represents `γ⁰Γ`. A link
element `U` gives `quarkBilocalOfLink` (the case `M = ρ U`); a product of links with an insertion
between them, such as a field strength, gives the bilocal form of a multi-parton operator. -/
def quarkBilocalOfOperator (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i),
    M (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ

theorem quarkBilocalOfOperator_def (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        M (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ := (rfl)

/-- The bilocal with a given colour operator expanded in chiral spin components. -/
theorem quarkBilocalOfOperator_eq_sum (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), M (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  simp [quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, Module.End.chiralBasis_coord_comp,
    inner_sum, inner_smul_right]

/-- The bilocal with a given colour operator is additive in the spin insertion. -/
@[simp]
theorem quarkBilocalOfOperator_add_spin (A' : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ (A + A') f M a b v u =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A' f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- The bilocal of the zero spin insertion vanishes, for every colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_zero_spin (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ 0 f M a b v u = 0 := by
  simp [quarkBilocalOfOperator_eq_sum]

/-- Rescaling the spin insertion rescales the bilocal with a given colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_smul_spin (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ (c • A) f M a b v u = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- The bilocal is additive in the colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_add_operator (M M' : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f (M + M') a b v u =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A f M' a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]

/-- Rescaling the colour operator rescales the bilocal. -/
@[simp]
theorem quarkBilocalOfOperator_smul_operator (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f (c • M) a b v u = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]

/-- The bilocal of the zero colour operator vanishes. -/
@[simp]
theorem quarkBilocalOfOperator_zero_operator (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f 0 a b v u = 0 := by
  simp [quarkBilocalOfOperator_def]

/-- Conjugation exchanges the states and endpoints, replaces the colour operator `M` by its
adjoint `M'` and takes the adjoint of the spin insertion. -/
theorem quarkBilocalOfOperator_swap {M M' : Module.End ℂ C}
    (hM : ∀ x y, ⟪M' x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ (chiralAdjoint A) f M' b a u v =
      conj (quarkBilocalOfOperator ψ A f M a b v u) := by
  rw [quarkBilocalOfOperator_eq_sum, quarkBilocalOfOperator_eq_sum, Finset.sum_comm]
  simp only [map_sum, map_mul, Module.End.toMatrix_chiralAdjoint, Matrix.conjTranspose_apply,
    Complex.star_def, inner_conj_symm, ← hM]

/-- Transforming the quark fields pointwise by linear isometries `S z` and conjugating the colour
operator by `S a` and `S b` preserves the bilocal. -/
theorem quarkBilocalOfOperator_comp_comp_symm (S : Lorentz.Vector → C ≃ₗᵢ[ℂ] C)
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (S z).toLinearEquiv.toLinearMap).comp (ψ f z)) A f
      ((S a).toLinearEquiv.toLinearMap ∘ₗ M ∘ₗ (S b).symm.toLinearEquiv.toLinearMap) a b v u =
      quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

/-- With the identity colour operator the bilocal is the spin-weighted pairing of the fields. -/
@[simp]
theorem quarkBilocalOfOperator_one (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f 1 a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  simp [quarkBilocalOfOperator_def]

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence,
for every colour operator. -/
theorem quarkBilocalOfOperator_endLift (S : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f M a b v u =
      quarkBilocalOfOperator ψ (chiralAdjoint S * (A * S)) f M a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.comp_apply, QuarkSpinor.endLift_endLift]
  simp_rw [QuarkSpinor.endLift_apply, S.chiralBasis_coord_comp, map_sum, map_smul,
    sum_inner, inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Module.End.chiralBasis_coord_comp (chiralAdjoint S * (A * S)),
    Module.End.chiralBasis_coord_comp (A * S), LinearMap.toMatrix_mul,
    Module.End.toMatrix_chiralAdjoint, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum,
    map_smul, inner_sum, inner_smul_right, Finset.sum_mul, Finset.mul_sum, mul_assoc,
    starRingEnd_apply]
  rw [Finset.sum_comm]

/-- **Chirality split of the bilocal.** Projecting both quark fields onto the same chirality and
summing over the two chiralities gives the bilocal with the chiral-even part `P_L A P_L + P_R A P_R`
of the spin insertion, for every colour operator. -/
theorem quarkBilocalOfOperator_leftChiralProjector_add_rightChiralProjector (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z)) A f
        M a b v u +
      quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A f M a b v u =
      quarkBilocalOfOperator ψ (chiralEvenPart A) f M a b v u := by
  rw [quarkBilocalOfOperator_endLift, quarkBilocalOfOperator_endLift,
    chiralAdjoint_leftChiralProjector, chiralAdjoint_rightChiralProjector,
    ← quarkBilocalOfOperator_add_spin, chiralEvenPart_apply, mul_assoc, mul_assoc]

/-- **Chiral-odd bilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the bilocal of the left-handed projections of the quark fields vanishes, for every colour
operator. -/
theorem quarkBilocalOfOperator_leftChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z)) A f
      M a b v u = 0 := by
  rw [quarkBilocalOfOperator_endLift, chiralAdjoint_leftChiralProjector,
    leftChiralProjector_mul_mul_leftChiralProjector_eq_zero hA, quarkBilocalOfOperator_zero_spin]

/-- **Chiral-odd bilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the bilocal of the right-handed projections of the quark fields vanishes, for every colour
operator. -/
theorem quarkBilocalOfOperator_rightChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z)) A
      f M a b v u = 0 := by
  rw [quarkBilocalOfOperator_endLift, chiralAdjoint_rightChiralProjector,
    rightChiralProjector_mul_mul_rightChiralProjector_eq_zero hA, quarkBilocalOfOperator_zero_spin]

/-- **Antiunitary transformation of the bilocal with a colour operator.** Suppose the chiral
components of the two fields `ψ'` (at `a'`, `b'`, on the states `v'`, `u'`) are the images under an
antiunitary colour map `κ` of those of `ψ` (at `a`, `b`, on `v`, `u`), and the colour operator
`M'` acts on `κ`-images as `M` acts before `κ`. Then the bilocal with insertion `A` is the complex
conjugate of the bilocal with the chirally conjugated insertion `chiralConj A`. -/
theorem quarkBilocalOfOperator_eq_conj_chiralConj
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ) {M M' : Module.End ℂ C} (hM : ∀ c, M' (κ c) = κ (M c))
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = κ (ψ f a v (chiralBasis.coord i)))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = κ (ψ f b u (chiralBasis.coord i))) :
    quarkBilocalOfOperator ψ' A f M' a' b' v' u' =
      conj (quarkBilocalOfOperator ψ (chiralConj A) f M a b v u) := by
  simp only [quarkBilocalOfOperator_eq_sum, hv, hu, hM, hκ, map_sum, map_mul,
    Module.End.toMatrix_chiralConj, Matrix.map_apply, RCLike.conj_conj, inner_conj_symm]

/-- The bilocal with a colour operator depends on the fields only through the chiral components
of the bra field at `a` on `v` and of the ket field at `b` on `u`: fields `ψ'` (at `a'`, `b'`, on
`v'`, `u'`) with the same components give the same bilocal. -/
theorem quarkBilocalOfOperator_congr_fields
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (M : Module.End ℂ C)
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = ψ f a v (chiralBasis.coord i))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = ψ f b u (chiralBasis.coord i)) :
    quarkBilocalOfOperator ψ' A f M a' b' v' u' = quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, hv, hu]

/-- The bilocal with a colour operator is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalOfOperator_smul_bra (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f M a b (c • v) u =
      conj c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, LinearMap.smul_apply, inner_smul_left,
    Finset.mul_sum, mul_left_comm]

/-- The bilocal with a colour operator is linear in the ket. -/
@[simp]
theorem quarkBilocalOfOperator_smul_ket (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v (c • u) = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, LinearMap.smul_apply, inner_smul_right,
    Finset.mul_sum, mul_left_comm]

/-- The flavour-`f` quark bilocal between bra `v` and ket `u` with a given colour link element `U`
transporting from the field point `b` to the field point `a`. The spin endomorphism `A` represents
`γ⁰Γ`. The straight-link bilocal `quarkBilocal` is the case `U = W a b`; a link along a path
other than the straight line gives the bilocals of transverse-momentum-dependent correlators. -/
def quarkBilocalOfLink (U : G) (a b : Lorentz.Vector) (v u : H) : ℂ :=
  quarkBilocalOfOperator ψ A f (ρ U).toLinearEquiv.toLinearMap a b v u

/-- The bilocal with a link element is the bilocal with the colour operator `ρ U`. -/
theorem quarkBilocalOfLink_def (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v u =
      quarkBilocalOfOperator ψ A f (ρ U).toLinearEquiv.toLinearMap a b v u := (rfl)

/-- The bilocal with a given link element expanded in chiral spin components. -/
theorem quarkBilocalOfLink_eq_sum (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), ρ U (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  simp only [quarkBilocalOfLink_def, quarkBilocalOfOperator_eq_sum, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]

/-- The bilocal with a given link element is additive in the spin insertion. -/
@[simp]
theorem quarkBilocalOfLink_add_spin (A' : Module.End ℂ Dirac) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ ψ (A + A') f U a b v u =
      quarkBilocalOfLink ρ ψ A f U a b v u + quarkBilocalOfLink ρ ψ A' f U a b v u :=
  quarkBilocalOfOperator_add_spin ψ A f A' _ a b v u

/-- Rescaling the spin insertion rescales the bilocal with a given link element. -/
@[simp]
theorem quarkBilocalOfLink_smul_spin (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ (c • A) f U a b v u = c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_spin ψ A f c _ a b v u

/-- Conjugation exchanges the states and endpoints, inverts the link element and takes the
adjoint of the spin insertion. -/
theorem quarkBilocalOfLink_swap (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ (chiralAdjoint A) f U⁻¹ b a u v =
      conj (quarkBilocalOfLink ρ ψ A f U a b v u) :=
  quarkBilocalOfOperator_swap ψ A f (fun x y => by
    simp [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.inner_map_eq_flip]) a b v u

/-- **Gauge invariance** of the bilocal with a given link element: gauge transforming the quark
fields by `Ω` and conjugating the link element by `Ω a` and `Ω b` preserves the bilocal. -/
theorem quarkBilocalOfLink_mul_mul_inv (Ω : Lorentz.Vector → G) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f (Ω a * U * (Ω b)⁻¹) a b v u = quarkBilocalOfLink ρ ψ A f U a b v u := by
  rw [quarkBilocalOfLink_def, quarkBilocalOfLink_def,
    ← quarkBilocalOfOperator_comp_comp_symm ψ A f (fun z => ρ (Ω z))]
  congr 1
  ext x
  simp [map_inv, LinearIsometryEquiv.coe_inv]

/-- With the identity link element the bilocal is the spin-weighted pairing of the fields. -/
@[simp]
theorem quarkBilocalOfLink_one (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f 1 a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  have h1 : (1 : C ≃ₗᵢ[ℂ] C).toLinearEquiv.toLinearMap = 1 := by ext; simp
  rw [quarkBilocalOfLink_def, map_one, h1, quarkBilocalOfOperator_one]

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence,
for every link element. -/
theorem quarkBilocalOfLink_endLift (S : Module.End ℂ Dirac) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f U a b v u =
      quarkBilocalOfLink ρ ψ (chiralAdjoint S * (A * S)) f U a b v u :=
  quarkBilocalOfOperator_endLift ψ A f S _ a b v u

/-- **Antiunitary transformation of the bilocal.** Suppose the chiral components of the two fields
`ψ'` (at `a'`, `b'`, on the states `v'`, `u'`) are the images under an antiunitary colour map `κ`
of those of `ψ` (at `a`, `b`, on `v`, `u`), and the link element `U'` acts on `κ`-images as `U`
acts before `κ`. Then the bilocal with insertion `A` is the complex conjugate of the bilocal with
the chirally conjugated insertion `chiralConj A`. -/
theorem quarkBilocalOfLink_eq_conj_chiralConj
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ) {U U' : G} (hU : ∀ c, ρ U' (κ c) = κ (ρ U c))
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = κ (ψ f a v (chiralBasis.coord i)))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = κ (ψ f b u (chiralBasis.coord i))) :
    quarkBilocalOfLink ρ ψ' A f U' a' b' v' u' =
      conj (quarkBilocalOfLink ρ ψ (chiralConj A) f U a b v u) :=
  quarkBilocalOfOperator_eq_conj_chiralConj ψ A f κ hκ
    (fun c => by
      simpa only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv] using hU c)
    hv hu

/-- The bilocal with a link element depends on the fields only through the chiral components of
the bra field at `a` on `v` and of the ket field at `b` on `u`: fields `ψ'` (at `a'`, `b'`, on
`v'`, `u'`) with the same components give the same bilocal. -/
theorem quarkBilocalOfLink_congr_fields
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (U : G)
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = ψ f a v (chiralBasis.coord i))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = ψ f b u (chiralBasis.coord i)) :
    quarkBilocalOfLink ρ ψ' A f U a' b' v' u' = quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_congr_fields ψ A f _ hv hu

/-- The bilocal with a link element is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalOfLink_smul_bra (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b (c • v) u = conj c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_bra ψ A f c _ a b v u

/-- The bilocal with a link element is linear in the ket. -/
@[simp]
theorem quarkBilocalOfLink_smul_ket (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v (c • u) = c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_ket ψ A f c _ a b v u

/-- The flavour-`f` quark bilocal between bra `v` and ket `u`, with an external classical
colour link. The spin endomorphism `A` represents `γ⁰Γ`. -/
def quarkBilocal (a b : Lorentz.Vector) (v u : H) : ℂ :=
  quarkBilocalOfLink ρ ψ A f (W a b) a b v u

/-- The straight-link bilocal is the bilocal with the link element `W a b`. -/
theorem quarkBilocal_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u = quarkBilocalOfLink ρ ψ A f (W a b) a b v u := (rfl)

/-- The bilocal expanded in chiral spin components. -/
theorem quarkBilocal_eq_sum (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (ψ f b u (chiralBasis.coord j))⟫_ℂ :=
  quarkBilocalOfLink_eq_sum ρ ψ A f (W a b) a b v u

/-- The bilocal matrix element is additive in the spin insertion. -/
@[simp]
theorem quarkBilocal_add_spin (A' : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (A + A') f a b v u =
      quarkBilocal W ρ ψ A f a b v u + quarkBilocal W ρ ψ A' f a b v u :=
  quarkBilocalOfLink_add_spin ρ ψ A f A' (W a b) a b v u

/-- Rescaling the spin insertion rescales the bilocal matrix element. -/
@[simp]
theorem quarkBilocal_smul_spin (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (c • A) f a b v u = c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_spin ρ ψ A f c (W a b) a b v u

/-- The bilocal is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocal_smul_bra (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b (c • v) u = conj c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_bra ρ ψ A f c (W a b) a b v u

/-- The bilocal is linear in the ket. -/
@[simp]
theorem quarkBilocal_smul_ket (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v (c • u) = c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_ket ρ ψ A f c (W a b) a b v u

/-- When the link is the identity the bilocal is the spin-weighted pairing of the fields. -/
theorem quarkBilocal_of_link_eq_one {a b : Lorentz.Vector} (h : W a b = 1) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkBilocal_def, h, quarkBilocalOfLink_one]

/-- Conjugation exchanges the states and endpoints and takes the adjoint of the spin insertion. -/
theorem quarkBilocal_swap (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (chiralAdjoint A) f b a u v = conj (quarkBilocal W ρ ψ A f a b v u) := by
  rw [quarkBilocal_def, W.apply_swap_eq_inv a b]
  exact quarkBilocalOfLink_swap ρ ψ A f (W a b) a b v u

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence. -/
theorem quarkBilocal_endLift (S : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f a b v u =
      quarkBilocal W ρ ψ (chiralAdjoint S * (A * S)) f a b v u :=
  quarkBilocalOfLink_endLift ρ ψ A f S (W a b) a b v u

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal. -/
@[simp]
theorem quarkBilocal_gaugeLink_smul (Ω : Lorentz.Vector → G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a b v u = quarkBilocal W ρ ψ A f a b v u := by
  rw [quarkBilocal_def, TMD.GaugeLink.smul_apply]
  exact quarkBilocalOfLink_mul_mul_inv ρ ψ A f Ω (W a b) a b v u

variable {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- When the link and the fields at both endpoints obey translation covariance, shifting both
endpoints gives the relative translation phase of the outgoing and incoming states. -/
theorem quarkBilocal_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (a b c : Lorentz.Vector)
    (hlink : W (a + c) (b + c) = W a b)
    (hbra : ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) = ψ f a v.val)
    (hket : ψ f (b + c) (T (Multiplicative.ofAdd c) u.val) = ψ f b u.val) :
    quarkBilocal W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocal W ρ ψ A f (a + c) (b + c) v.val u.val := by
  have heq : quarkBilocal W ρ ψ A f (a + c) (b + c)
      (T (Multiplicative.ofAdd c) v.val) (T (Multiplicative.ofAdd c) u.val) =
      quarkBilocal W ρ ψ A f a b v.val u.val := by
    rw [quarkBilocal_def, quarkBilocal_def, hlink]
    exact quarkBilocalOfLink_congr_fields ρ ψ A f _ (fun i => by rw [hbra]) (fun i => by rw [hket])
  rw [v.property c, u.property c] at heq
  rw [← heq, quarkBilocal_smul_bra, quarkBilocal_smul_ket, mul_assoc]

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- The quark bilocal at symmetric endpoints along the normalized light-cone direction,
between the outgoing state of momentum `p'` and the incoming state of momentum `p`. -/
def quarkLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection) v.val u.val

theorem quarkLightConeProfile_def (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection) v.val u.val := (rfl)

/-- For a link and fields that are translation covariant along the light-cone direction, moving the
left endpoint of the profile to the origin gives the phase `exp(i ξ s)`. -/
theorem quarkLightConeProfile_eq_exp_mul_quarkBilocal
    (hW : ∀ (t : ℝ) (a b : Lorentz.Vector), W (a + t • K.normalizedLightConeDirection)
      (b + t • K.normalizedLightConeDirection) = W a b)
    (hv : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) v.val) = ψ f z v.val)
    (hu : ∀ (t : ℝ) (z : Lorentz.Vector), ψ f (z + t • K.normalizedLightConeDirection)
      (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) = ψ f z u.val)
    (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s = Complex.exp (↑(K.skewness * s) * Complex.I) *
      quarkBilocal W ρ ψ A f 0 (s • K.normalizedLightConeDirection) v.val u.val := by
  rw [quarkLightConeProfile_def, quarkBilocal_translate W ρ ψ A f v u _ _
    ((s / 2) • K.normalizedLightConeDirection) (hW _ _ _) (hv _ _) (hu _ _),
    K.conj_exp_pPrime_mul_exp_p, ← add_smul, ← add_smul, neg_add_cancel, add_halves, zero_smul,
    mul_right_comm, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_comm s]

/-- Taking the spin adjoint and exchanging the hadron momenta and states conjugates and
reflects the profile. -/
theorem quarkLightConeProfile_swap (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp)) s =
      conj (quarkLightConeProfile W ρ ψ A f K v u (-s)) := by
  simp only [quarkLightConeProfile_def, K.normalizedLightConeDirection_swap, neg_div, neg_neg,
    MomentumEigenstate.val_cast, quarkBilocal_swap]

/-- A tempered distribution represents the light-cone profile by integration against
Schwartz test functions. -/
def RepresentsQuarkLightConeProfile (D : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun s => φ s * quarkLightConeProfile W ρ ψ A f K v u s) ∧
    D φ = ∫ s, φ s * quarkLightConeProfile W ρ ψ A f K v u s

/-- A representative pairs with every Schwartz test function by an integrable product. -/
theorem representsQuarkLightConeProfile_iff {D : 𝓢'(ℝ, ℂ)} :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u D ↔
      ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun s => φ s * quarkLightConeProfile W ρ ψ A f K v u s) ∧
        D φ = ∫ s, φ s * quarkLightConeProfile W ρ ψ A f K v u s := Iff.rfl

/-- A light-cone profile has at most one tempered representative. -/
theorem eq_of_representsQuarkLightConeProfile {D D' : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hD' : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D') : D = D' := by
  ext φ
  exact ((representsQuarkLightConeProfile_iff W ρ ψ A f K v u).1 hD φ).2.trans
    ((representsQuarkLightConeProfile_iff W ρ ψ A f K v u).1 hD' φ).2.symm

/-- An integrable profile is represented by its Mathlib `L¹` tempered distribution. -/
theorem representsQuarkLightConeProfile_of_integrable
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u
      (Lp.toTemperedDistribution ((memLp_one_iff_integrable.mpr h).toLp _)) := by
  apply (representsQuarkLightConeProfile_iff W ρ ψ A f K v u).2
  intro φ
  refine ⟨h.mul_of_top_right φ.memLp_top, Lp.toTemperedDistribution_apply _ _ |>.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [(memLp_one_iff_integrable.mpr h).coeFn_toLp] with s hs
  rw [hs, smul_eq_mul]

/-- The off-forward correlator as a tempered distribution in the momentum fraction.
The inverse Fourier transform is pulled back along `x ↦ x/(2π)`. In the pairing with a
test function this rescales its argument by `2π` and supplies the Jacobian `2π`,
leaving the prefactor `1/2` from the original measure `ds/(4π)`. -/
def quarkCorrelator (D : 𝓢'(ℝ, ℂ)) (_hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) :
    𝓢'(ℝ, ℂ) :=
  (2 : ℂ)⁻¹ • PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)))) (𝓕⁻ D)

/-- Pairing the inverse Fourier correlator with a test function rescales the test
argument by `2π` and applies the inverse Fourier transform before evaluating the profile. -/
theorem quarkCorrelator_def (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (2 : ℂ)⁻¹ * D (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ)) := (rfl)

/-- Pair the off-forward correlator with a Schwartz function of the momentum fraction.
The test function is integrated against the phase `exp(i x s)` before pairing with the
light-cone profile. -/
theorem quarkCorrelator_apply (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          quarkLightConeProfile W ρ ψ A f K v u s := by
  rw [quarkCorrelator_def, ((representsQuarkLightConeProfile_iff W ρ ψ A f K v u).1 hD _).2]
  simp only [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply, mul_assoc,
    integral_const_mul]
  ring

/-- Every plane-wave profile has a tempered representative, given by a Fourier-transformed
delta scaled by the wave amplitude. -/
theorem representsQuarkLightConeProfile_of_planeWave (c : ℂ) (x₀ : ℝ)
    (hw : ∀ s, quarkLightConeProfile W ρ ψ A f K v u s =
      c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    RepresentsQuarkLightConeProfile W ρ ψ A f K v u
      (c • 𝓕 (TemperedDistribution.delta (x₀ / (2 * Real.pi)))) := by
  apply (representsQuarkLightConeProfile_iff W ρ ψ A f K v u).2
  intro φ
  have hb : ∀ᵐ s ∂(volume : Measure ℝ), ‖c * Complex.exp (↑(-(x₀ * s)) * Complex.I)‖ ≤ ‖c‖ :=
    Filter.Eventually.of_forall fun s => by simp [Complex.norm_exp]
  refine ⟨?_, ?_⟩
  · simp_rw [hw]
    exact φ.integrable.mul_bdd (by fun_prop) hb
  · simp only [smul_apply, smul_eq_mul, TemperedDistribution.fourier_apply,
      TemperedDistribution.delta_apply, SchwartzMap.fourier_apply_div_two_pi, ← integral_const_mul,
      hw, mul_left_comm]

/-- A plane-wave profile with phase `exp(-i x₀ s)` gives a delta at `x₀` with half its
amplitude, by inverse Fourier inversion and the measure `ds/(4π)`. -/
theorem quarkCorrelator_of_planeWave (D : 𝓢'(ℝ, ℂ))
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (c : ℂ) (x₀ : ℝ)
    (hw : ∀ s, quarkLightConeProfile W ρ ψ A f K v u s =
      c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    quarkCorrelator W ρ ψ A f K v u D hD = ((2 : ℂ)⁻¹ * c) • TemperedDistribution.delta x₀ := by
  have he (φ : 𝓢(ℝ, ℂ)) :
      D φ = c * (𝓕 φ) (x₀ / (2 * Real.pi)) := by
    simp only [((representsQuarkLightConeProfile_iff W ρ ψ A f K v u).1 hD φ).2,
      SchwartzMap.fourier_apply_div_two_pi, hw, ← integral_const_mul,
      mul_left_comm]
  ext φ
  rw [quarkCorrelator_def, he, FourierTransform.fourier_fourierInv_eq]
  simp only [smul_apply, TemperedDistribution.delta_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0,
    smul_eq_mul]
  have hTwoPi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hTwoPi, mul_assoc]

variable (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))

/-- The ordinary function representing the off-forward correlator for an integrable profile: the
Fourier transform `momentumFractionFourier` of the profile, with the phase `exp(i x s)` and the
measure `ds/(4π)`. -/
def regularQuarkCorrelator (_h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (x : ℝ) : ℂ :=
  momentumFractionFourier (quarkLightConeProfile W ρ ψ A f K v u) x

/-- The off-forward quark correlator is the Fourier transform of its light-cone profile. -/
theorem regularQuarkCorrelator_def (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      momentumFractionFourier (quarkLightConeProfile W ρ ψ A f K v u) x := (rfl)

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem regularQuarkCorrelator_eq_integral (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkLightConeProfile W ρ ψ A f K v u s :=
  momentumFractionFourier_eq_integral _ x

/-- On an integrable profile the tempered correlator pairs with test functions by
integrating the ordinary Fourier correlator. -/
theorem quarkCorrelator_eq_integral_regularQuarkCorrelator
    (D : 𝓢'(ℝ, ℂ)) (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      ∫ x, φ x * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := -(2 * Real.pi)⁻¹ • innerₗ ℝ
  have hL (x s : ℝ) : L x s = -(2 * Real.pi)⁻¹ * (x * s) := by
    simp [L, mul_comm x s]
  have hphase (x s : ℝ) : 2 * Real.pi * (-L x s) = x * s := by
    rw [hL]
    field_simp [Real.pi_ne_zero]
  have hLc : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
    simp_rw [hL]
    fun_prop
  have hφ : Integrable (φ : ℝ → ℂ) := φ.integrable
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
    Real.continuous_fourierChar hLc hφ h
  simp only [VectorFourier.fourierIntegral, Circle.smul_def, Real.fourierChar_apply,
    hphase, LinearMap.flip_apply, smul_eq_mul] at hflip
  rw [quarkCorrelator_apply]
  simpa only [regularQuarkCorrelator_eq_integral, mul_left_comm, integral_const_mul] using
    congrArg (fun z : ℂ => (4 * (Real.pi : ℂ))⁻¹ * z) hflip

/-- Rescaling the spin insertion rescales the light-cone profile. -/
@[simp]
theorem quarkLightConeProfile_smul_spin (c : ℂ) (s : ℝ) :
    quarkLightConeProfile W ρ ψ (c • A) f K v u s =
      c * quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- The light-cone profile is additive in the spin insertion. -/
@[simp]
theorem quarkLightConeProfile_add_spin (A' : Module.End ℂ Dirac) (s : ℝ) :
    quarkLightConeProfile W ρ ψ (A + A') f K v u s =
      quarkLightConeProfile W ρ ψ A f K v u s + quarkLightConeProfile W ρ ψ A' f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Simultaneous gauge transformation of the link and quark fields preserves the profile. -/
@[simp]
theorem quarkLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (s : ℝ) :
    quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u s = quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Rescaling the spin insertion rescales the tempered correlator. -/
theorem quarkCorrelator_smul_spin (c : ℂ) {D Dc : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hc : RepresentsQuarkLightConeProfile W ρ ψ (c • A) f K v u Dc) :
    quarkCorrelator W ρ ψ (c • A) f K v u Dc hc =
      c • quarkCorrelator W ρ ψ A f K v u D hD := by
  ext φ
  simp only [smul_apply, smul_eq_mul, quarkCorrelator_apply, quarkLightConeProfile_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- The tempered correlator is additive in the spin insertion, for any representatives of the three
profiles. -/
theorem quarkCorrelator_add_spin {A' : Module.End ℂ Dirac} {D D' Ds : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hD' : RepresentsQuarkLightConeProfile W ρ ψ A' f K v u D')
    (hs : RepresentsQuarkLightConeProfile W ρ ψ (A + A') f K v u Ds) :
    quarkCorrelator W ρ ψ (A + A') f K v u Ds hs =
      quarkCorrelator W ρ ψ A f K v u D hD + quarkCorrelator W ρ ψ A' f K v u D' hD' := by
  rw [representsQuarkLightConeProfile_iff] at hD hD' hs
  have hadd (φ : 𝓢(ℝ, ℂ)) : Ds φ = D φ + D' φ := by
    simp only [(hs φ).2, (hD φ).2, (hD' φ).2, quarkLightConeProfile_add_spin, mul_add,
      integral_add (hD φ).1 (hD' φ).1]
  ext φ
  simp only [add_apply, quarkCorrelator_def, hadd, mul_add]

/-- Simultaneous gauge transformation of the link and quark fields preserves the tempered
correlator from any representatives of the two profiles. -/
theorem quarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) {D DΩ : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hΩ : RepresentsQuarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u DΩ) :
    quarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u DΩ hΩ = quarkCorrelator W ρ ψ A f K v u D hD := by
  ext φ
  simp only [quarkCorrelator_apply, quarkLightConeProfile_gaugeLink_smul]

/-- Swapping the states and taking the spin adjoint conjugates the tempered correlator
paired with the conjugated test function. -/
theorem quarkCorrelator_swap {D Ds : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D)
    (hDs : RepresentsQuarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp)) Ds) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap
        (u.cast (by simp)) (v.cast (by simp)) Ds hDs φ =
      conj (quarkCorrelator W ρ ψ A f K v u D hD
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  simp only [quarkCorrelator_apply, quarkLightConeProfile_swap, map_mul]
  congr 1
  · simp [map_ofNat]
  · apply integral_mul_conj_neg
    intro s
    rw [← integral_conj]
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_conj, Complex.ofReal_neg, neg_mul, Complex.conj_conj]

/-- Rescaling the spin insertion preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_smul_spin
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (c : ℂ) :
    Integrable (quarkLightConeProfile W ρ ψ (c • A) f K v u) := by
  convert h.const_mul c using 1
  funext s
  exact quarkLightConeProfile_smul_spin W ρ ψ A f K v u c s

/-- Rescaling the spin insertion rescales the momentum-space correlator. -/
@[simp]
theorem regularQuarkCorrelator_smul_spin (c : ℂ) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (c • A) f K v u
        (integrable_quarkLightConeProfile_smul_spin W ρ ψ A f K v u h c) x =
      c * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  have hP : quarkLightConeProfile W ρ ψ (c • A) f K v u =
      c • quarkLightConeProfile W ρ ψ A f K v u :=
    funext (quarkLightConeProfile_smul_spin W ρ ψ A f K v u c)
  simp only [regularQuarkCorrelator_def, hP, momentumFractionFourier_smul]

/-- The profile of a sum of two spin insertions with integrable profiles is integrable. -/
theorem integrable_quarkLightConeProfile_add_spin {A' : Module.End ℂ Dirac}
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (h' : Integrable (quarkLightConeProfile W ρ ψ A' f K v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (A + A') f K v u) :=
  (h.add h').congr (.of_forall fun s =>
    (quarkLightConeProfile_add_spin W ρ ψ A f K v u A' s).symm)

/-- The momentum-space correlator is additive in the spin insertion. -/
@[simp]
theorem regularQuarkCorrelator_add_spin {A' : Module.End ℂ Dirac}
    (h' : Integrable (quarkLightConeProfile W ρ ψ A' f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (A + A') f K v u
        (integrable_quarkLightConeProfile_add_spin W ρ ψ A f K v u h h') x =
      regularQuarkCorrelator W ρ ψ A f K v u h x +
        regularQuarkCorrelator W ρ ψ A' f K v u h' x := by
  have hP : quarkLightConeProfile W ρ ψ (A + A') f K v u =
      quarkLightConeProfile W ρ ψ A f K v u + quarkLightConeProfile W ρ ψ A' f K v u :=
    funext (quarkLightConeProfile_add_spin W ρ ψ A f K v u A')
  simp only [regularQuarkCorrelator_def, hP, momentumFractionFourier_add h h']

/-- A simultaneous gauge transformation preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_gaugeLink_smul
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u) := by
  convert h using 1
  funext s
  exact quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u Ω s

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem regularQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) :
    regularQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u (integrable_quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u h Ω) x =
      regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_eq_integral, quarkLightConeProfile_gaugeLink_smul]

/-- The exchanged profile with adjoint spin insertion is integrable. -/
theorem integrable_quarkLightConeProfile_swap
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp))) :=
  h.of_eq_conj_neg (quarkLightConeProfile_swap W ρ ψ A f K v u)

/-- Exchanging the incoming and outgoing momenta and states and taking the spin adjoint
conjugates the correlator at the same momentum fraction. -/
theorem regularQuarkCorrelator_swap (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp))
        (integrable_quarkLightConeProfile_swap W ρ ψ A f K v u h) x =
      conj (regularQuarkCorrelator W ρ ψ A f K v u h x) :=
  momentumFractionFourier_eq_conj_of_eq_conj_neg (quarkLightConeProfile_swap W ρ ψ A f K v u) x

section Forward

variable (w : MomentumEigenstate T K.p) (hp : K.p = K.pPrime)

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states, which may
differ in their spin, conjugates and reflects the profile. -/
theorem quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w s =
      conj (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u (-s)) := by
  rw [← quarkLightConeProfile_swap]
  simp only [quarkLightConeProfile_def, K.normalizedLightConeDirection_swap,
    MomentumEigenstate.val_cast]

/-- In a forward matrix element the profile with the adjoint spin insertion and exchanged states is
integrable. -/
theorem integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w) :=
  (integrable_quarkLightConeProfile_swap W ρ ψ A f K (w.cast hp) u h).congr
    (.of_forall fun s => by
      rw [quarkLightConeProfile_swap, quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime])

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states conjugates
the correlator. -/
theorem regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f K (u.cast hp) w
        (integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ A f K u w hp h) x =
      conj (regularQuarkCorrelator W ρ ψ A f K (w.cast hp) u h x) := by
  rw [← regularQuarkCorrelator_swap]
  simp only [regularQuarkCorrelator_eq_integral, quarkLightConeProfile_swap,
    quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime]

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states conjugates
the tempered correlator paired with the conjugated test function. -/
theorem quarkCorrelator_chiralAdjoint_of_p_eq_pPrime {D Ds : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K (w.cast hp) u D)
    (hDs : RepresentsQuarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w Ds)
    (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K (u.cast hp) w Ds hDs φ =
      conj (quarkCorrelator W ρ ψ A f K (w.cast hp) u D hD
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  have hDs' : RepresentsQuarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) ((w.cast hp).cast (by simp)) Ds := by
    simpa only [representsQuarkLightConeProfile_iff, quarkLightConeProfile_swap,
      quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime] using hDs
  rw [← quarkCorrelator_swap W ρ ψ A f K (w.cast hp) u hD hDs', quarkCorrelator_def,
    quarkCorrelator_def]

/-- In a forward matrix element between a state and itself, a self-adjoint spin insertion has a
real correlator. -/
theorem ofReal_re_regularQuarkCorrelator_of_p_eq_pPrime (hA : chiralAdjoint A = A)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (u.cast hp) u)) (x : ℝ) :
    ((regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x).re : ℂ) =
      regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x := by
  rw [← Complex.conj_eq_iff_re, ← regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime]
  simp only [hA]

end Forward

/-- The light-cone profile is the link-free pairing of the fields in light-cone gauge. -/
theorem quarkLightConeProfile_of_isAxialGauge (hW : W.IsAxialGauge K.n) (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
          (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkLightConeProfile_def, quarkBilocal_of_link_eq_one W ρ ψ A f
    (hW.apply_eq_one_of_sub_eq_smul (t := s * ⟪K.n, K.avgMomentum⟫ₘ⁻¹) ?_)]
  rw [K.normalizedLightConeDirection_def, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- In light-cone gauge, the link drops out of the tempered correlator's pairing. -/
theorem quarkCorrelator_apply_of_isAxialGauge (hW : W.IsAxialGauge K.n) {D : 𝓢'(ℝ, ℂ)}
    (hD : RepresentsQuarkLightConeProfile W ρ ψ A f K v u D) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
            QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
              (chiralBasis.coord i)⟫_ℂ := by
  simp only [quarkCorrelator_apply, quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- In light-cone gauge, the link drops out of the regular correlator's Fourier integrand. -/
theorem regularQuarkCorrelator_eq_integral_of_isAxialGauge (hW : W.IsAxialGauge K.n) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
          QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
            (chiralBasis.coord i)⟫_ℂ := by
  simp only [regularQuarkCorrelator_eq_integral,
    quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- The vector correlator in the original light-cone coordinate `z^-` along `n`.
The change of variables `s = (n · P) z^-` cancels the inverse momentum in `n̂` against the
Jacobian of the integral. -/
theorem regularQuarkCorrelator_vector_eq_integral
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u hV x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ (vectorSpinInsertion K.n) f (-(z / 2) • K.n) ((z / 2) • K.n)
            v.val u.val := by
  set pPlus := ⟪K.n, K.avgMomentum⟫ₘ with hpPlus
  have hp : 0 < pPlus := K.minkowskiProduct_n_avgMomentum_pos
  rw [regularQuarkCorrelator_eq_integral]
  simp only [quarkLightConeProfile_def]
  congr 1
  have hpℂ : (pPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hj (g : ℝ → ℂ) : (∫ s, g s) = (pPlus : ℂ) * ∫ z, g (pPlus * z) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)]
    simp only [Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [hj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hz : pPlus * z / 2 * pPlus⁻¹ = z / 2 := by
    field_simp [hp.ne']
  simp only [K.normalizedLightConeDirection_def, ← hpPlus, vectorSpinInsertion_smul,
    Complex.ofReal_inv, smul_smul, neg_mul, hz, quarkBilocal_smul_spin, mul_assoc]
  field_simp

/-- Exchanging the hadron momenta and states conjugates the vector correlator. -/
theorem regularQuarkCorrelator_vector_swap
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.swap.normalizedLightConeDirection) f K.swap
        (u.cast (by simp)) (v.cast (by simp))
        (by
          simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion]
          using integrable_quarkLightConeProfile_swap W ρ ψ
            (vectorSpinInsertion K.normalizedLightConeDirection) f K v u hV) x =
      conj (regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
        f K v u hV x) := by
  simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion] using
    regularQuarkCorrelator_swap W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K v u hV x

section Covariance

variable
    (spin : OffForwardKinematics 3 M → Module.End ℂ Dirac)
    (outgoing incoming : (p : Lorentz.Vector) → MomentumEigenstate T p)
    (hcov : ∀ (K₁ K₂ : OffForwardKinematics 3 M)
      (e : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
        (minkowskiQuadraticForm (d := 3))),
      e K₁.p = K₂.p → e K₁.pPrime = K₂.pPrime →
      e K₁.normalizedLightConeDirection = K₂.normalizedLightConeDirection →
      ∃ (U : H ≃ₗ[ℂ] H) (S : Dirac ≃ₗ[ℂ] Dirac),
        (∀ a b, W (e a) (e b) = W a b) ∧
        (∀ z w, ψ f (e z) (U w) = QuarkSpinor.endLift S.toLinearMap (ψ f z w)) ∧
        U (outgoing K₁.pPrime).val = (outgoing K₂.pPrime).val ∧
        U (incoming K₁.p).val = (incoming K₂.p).val ∧
        spin K₁ = chiralAdjoint S.toLinearMap * (spin K₂ * S.toLinearMap))

include hcov

/-- At fixed mass and scale, covariantly transported fields, link, external states and spin
insertion give the same light-cone profile at equal skewness and momentum transfer. The
spin insertion transforms by inverse congruence with the Dirac spin transformation. -/
theorem quarkLightConeProfile_factorsThrough_skewness_tMom :
    Function.FactorsThrough
      (fun L => quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro K₁ K₂ h
  obtain ⟨e, hp, hp', hn⟩ :=
    OffForwardKinematics.exists_isometryEquiv_of_skewness_eq_of_tMom_eq
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨U, S, hlink, hfield, hv, hu, hspin⟩ := hcov K₁ K₂ e hp hp' hn
  funext s
  simp only [quarkLightConeProfile_def]
  rw [← hn, ← map_smul, ← map_smul, ← hv, ← hu, hspin]
  rw [← quarkBilocal_endLift, quarkBilocal_def, quarkBilocal_def, hlink]
  exact quarkBilocalOfLink_congr_fields _ _ _ f _
    (fun i => by simp only [hfield, LinearMap.comp_apply])
    (fun i => by simp only [hfield, LinearMap.comp_apply])

/-- The tempered scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed mass and scale. -/
theorem quarkCorrelator_factorsThrough_skewness_tMom
    (D : OffForwardKinematics 3 M → 𝓢'(ℝ, ℂ))
    (hD : ∀ L, RepresentsQuarkLightConeProfile W ρ ψ (spin L) f L
      (outgoing L.pPrime) (incoming L.p) (D L)) :
    Function.FactorsThrough
      (fun L => quarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (D L) (hD L))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_skewness_tMom W ρ ψ f
    spin outgoing incoming hcov hEq
  ext φ
  simp only [quarkCorrelator_apply, hProfile]

/-- The ordinary scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed momentum fraction, mass and scale. -/
theorem regularQuarkCorrelator_factorsThrough_skewness_tMom
    (hInt : ∀ L : OffForwardKinematics 3 M,
      Integrable (quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))) (x : ℝ) :
    Function.FactorsThrough
      (fun L => regularQuarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (hInt L) x)
      (fun K₀ : OffForwardKinematics 3 M => (K₀.skewness, K₀.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_skewness_tMom W ρ ψ f
    spin outgoing incoming hcov hEq
  simp only [regularQuarkCorrelator_def, hProfile]

end Covariance

end EpsilonEridani.Particles.Parton.GPD
