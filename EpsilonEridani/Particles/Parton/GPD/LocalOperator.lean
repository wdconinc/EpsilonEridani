/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Derivative
public import EpsilonEridani.Mathematics.Analysis.Normed.Operator.LinearIsometryExtensions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Local covariant-derivative quark bilinears

The Taylor derivatives of a straight-link quark matrix element are local matrix elements
with covariant derivatives on the ket field. The derivative acts on the colour component
of the field, including the straight gauge link, before the Dirac pairing at the base
point. For the vector insertion along a null direction `n` normalized by `P · n = 1`,
these give the directional expressions used for the all-`n` contractions of the
spin-`k+1` operators. Such contractions are unaffected by symmetrization or terms
proportional to the metric.

At separated points, `quarkBilocalCovariantDeriv` is the straight-link bilocal with covariant
derivatives along any direction on the quark field at the right end of the link. The local
bilinears are its values at coincident points.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. 388 (2003) 41, §3.2 and §3.4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz.Vector Fermion Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate

variable {H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)

variable {Flavor : Type*} (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-! ### Bilocals with covariant derivatives -/

/-- The quark bilocal `ψ†(a) A 𝒲[a, b] D_w^k ψ(b)` with `k` covariant derivatives along `w` acting
on the quark field at `b`, between bra `v` and ket `u`. The spin endomorphism `A` represents
`γ⁰Γ`. -/
def quarkBilocalCovariantDeriv (w a b : Lorentz.Vector) (v u : H) (k : ℕ) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (((W.covariantDerivAlong ρ b w)^[k]
    (fun s => QuarkSpinor.endLift A (ψ f (b + s • w) u) (chiralBasis.coord i))) 0)⟫_ℂ

theorem quarkBilocalCovariantDeriv_def (w a b : Lorentz.Vector) (v u : H) (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v u k =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (((W.covariantDerivAlong ρ b w)^[k]
        (fun s => QuarkSpinor.endLift A (ψ f (b + s • w) u) (chiralBasis.coord i))) 0)⟫_ℂ := (rfl)

/-- With no derivatives this is the quark bilocal. -/
@[simp]
theorem quarkBilocalCovariantDeriv_zero (w a b : Lorentz.Vector) (v u : H) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v u 0 = quarkBilocal W ρ ψ A f a b v u := by
  simp only [quarkBilocalCovariantDeriv_def, quarkBilocal_def, quarkBilocalOfLink_def,
    quarkBilocalOfOperator_def, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Function.iterate_zero, id_eq, zero_smul, add_zero]

/-- The bilocal with one covariant derivative is additive in the spin insertion, for a quark field
whose transport to `b` is differentiable at `b` along `w`. -/
theorem quarkBilocalCovariantDeriv_add_spin (A' : Module.End ℂ Dirac) (w a b : Lorentz.Vector)
    (v u : H) (hd : ∀ ℓ : Module.Dual ℂ Dirac,
      DifferentiableAt ℝ (fun s : ℝ => ρ (W b (b + s • w)) (ψ f (b + s • w) u ℓ)) 0) :
    quarkBilocalCovariantDeriv W ρ ψ (A + A') f w a b v u 1 =
      quarkBilocalCovariantDeriv W ρ ψ A f w a b v u 1 +
        quarkBilocalCovariantDeriv W ρ ψ A' f w a b v u 1 := by
  have hadd (i) := W.covariantDerivAlong_add ρ b w
    (fun s => QuarkSpinor.endLift A (ψ f (b + s • w) u) (chiralBasis.coord i))
    (fun s => QuarkSpinor.endLift A' (ψ f (b + s • w) u) (chiralBasis.coord i)) 0
    (by simpa only [QuarkSpinor.endLift_apply, zero_smul, add_zero] using hd _)
    (by simpa only [QuarkSpinor.endLift_apply, zero_smul, add_zero] using hd _)
  simp only [quarkBilocalCovariantDeriv_def, Function.iterate_one, map_add, LinearMap.add_apply,
    hadd, inner_add_right, Finset.sum_add_distrib]

/-- Rescaling the spin insertion rescales the bilocal at every derivative order. -/
@[simp]
theorem quarkBilocalCovariantDeriv_smul_spin (c : ℂ) (w a b : Lorentz.Vector) (v u : H)
    (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ (c • A) f w a b v u k =
      c * quarkBilocalCovariantDeriv W ρ ψ A f w a b v u k := by
  simp only [quarkBilocalCovariantDeriv_def, map_smul, LinearMap.smul_apply,
    W.iterate_covariantDerivAlong_const_smul, inner_smul_right, Finset.mul_sum]

/-- The bilocal with covariant derivatives vanishes for the zero spin insertion. -/
@[simp]
theorem quarkBilocalCovariantDeriv_zero_spin (w a b : Lorentz.Vector) (v u : H) (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ 0 f w a b v u k = 0 := by
  simpa only [zero_smul, zero_mul] using
    quarkBilocalCovariantDeriv_smul_spin W ρ ψ 0 f 0 w a b v u k

/-- The bilocal with covariant derivatives is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalCovariantDeriv_smul_bra (c : ℂ) (w a b : Lorentz.Vector) (v u : H)
    (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b (c • v) u k =
      conj c * quarkBilocalCovariantDeriv W ρ ψ A f w a b v u k := by
  simp only [quarkBilocalCovariantDeriv_def, map_smul, LinearMap.smul_apply, inner_smul_left,
    Finset.mul_sum]

/-- The bilocal with covariant derivatives is linear in the ket. -/
@[simp]
theorem quarkBilocalCovariantDeriv_smul_ket (c : ℂ) (w a b : Lorentz.Vector) (v u : H)
    (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v (c • u) k =
      c * quarkBilocalCovariantDeriv W ρ ψ A f w a b v u k := by
  simp only [quarkBilocalCovariantDeriv_def, map_smul, LinearMap.smul_apply,
    W.iterate_covariantDerivAlong_const_smul, inner_smul_right, Finset.mul_sum]

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal with
any number of covariant derivatives. -/
@[simp]
theorem quarkBilocalCovariantDeriv_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (w a b : Lorentz.Vector) (v u : H) (k : ℕ) :
    quarkBilocalCovariantDeriv (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f w a b v u k = quarkBilocalCovariantDeriv W ρ ψ A f w a b v u k := by
  have hCov := W.iterate_covariantDerivAlong_smul ρ b w Ω
  simp only [quarkBilocalCovariantDeriv_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    hCov, zero_smul, add_zero, W.map_smul_apply_map_apply, LinearIsometryEquiv.inner_map_map]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- When the link and the fields obey translation covariance, shifting both endpoints gives the
relative translation phase of the outgoing and incoming states. -/
theorem quarkBilocalCovariantDeriv_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (w a b c : Lorentz.Vector)
    (k : ℕ)
    (hlink : ∀ x y, W (x + c) (y + c) = W x y)
    (hbra : ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) = ψ f a v.val)
    (hket : ∀ z, ψ f (z + c) (T (Multiplicative.ofAdd c) u.val) = ψ f z u.val) :
    quarkBilocalCovariantDeriv W ρ ψ A f w a b v.val u.val k =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocalCovariantDeriv W ρ ψ A f w (a + c) (b + c) v.val u.val k := by
  have hcov : W.covariantDerivAlong ρ (b + c) w = W.covariantDerivAlong ρ b w := by
    funext φ t
    simp only [TMD.GaugeLink.covariantDerivAlong_def, add_right_comm b c, hlink]
  have heq : quarkBilocalCovariantDeriv W ρ ψ A f w (a + c) (b + c)
      (T (Multiplicative.ofAdd c) v.val) (T (Multiplicative.ofAdd c) u.val) k =
      quarkBilocalCovariantDeriv W ρ ψ A f w a b v.val u.val k := by
    simp only [quarkBilocalCovariantDeriv_def, hcov, add_right_comm b c, hbra, hket, hlink]
  rw [v.property c, u.property c] at heq
  rw [← heq, quarkBilocalCovariantDeriv_smul_bra, quarkBilocalCovariantDeriv_smul_ket, mul_assoc]

/-! ### Local bilinears -/

/-- The local quark bilinear at `a`, with `k` right-acting covariant derivatives along `n`: the
bilocal `quarkBilocalCovariantDeriv` at coincident points. The spin insertion `A` acts on the ket
and the derivative is evaluated at the base point. The factor `i^k` used for the Mellin moments is
supplied separately. -/
def localCovariantBilinear (a n : Lorentz.Vector) (v u : H) (k : ℕ) : ℂ :=
  quarkBilocalCovariantDeriv W ρ ψ A f n a a v u k

/-- At coincident points the bilocal with covariant derivatives is the local quark bilinear. -/
@[simp]
theorem quarkBilocalCovariantDeriv_self (n a : Lorentz.Vector) (v u : H) (k : ℕ) :
    quarkBilocalCovariantDeriv W ρ ψ A f n a a v u k =
      localCovariantBilinear W ρ ψ A f a n v u k := (rfl)

/-- The local matrix element as the chiral spin-component pairing. -/
theorem localCovariantBilinear_def (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n v u k =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        ((W.covariantDerivAlong ρ a n)^[k]
          (fun t => QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0⟫_ℂ := by
  simp only [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_def, W.apply_self,
    map_one, LinearIsometryEquiv.coe_one, id_eq]

/-- With no derivative insertions, the local bilinear is the coincident-point quark bilinear. -/
@[simp]
theorem localCovariantBilinear_zero (a n : Lorentz.Vector) (v u : H) :
    localCovariantBilinear W ρ ψ A f a n v u 0 =
      GPD.quarkBilocal W ρ ψ A f a a v u := by
  rw [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_zero]

/-- A simultaneous gauge transformation of the link and quark fields preserves the local
bilinear with any number of covariant-derivative insertions. -/
@[simp]
theorem localCovariantBilinear_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a n v u k = localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_gaugeLink_smul]

/-- Rescaling the spin insertion rescales the local matrix element at every derivative order. -/
@[simp]
theorem localCovariantBilinear_smul_spin (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ (c • A) f a n v u k =
      c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_smul_spin]

/-- The local matrix element is conjugate-linear under rescaling of the bra. -/
@[simp]
theorem localCovariantBilinear_smul_bra (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n (c • v) u k =
      conj c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_smul_bra]

/-- The local matrix element is linear under rescaling of the ket. -/
@[simp]
theorem localCovariantBilinear_smul_ket (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n v (c • u) k =
      c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [← quarkBilocalCovariantDeriv_self, quarkBilocalCovariantDeriv_smul_ket]

/-- The Taylor derivative of the straight-link bilocal, with the bra kept at the base point,
is the local bilinear with `k` covariant derivatives on the ket. -/
theorem iteratedDeriv_quarkBilocal_zero_eq_localCovariantBilinear
    (a n : Lorentz.Vector) (v u : H) (k : ℕ)
    (h : ∀ i, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0) :
    iteratedDeriv k (fun t : ℝ => GPD.quarkBilocal W ρ ψ A f a (a + t • n) v u) 0 =
      localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def, GPD.quarkBilocalOfOperator_def,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, localCovariantBilinear_def]
  have hTransport := W.iteratedDeriv_map_apply_add_smul_zero_eq_iterate_covariantDerivAlong ρ a n
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.inner ℂ (h i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPairing :=
    ((innerSL ℂ (ψ f a v (chiralBasis.coord i))).restrictScalars ℝ).iteratedDeriv_comp_left
      (h i) le_rfl
  simp only [ContinuousLinearMap.coe_restrictScalars', coe_innerSL_apply, Function.comp_def]
    at hPairing
  rw [hPairing, hTransport]

end EpsilonEridani.Particles.Parton.GPD
