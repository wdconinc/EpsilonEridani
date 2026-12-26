/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
public import EpsilonEridani.Mathematics.Algebra.Order.Ring.AbsExtensions
public import EpsilonEridani.Particles.OnShellPair
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
public import Mathlib.Analysis.Complex.Exponential
import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Off-forward kinematics and the minimal momentum transfer

A generalized parton distribution is a function of the momentum fraction `x`, the skewness `ξ`
and the invariant momentum transfer `t` of an elastic hadron transition `h(p) → h(p')`. This
module defines the hadron-side variables and proves the kinematic constraint that ties `ξ` to
`t`.

The data (`OffForwardKinematics d M`) are two on-shell momenta `p`, `p'` of a hadron of mass `M`
in `d + 1`-dimensional Minkowski space (an `EpsilonEridani.Particles.OnShellPair d M`, which it
extends) and a light-like vector `n`; the plus-component of a momentum `a` is `a⁺ = ⟪n, a⟫ₘ`,
and both hadrons carry positive plus-momentum. The derived variables are

* the average momentum `P = (p + p') / 2` and the momentum transfer `Δ = p' - p`, with the
  invariant `tMom = t = Δ²`, inherited from `OnShellPair` together with the pairings
  `P · Δ = 0`, `P² = M² - t / 4`, `p · p' = M² - t / 2`, `p · Δ = -t / 2` and `p' · Δ = t / 2`,
* the skewness `ξ = -Δ⁺ / (2 P⁺)`, so that `p⁺ = (1 + ξ) P⁺` and `p'⁺ = (1 - ξ) P⁺`.

A parton carrying the average-frame momentum fraction `x` carries the fraction
`momentumFractionIn x ξ = (x + ξ) / (1 + ξ)` of the incoming hadron and the fraction
`momentumFractionOut x ξ = (x - ξ) / (1 - ξ)` of the outgoing one: the denominators are the
plus-momentum ratios of `OffForwardKinematics.minkowskiProduct_n_p_eq` and
`OffForwardKinematics.minkowskiProduct_n_pPrime_eq`, and `tendsto_momentumFractionOut_nhdsGT`
is the boundary behaviour `x_out → 0⁺` as `x → ξ⁺`.

The Minkowski pairings among these vectors are stated once, with the arguments in the order
`n`, `P`, `p`, `p'`, `Δ`, `w` (for instance `OnShellPair.minkowskiProduct_p_delta_eq` and
`minkowskiProduct_delta_deltaOrthN_eq`); the other order follows from
`Lorentz.Vector.minkowskiProduct_symm`. Since `simp` cannot reorient a pairing, these one-sided
pairings are rewrite lemmas, not `@[simp]`. The exceptions are the squares, such as
`⟪P, P⟫ₘ = M² - t / 4`, the pairing `P · Δ = 0`, and the normalized light-cone pairings
`n̂ · P = 1`, `n̂ · p = 1 + ξ`, `n̂ · p' = 1 - ξ` and `Δ · n̂ = -2ξ`. These are `@[simp]`.
The pairings of `n̂` with `P`, `p` and `p'`, and of `P` with `Δ`, are stated in both orders.
`Δ · n̂ = -2ξ` is stated with the transfer first.

The main results are:

* `OffForwardKinematics.abs_skewness_lt_one`: positivity of both plus-momenta gives `|ξ| < 1`.
* `OffForwardKinematics.minkowskiProduct_deltaOrthN_self_eq`: the covariant form of
  `t = -(4 ξ² M² + Δ⊥²) / (1 - ξ²)`, namely `⟪w, w⟫ₘ = (1 - ξ²) t + 4 ξ² M²` for the vector
  `w = deltaOrthN = Δ + 2 ξ P`. This vector is orthogonal to `n` but in general not to `P`, so it
  is not the transverse momentum transfer itself; only its Minkowski square is, `⟪w, w⟫ₘ = -Δ⊥²`
  in a light-cone frame adapted to `n` in which `P` has no transverse component.
* `OffForwardKinematics.tMom_le_tZero`: the bound `t ≤ t₀(ξ) = -4 ξ² M² / (1 - ξ²) ≤ 0`, and
  `OffForwardKinematics.tMom_neg`: `t < 0` at non-zero mass and skewness.
* `OffForwardKinematics.range_skewness_tMom`: in at least two spatial dimensions the set of
  attainable pairs `(ξ, t)` is exactly `physicalRegion M = {(ξ, t) | |ξ| < 1 ∧ t ≤ t₀(ξ)}`; in
  particular `t₀(ξ)` is attained (`isGreatest_tZero`), and the region is non-empty.

`OffForwardKinematics.normalizedLightConeDirection` gives the direction with `P · n̂ = 1`
used to parametrize light-cone separations. Exchanging the hadrons via
`OffForwardKinematics.swap` negates the skewness and preserves `t` and `n̂`.

The bound `t ≤ t₀(ξ)` is why `|t|` cannot be taken to zero at non-zero skewness, and hence why
the impact-parameter interpretation of a generalized parton distribution is clean only at
`ξ = 0`.

The variables `skewness` and `tMom` are the arguments `ξ` and `t` of the GPDs `GPD.Gpd` and
`GPD.Model.H` (variables `(x, ξ, t)`) of `EpsilonEridani.Particles.Parton.GPD.Basic`, in the same
namespace, and `physicalRegion M` is the domain over which those two arguments are to be read.
`abs_skewness_lt_one` is the kinematic fact that physical skewness lies in `|ξ| < 1`; for
`|ξ| > 1`, `Assumptions.skewnessBound` asks the GPDs to vanish.

The skewness here is the light-cone variable of the hadronic transition alone. The variable
`ExclKinematics.xiSkew` of `EpsilonEridani.QFT.Scattering.DIS.Exclusive.Kinematics.Basic` is a
different invariant, built from the photon momenta of the exclusive process.

The bridge to the light-front components of
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront` is stated in the
`OffForwardKinematics` namespace: `OffForwardKinematics.ofLightFrontMomenta` is the off-forward
kinematics of two on-shell hadron momenta with positive plus components along the light-like
direction `ofLightFront 0 1 0` that defines them, whose pairings are the light-front plus
components (`OffForwardKinematics.minkowskiProduct_n_ofLightFrontMomenta`), and, for a
light-like direction with `⟪n, q⟫ₘ = c q⁺` (equivalently `n = ofLightFront 0 c 0`,
`EpsilonEridani.LightFront.minkowskiProduct_eq_mul_plusComponent_forall_iff`), the scale times
`P⁺` is positive (`OffForwardKinematics.scale_mul_plusComponent_avgMomentum_pos`), so the scale is
non-zero
(`OffForwardKinematics.scale_ne_zero_of_minkowskiProduct_n_eq_mul_plusComponent`), the average
momentum has non-zero plus component (`OffForwardKinematics.plusComponent_avgMomentum_ne_zero`)
and the vector `w = Δ + 2 ξ P` has vanishing plus component
(`OffForwardKinematics.plusComponent_deltaOrthN_eq_zero`).

## References

* X. Ji, *Deeply virtual Compton scattering*, Phys. Rev. D **55** (1997) 7114
  (arXiv:hep-ph/9609381).
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41
  (arXiv:hep-ph/0307382), §3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

open Lorentz Lorentz.Vector
open scoped InnerProductSpace ComplexConjugate

/-- The minimal momentum transfer `t₀(ξ) = -4 ξ² M² / (1 - ξ²)` of an elastic transition of a
hadron of mass `M` at skewness `ξ`. For `|ξ| < 1` and in at least two spatial dimensions it is
the largest value of `t` (the smallest value of `|t|`) compatible with the kinematics, see
`OffForwardKinematics.isGreatest_tZero`. -/
def tZero (M ξ : ℝ) : ℝ := -4 * ξ ^ 2 * M ^ 2 / (1 - ξ ^ 2)

lemma tZero_def (M ξ : ℝ) : tZero M ξ = -4 * ξ ^ 2 * M ^ 2 / (1 - ξ ^ 2) := (rfl)

@[simp]
lemma tZero_zero_right (M : ℝ) : tZero M 0 = 0 := by
  simp [tZero]

@[simp]
lemma tZero_neg_right (M ξ : ℝ) : tZero M (-ξ) = tZero M ξ := by
  simp [tZero]

@[simp]
lemma tZero_zero_left (ξ : ℝ) : tZero 0 ξ = 0 := by
  simp [tZero]

@[simp]
lemma tZero_neg_left (M ξ : ℝ) : tZero (-M) ξ = tZero M ξ := by
  simp [tZero]

/-- The minimal momentum transfer is non-positive in the physical range `|ξ| < 1`. -/
lemma tZero_nonpos (M : ℝ) {ξ : ℝ} (hξ : |ξ| < 1) : tZero M ξ ≤ 0 := by
  have h : 0 < 1 - ξ ^ 2 := one_sub_sq_pos hξ
  rw [tZero]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (ξ * M)]) h.le

/-- At non-zero mass and non-zero skewness `|ξ| < 1` the minimal momentum transfer is negative,
`t₀(ξ) < 0`. -/
lemma tZero_neg {M ξ : ℝ} (hM : M ≠ 0) (hξ0 : ξ ≠ 0) (hξ : |ξ| < 1) : tZero M ξ < 0 := by
  have h : 0 < 1 - ξ ^ 2 := one_sub_sq_pos hξ
  have hξM : 0 < ξ ^ 2 * M ^ 2 := by positivity
  rw [tZero_def]
  exact div_neg_of_neg_of_pos (by linarith) h

/-- For `|ξ| < 1`, `t ≤ t₀(ξ)` is equivalent to `(1 - ξ²) t + 4 ξ² M² ≤ 0`. -/
lemma le_tZero_iff (M : ℝ) {ξ : ℝ} (hξ : |ξ| < 1) (t : ℝ) :
    t ≤ tZero M ξ ↔ (1 - ξ ^ 2) * t + 4 * ξ ^ 2 * M ^ 2 ≤ 0 := by
  have h : 0 < 1 - ξ ^ 2 := one_sub_sq_pos hξ
  simp only [tZero_def M ξ, le_div_iff₀ h]
  constructor <;> intro h' <;> linarith

/-- For `|ξ| < 1`, `t < t₀(ξ)` is equivalent to `(1 - ξ²) t + 4 ξ² M² < 0`. -/
lemma lt_tZero_iff (M : ℝ) {ξ : ℝ} (hξ : |ξ| < 1) (t : ℝ) :
    t < tZero M ξ ↔ (1 - ξ ^ 2) * t + 4 * ξ ^ 2 * M ^ 2 < 0 := by
  simp only [tZero_def M ξ, lt_div_iff₀ (one_sub_sq_pos hξ)]
  constructor <;> intro h' <;> linarith

/-- The physical region of the off-forward variables `(ξ, t)` for a hadron of mass `M`: the
skewness satisfies `|ξ| < 1` and the momentum transfer satisfies `t ≤ t₀(ξ)`. In at least two
spatial dimensions it is exactly the set of attainable pairs
(`OffForwardKinematics.range_skewness_tMom`). -/
def physicalRegion (M : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 1 ∧ q.2 ≤ tZero M q.1}

@[simp]
lemma mem_physicalRegion_iff (M : ℝ) (q : ℝ × ℝ) :
    q ∈ physicalRegion M ↔ |q.1| < 1 ∧ q.2 ≤ tZero M q.1 := Iff.rfl

lemma physicalRegion_nonempty (M : ℝ) : (physicalRegion M).Nonempty :=
  ⟨0, by simp⟩

/-- Off-forward kinematics of the elastic transition `h(p) → h(p')` of a hadron of mass `M` in
`d + 1`-dimensional Minkowski space, together with the light-like direction `n` that defines
plus-momenta `a⁺ = ⟪n, a⟫ₘ`. Both hadrons are on their mass shell and carry positive
plus-momentum. -/
@[ext]
structure OffForwardKinematics (d : ℕ) (M : ℝ) extends OnShellPair d M where
  /-- The light-like direction defining plus-momenta. -/
  n : Vector d
  /-- The direction `n` is light-like. -/
  minkowskiProduct_n_self : ⟪n, n⟫ₘ = 0
  /-- The incoming hadron has positive plus-momentum. -/
  minkowskiProduct_n_p_pos : 0 < ⟪n, p⟫ₘ
  /-- The outgoing hadron has positive plus-momentum. -/
  minkowskiProduct_n_pPrime_pos : 0 < ⟪n, pPrime⟫ₘ

namespace OffForwardKinematics

open OnShellPair

attribute [simp] minkowskiProduct_n_self

variable {d : ℕ} {M : ℝ} (K : OffForwardKinematics d M)

/-- The skewness `ξ = -Δ⁺ / (2 P⁺)`, with plus-components taken along `n`. -/
def skewness : ℝ := -⟪K.n, K.delta⟫ₘ / (2 * ⟪K.n, K.avgMomentum⟫ₘ)

lemma skewness_def : K.skewness = -⟪K.n, K.delta⟫ₘ / (2 * ⟪K.n, K.avgMomentum⟫ₘ) := (rfl)

/-- The momentum transfer made orthogonal to `n` along `P`, `w = Δ + 2 ξ P`, which has vanishing
plus-component (`minkowskiProduct_n_deltaOrthN_eq_zero`). It is in general not orthogonal to `P`
(`minkowskiProduct_avgMomentum_deltaOrthN_eq`), so it is not the transverse momentum transfer
`Δ⊥`; its Minkowski square is `-Δ⊥²` in a light-cone frame adapted to `n` in which `P` has no
transverse component. -/
def deltaOrthN : Vector d := K.delta + (2 * K.skewness) • K.avgMomentum

lemma deltaOrthN_def : K.deltaOrthN = K.delta + (2 * K.skewness) • K.avgMomentum :=
  (rfl)

lemma minkowskiProduct_n_avgMomentum_eq :
    ⟪K.n, K.avgMomentum⟫ₘ = (⟪K.n, K.p⟫ₘ + ⟪K.n, K.pPrime⟫ₘ) / 2 := by
  simp only [avgMomentum_def, map_smul, map_add, smul_eq_mul]
  ring

/-- The average hadron momentum has positive plus-momentum. -/
lemma minkowskiProduct_n_avgMomentum_pos : 0 < ⟪K.n, K.avgMomentum⟫ₘ := by
  rw [minkowskiProduct_n_avgMomentum_eq]
  linarith [K.minkowskiProduct_n_p_pos, K.minkowskiProduct_n_pPrime_pos]

/-- The light-like direction is non-zero, since it gives the hadrons non-zero plus-momentum. -/
lemma n_ne_zero : K.n ≠ 0 := by
  intro hn
  have h := K.minkowskiProduct_n_p_pos
  simp [hn] at h

/-- The light-like direction rescaled to satisfy `n̂ · P = 1`. Null separation along this
direction is parametrized by its pairing with the average momentum. -/
def normalizedLightConeDirection : Vector d :=
  ⟪K.n, K.avgMomentum⟫ₘ⁻¹ • K.n

lemma normalizedLightConeDirection_def :
    K.normalizedLightConeDirection = ⟪K.n, K.avgMomentum⟫ₘ⁻¹ • K.n := (rfl)

@[simp]
lemma minkowskiProduct_normalizedLightConeDirection_self :
    ⟪K.normalizedLightConeDirection, K.normalizedLightConeDirection⟫ₘ = 0 := by
  simp [normalizedLightConeDirection_def]

@[simp]
lemma minkowskiProduct_normalizedLightConeDirection_avgMomentum :
    ⟪K.normalizedLightConeDirection, K.avgMomentum⟫ₘ = 1 := by
  rw [normalizedLightConeDirection_def, map_smul, _root_.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ K.minkowskiProduct_n_avgMomentum_pos.ne']

@[simp]
lemma minkowskiProduct_avgMomentum_normalizedLightConeDirection :
    ⟪K.avgMomentum, K.normalizedLightConeDirection⟫ₘ = 1 :=
  (minkowskiProduct_symm _ _).trans K.minkowskiProduct_normalizedLightConeDirection_avgMomentum

/-- Rescaling the light-like direction at fixed average momentum gives the same
normalized direction. -/
lemma normalizedLightConeDirection_eq_of_n_eq_smul_of_avgMomentum_eq
    {K' : OffForwardKinematics d M} {c : ℝ}
    (hn : K'.n = c • K.n) (hP : K'.avgMomentum = K.avgMomentum) :
    K'.normalizedLightConeDirection = K.normalizedLightConeDirection := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact K'.n_ne_zero (by simpa using hn)
  rw [normalizedLightConeDirection_def, normalizedLightConeDirection_def, hn, hP]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp [hc, K.minkowskiProduct_n_avgMomentum_pos.ne']

/-- Exchange the initial and final hadrons while keeping the light-like direction fixed. -/
def swap : OffForwardKinematics d M where
  toOnShellPair := K.toOnShellPair.swap
  n := K.n
  minkowskiProduct_n_self := K.minkowskiProduct_n_self
  minkowskiProduct_n_p_pos := by simpa using K.minkowskiProduct_n_pPrime_pos
  minkowskiProduct_n_pPrime_pos := by simpa using K.minkowskiProduct_n_p_pos

@[simp] lemma toOnShellPair_swap : K.swap.toOnShellPair = K.toOnShellPair.swap := (rfl)
@[simp] lemma n_swap : K.swap.n = K.n := (rfl)

@[simp]
lemma swap_swap : K.swap.swap = K := by
  ext <;> simp

@[simp]
lemma skewness_swap : K.swap.skewness = -K.skewness := by
  simp [skewness_def, neg_div]

@[simp]
lemma normalizedLightConeDirection_swap :
    K.swap.normalizedLightConeDirection = K.normalizedLightConeDirection := by
  simp [normalizedLightConeDirection_def]

/-- The skewness in terms of the two plus-momenta, `ξ = (p⁺ - p'⁺) / (p⁺ + p'⁺)`. -/
lemma skewness_eq_div :
    K.skewness = (⟪K.n, K.p⟫ₘ - ⟪K.n, K.pPrime⟫ₘ) / (⟪K.n, K.p⟫ₘ + ⟪K.n, K.pPrime⟫ₘ) := by
  simp only [skewness_def, minkowskiProduct_n_avgMomentum_eq, delta_def, map_sub, neg_sub,
    mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]

/-- Forward kinematics have zero skewness. -/
lemma skewness_eq_zero_of_p_eq_pPrime (h : K.p = K.pPrime) : K.skewness = 0 := by
  rw [skewness_eq_div, h, sub_self, zero_div]

/-- The incoming plus-momentum is `p⁺ = (1 + ξ) P⁺`. -/
lemma minkowskiProduct_n_p_eq : ⟪K.n, K.p⟫ₘ = (1 + K.skewness) * ⟪K.n, K.avgMomentum⟫ₘ := by
  have h : ⟪K.n, K.p⟫ₘ + ⟪K.n, K.pPrime⟫ₘ ≠ 0 :=
    (add_pos K.minkowskiProduct_n_p_pos K.minkowskiProduct_n_pPrime_pos).ne'
  simp only [skewness_eq_div, minkowskiProduct_n_avgMomentum_eq]
  field_simp
  ring

/-- The outgoing plus-momentum is `p'⁺ = (1 - ξ) P⁺`. -/
lemma minkowskiProduct_n_pPrime_eq :
    ⟪K.n, K.pPrime⟫ₘ = (1 - K.skewness) * ⟪K.n, K.avgMomentum⟫ₘ := by
  have h : ⟪K.n, K.p⟫ₘ + ⟪K.n, K.pPrime⟫ₘ ≠ 0 :=
    (add_pos K.minkowskiProduct_n_p_pos K.minkowskiProduct_n_pPrime_pos).ne'
  simp only [skewness_eq_div, minkowskiProduct_n_avgMomentum_eq]
  field_simp
  ring

/-- The normalized light-cone component of the incoming momentum is `1 + ξ`. -/
@[simp]
lemma minkowskiProduct_normalizedLightConeDirection_p_eq :
    ⟪K.normalizedLightConeDirection, K.p⟫ₘ = 1 + K.skewness := by
  simp only [normalizedLightConeDirection_def, map_smul, _root_.smul_apply, smul_eq_mul,
    minkowskiProduct_n_p_eq]
  field_simp [K.minkowskiProduct_n_avgMomentum_pos.ne']

@[simp]
lemma minkowskiProduct_p_normalizedLightConeDirection_eq :
    ⟪K.p, K.normalizedLightConeDirection⟫ₘ = 1 + K.skewness :=
  (minkowskiProduct_symm _ _).trans K.minkowskiProduct_normalizedLightConeDirection_p_eq

/-- The normalized light-cone component of the outgoing momentum is `1 - ξ`. -/
@[simp]
lemma minkowskiProduct_normalizedLightConeDirection_pPrime_eq :
    ⟪K.normalizedLightConeDirection, K.pPrime⟫ₘ = 1 - K.skewness := by
  simp only [normalizedLightConeDirection_def, map_smul, _root_.smul_apply, smul_eq_mul,
    minkowskiProduct_n_pPrime_eq]
  field_simp [K.minkowskiProduct_n_avgMomentum_pos.ne']

@[simp]
lemma minkowskiProduct_pPrime_normalizedLightConeDirection_eq :
    ⟪K.pPrime, K.normalizedLightConeDirection⟫ₘ = 1 - K.skewness :=
  (minkowskiProduct_symm _ _).trans K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq

/-- The relative phase of the outgoing and incoming states under a translation by half the
light-cone separation `s n̂` is `exp(i ξ s)`. -/
lemma conj_exp_pPrime_mul_exp_p (s : ℝ) :
    conj (Complex.exp (↑⟪K.pPrime, (s / 2) • K.normalizedLightConeDirection⟫ₘ * Complex.I)) *
      Complex.exp (↑⟪K.p, (s / 2) • K.normalizedLightConeDirection⟫ₘ * Complex.I) =
      Complex.exp (↑(K.skewness * s) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_smul, smul_eq_mul, K.minkowskiProduct_pPrime_normalizedLightConeDirection_eq,
    K.minkowskiProduct_p_normalizedLightConeDirection_eq, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf

/-- Positivity of both plus-momenta bounds the skewness: `|ξ| < 1`. -/
lemma abs_skewness_lt_one : |K.skewness| < 1 := by
  rw [skewness_eq_div]
  exact abs_sub_div_add_lt_one K.minkowskiProduct_n_p_pos K.minkowskiProduct_n_pPrime_pos

/-- The factor `1 - ξ²` is nonzero also after casting to complex scalars. -/
lemma one_sub_ofReal_skewness_sq_ne_zero :
    1 - (K.skewness : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (one_sub_sq_pos K.abs_skewness_lt_one).ne'

/-- The plus-component of the momentum transfer is `Δ⁺ = -2 ξ P⁺`. -/
lemma minkowskiProduct_n_delta_eq :
    ⟪K.n, K.delta⟫ₘ = -(2 * K.skewness) * ⟪K.n, K.avgMomentum⟫ₘ := by
  have h : ⟪K.n, K.avgMomentum⟫ₘ ≠ 0 := K.minkowskiProduct_n_avgMomentum_pos.ne'
  rw [skewness_def]
  field_simp

/-- The transfer paired with the normalized null direction is minus twice the skewness. -/
@[simp]
lemma minkowskiProduct_delta_normalizedLightConeDirection_eq :
    ⟪K.delta, K.normalizedLightConeDirection⟫ₘ = -2 * K.skewness := by
  rw [minkowskiProduct_symm, K.delta_def, map_sub,
    K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq,
    K.minkowskiProduct_normalizedLightConeDirection_p_eq]
  ring

/-- The vector `w = Δ + 2 ξ P` has vanishing plus-component. -/
lemma minkowskiProduct_n_deltaOrthN_eq_zero : ⟪K.n, K.deltaOrthN⟫ₘ = 0 := by
  simp only [deltaOrthN_def, map_add, map_smul, smul_eq_mul, minkowskiProduct_n_delta_eq]
  ring

/-- The covariant form of `t = -(4 ξ² M² + Δ⊥²) / (1 - ξ²)`: for `w = Δ + 2 ξ P`,
`⟪w, w⟫ₘ = (1 - ξ²) t + 4 ξ² M²`. -/
@[simp]
lemma minkowskiProduct_deltaOrthN_self_eq :
    ⟪K.deltaOrthN, K.deltaOrthN⟫ₘ =
      (1 - K.skewness ^ 2) * K.tMom + 4 * K.skewness ^ 2 * M ^ 2 := by
  simp only [deltaOrthN_def, minkowskiProduct_add_self, minkowskiProduct_smul_self,
    K.minkowskiProduct_avgMomentum_self_eq]
  simp only [map_smul, smul_eq_mul, K.minkowskiProduct_delta_avgMomentum_eq_zero, tMom_def]
  ring

/-- The average momentum paired with the vector `w = Δ + 2 ξ P` is `⟪P, w⟫ₘ = 2 ξ (M² - t / 4)`,
which is in general non-zero, so `w` is not orthogonal to `P`. -/
lemma minkowskiProduct_avgMomentum_deltaOrthN_eq :
    ⟪K.avgMomentum, K.deltaOrthN⟫ₘ = 2 * K.skewness * (M ^ 2 - K.tMom / 4) := by
  simp only [deltaOrthN_def, map_add, map_smul, smul_eq_mul,
    K.minkowskiProduct_avgMomentum_delta_eq_zero, K.minkowskiProduct_avgMomentum_self_eq]
  ring

/-- The momentum transfer paired with the vector `w = Δ + 2 ξ P` is `⟪Δ, w⟫ₘ = t`. -/
lemma minkowskiProduct_delta_deltaOrthN_eq : ⟪K.delta, K.deltaOrthN⟫ₘ = K.tMom := by
  simp only [deltaOrthN_def, map_add, map_smul, smul_eq_mul,
    K.minkowskiProduct_delta_avgMomentum_eq_zero, tMom_def]
  ring

/-- The momentum transfer is bounded by the minimal momentum transfer, `t ≤ t₀(ξ)`. -/
theorem tMom_le_tZero : K.tMom ≤ tZero M K.skewness := by
  simp only [le_tZero_iff M K.abs_skewness_lt_one K.tMom,
    ← minkowskiProduct_deltaOrthN_self_eq]
  exact K.deltaOrthN.minkowskiProduct_self_nonpos_of_causal_of_orthogonal
    K.minkowskiProduct_n_self.ge K.n_ne_zero K.minkowskiProduct_n_deltaOrthN_eq_zero

/-- The momentum transfer of an elastic transition is non-positive, `t ≤ 0`. -/
lemma tMom_nonpos : K.tMom ≤ 0 :=
  K.tMom_le_tZero.trans (tZero_nonpos M K.abs_skewness_lt_one)

/-- At non-zero mass and non-zero skewness the momentum transfer is negative, `t < 0`: `|t|`
cannot be taken to zero. -/
lemma tMom_neg (hM : M ≠ 0) (hξ : K.skewness ≠ 0) : K.tMom < 0 :=
  K.tMom_le_tZero.trans_lt (tZero_neg hM hξ K.abs_skewness_lt_one)

/-- At minimum transfer the vector `Δ + 2 ξ P` is along the normalized light-cone direction.
Its coefficient is fixed by pairing with the average momentum `P`. -/
theorem deltaOrthN_eq_smul_normalizedLightConeDirection_of_tMom_eq_tZero
    (ht : K.tMom = tZero M K.skewness) :
    K.deltaOrthN = (2 * K.skewness * (M ^ 2 - K.tMom / 4)) • K.normalizedLightConeDirection := by
  have hpos := one_sub_sq_pos K.abs_skewness_lt_one
  have hw : ⟪K.deltaOrthN, K.deltaOrthN⟫ₘ = 0 := by
    rw [K.minkowskiProduct_deltaOrthN_self_eq, ht, tZero_def]
    field_simp [hpos.ne']
    ring
  have hn : ⟪K.deltaOrthN, K.normalizedLightConeDirection⟫ₘ = 0 := by
    rw [minkowskiProduct_symm, normalizedLightConeDirection_def, map_smul,
      _root_.smul_apply, smul_eq_mul, K.minkowskiProduct_n_deltaOrthN_eq_zero, mul_zero]
  -- The sum `P + n̂` is timelike even when the average momentum is null.
  have hP : 0 < ⟪K.avgMomentum + K.normalizedLightConeDirection,
      K.avgMomentum + K.normalizedLightConeDirection⟫ₘ := by
    rw [minkowskiProduct_add_self, K.minkowskiProduct_avgMomentum_self_eq,
      K.minkowskiProduct_avgMomentum_normalizedLightConeDirection,
      K.minkowskiProduct_normalizedLightConeDirection_self]
    linarith [sq_nonneg M, K.tMom_nonpos]
  apply sub_eq_zero.mp
  apply eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal hP
  · rw [minkowskiProduct_sub_self, minkowskiProduct_smul_self, hw,
      K.minkowskiProduct_normalizedLightConeDirection_self]
    simp [map_smul, smul_eq_mul, hn]
  · have hn' := (minkowskiProduct_symm K.normalizedLightConeDirection K.deltaOrthN).trans hn
    simp only [map_add, _root_.add_apply, map_sub, map_smul, smul_eq_mul,
      minkowskiProduct_avgMomentum_deltaOrthN_eq,
      minkowskiProduct_avgMomentum_normalizedLightConeDirection, hn',
      minkowskiProduct_normalizedLightConeDirection_self, add_zero, mul_one, sub_self]

/-- At minimum transfer the weighted difference of the hadron momenta is collinear
with the normalized light-cone direction. -/
lemma one_add_skewness_smul_pPrime_sub_one_sub_skewness_smul_p_of_tMom_eq_tZero
    (ht : K.tMom = tZero M K.skewness) :
    (1 + K.skewness) • K.pPrime - (1 - K.skewness) • K.p =
      (2 * K.skewness * (M ^ 2 - K.tMom / 4)) • K.normalizedLightConeDirection := by
  rw [← K.deltaOrthN_eq_smul_normalizedLightConeDirection_of_tMom_eq_tZero ht,
    K.deltaOrthN_def, K.delta_def, K.avgMomentum_def]
  module

/-- At minimum transfer the average momentum square `M² - t/4` equals `M²/(1 - ξ²)`. -/
lemma mass_sq_sub_tMom_div_four_of_tMom_eq_tZero
    (ht : K.tMom = tZero M K.skewness) :
    M ^ 2 - K.tMom / 4 = M ^ 2 / (1 - K.skewness ^ 2) := by
  rw [ht, tZero_def]
  field_simp [(one_sub_sq_pos K.abs_skewness_lt_one).ne']
  ring

/-- Every off-forward configuration lies in the physical region, in any dimension. -/
lemma skewness_tMom_mem_physicalRegion : (K.skewness, K.tMom) ∈ physicalRegion M :=
  ⟨K.abs_skewness_lt_one, K.tMom_le_tZero⟩

/-! ### Attainability of the physical region -/

/-- In at least two spatial dimensions every point of the physical region is attained by an
off-forward configuration. -/
theorem exists_of_mem_physicalRegion (hd : 2 ≤ d) {q : ℝ × ℝ} (hq : q ∈ physicalRegion M) :
    ∃ K : OffForwardKinematics d M, K.skewness = q.1 ∧ K.tMom = q.2 := by
  obtain ⟨ξ, t⟩ := q
  obtain ⟨hξ, ht⟩ := hq
  dsimp only at hξ ht ⊢
  rw [le_tZero_iff M hξ] at ht
  have hξ' : -1 < ξ ∧ ξ < 1 := abs_lt.mp hξ
  -- Light-cone frame in the directions `e₀`, `eᵢ`, `eⱼ`: the light-like `n₀ = e₀ + eⱼ`, and
  -- `p₀`, `p₀'` with average `P = A e₀ + B eⱼ` and transfer `Δ = 2ξB e₀ + D eᵢ + 2ξA eⱼ`.
  -- `A`, `B` are fixed by `P⁺ = A - B = 1` and `P² = A² - B² = M² - t/4`, which gives
  -- `Δ⁺ = -2ξ`, so the skewness is `ξ`. The transverse component `D` is fixed by
  -- `D² = -((1 - ξ²) t + 4 ξ² M²)`, which gives `Δ² = -4ξ²(M² - t/4) - D² = t`.
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set m2 : ℝ := M ^ 2 - t / 4 with hm2
  set A : ℝ := (m2 + 1) / 2 with hA
  set B : ℝ := (m2 - 1) / 2 with hB
  set D : ℝ := √(-((1 - ξ ^ 2) * t + 4 * ξ ^ 2 * M ^ 2))
  have hD : D ^ 2 = -((1 - ξ ^ 2) * t + 4 * ξ ^ 2 * M ^ 2) := Real.sq_sqrt (by linarith)
  have hAB : A - B = 1 := by rw [hA, hB]; ring
  have hA2B2 : A ^ 2 - B ^ 2 = m2 := by rw [hA, hB]; ring
  clear_value A B D m2
  -- `v x y z = x e₀ + y eᵢ + z eⱼ`, on which the Minkowski product is `x x' - y y' - z z'`
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hi : ‖e i‖ = 1 := e.orthonormal.1 i
  have hj : ‖e j‖ = 1 := e.orthonormal.1 j
  have hij' : ⟪e i, e j⟫_ℝ = 0 := e.orthonormal.2 hij
  have hji : ⟪e j, e i⟫_ℝ = 0 := e.orthonormal.2 hij.symm
  let v (x y z : ℝ) : Vector d := ofTimeAndSpatial x (y • e i + z • e j)
  have hv (x y z x' y' z' : ℝ) : ⟪v x y z, v x' y' z'⟫ₘ = x * x' - y * y' - z * z' := by
    simp only [v, minkowskiProduct_ofTimeAndSpatial_eq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hi, hj, hij', hji]
    ring
  set p₀ : Vector d := v (A - ξ * B) (-D / 2) (B - ξ * A) with hp₀
  set p₀' : Vector d := v (A + ξ * B) (D / 2) (B + ξ * A) with hp₀'
  set n₀ : Vector d := v 1 0 1 with hn₀
  have hp : ⟪p₀, p₀⟫ₘ = M ^ 2 := by
    simp only [hp₀, hv]
    linear_combination (1 - ξ ^ 2) * hA2B2 + (1 - ξ ^ 2) * hm2 - (1 / 4 : ℝ) * hD
  have hp' : ⟪p₀', p₀'⟫ₘ = M ^ 2 := by
    simp only [hp₀', hv]
    linear_combination (1 - ξ ^ 2) * hA2B2 + (1 - ξ ^ 2) * hm2 - (1 / 4 : ℝ) * hD
  have hnn : ⟪n₀, n₀⟫ₘ = 0 := by
    simp only [hn₀, hv]
    ring
  have hnp : ⟪n₀, p₀⟫ₘ = 1 + ξ := by
    simp only [hn₀, hp₀, hv]
    linear_combination (1 + ξ) * hAB
  have hnp' : ⟪n₀, p₀'⟫ₘ = 1 - ξ := by
    simp only [hn₀, hp₀', hv]
    linear_combination (1 - ξ) * hAB
  have hΔ : ⟪p₀' - p₀, p₀' - p₀⟫ₘ = t := by
    rw [minkowskiProduct_sub_self, hp, hp']
    simp only [hp₀, hp₀', hv]
    linear_combination -2 * (1 + ξ ^ 2) * hA2B2 - 2 * (1 + ξ ^ 2) * hm2 - (1 / 2 : ℝ) * hD
  let K₀ : OffForwardKinematics d M :=
    ⟨⟨p₀, p₀', hp, hp'⟩, n₀, hnn, by rw [hnp]; linarith, by rw [hnp']; linarith⟩
  have hnpK : ⟪K₀.n, K₀.p⟫ₘ = 1 + ξ := hnp
  have hnpK' : ⟪K₀.n, K₀.pPrime⟫ₘ = 1 - ξ := hnp'
  refine ⟨K₀, ?_, ?_⟩
  · simp only [K₀.skewness_eq_div, hnpK, hnpK']
    field_simp
    ring
  · simp only [K₀.tMom_def, K₀.delta_def]
    exact hΔ

/-- In at least two spatial dimensions the attainable pairs `(ξ, t)` form exactly the physical
region `|ξ| < 1`, `t ≤ t₀(ξ)`. -/
theorem range_skewness_tMom (hd : 2 ≤ d) :
    Set.range (fun K : OffForwardKinematics d M => (K.skewness, K.tMom)) = physicalRegion M := by
  ext q
  constructor
  · rintro ⟨K, rfl⟩
    exact K.skewness_tMom_mem_physicalRegion
  · intro hq
    obtain ⟨K, h1, h2⟩ := exists_of_mem_physicalRegion hd hq
    exact ⟨K, Prod.ext h1 h2⟩

/-- At fixed skewness `|ξ| < 1`, the minimal momentum transfer `t₀(ξ)` is the largest attainable
value of `t`, in at least two spatial dimensions. -/
theorem isGreatest_tZero (hd : 2 ≤ d) {ξ : ℝ} (hξ : |ξ| < 1) :
    IsGreatest {t | ∃ K : OffForwardKinematics d M, K.skewness = ξ ∧ K.tMom = t} (tZero M ξ) := by
  refine ⟨exists_of_mem_physicalRegion hd (q := (ξ, tZero M ξ)) ⟨hξ, le_rfl⟩, ?_⟩
  rintro t ⟨K, rfl, rfl⟩
  exact K.tMom_le_tZero

end OffForwardKinematics

/-! ### Momentum fractions relative to the two hadrons -/

section
open Filter
open scoped Topology

/-- The light-cone momentum fraction `(x + ξ) / (1 + ξ)` of the struck quark relative to the
incoming hadron, whose plus momentum is `(1 + ξ) P⁺`
(`OffForwardKinematics.minkowskiProduct_n_p_eq`). -/
def momentumFractionIn (x ξ : ℝ) : ℝ := (x + ξ) / (1 + ξ)

lemma momentumFractionIn_def (x ξ : ℝ) : momentumFractionIn x ξ = (x + ξ) / (1 + ξ) := (rfl)

/-- The light-cone momentum fraction `(x - ξ) / (1 - ξ)` of the returning quark relative to the
outgoing hadron, whose plus momentum is `(1 - ξ) P⁺`
(`OffForwardKinematics.minkowskiProduct_n_pPrime_eq`). -/
def momentumFractionOut (x ξ : ℝ) : ℝ := (x - ξ) / (1 - ξ)

lemma momentumFractionOut_def (x ξ : ℝ) : momentumFractionOut x ξ = (x - ξ) / (1 - ξ) := (rfl)

@[simp]
lemma momentumFractionIn_zero_right (x : ℝ) : momentumFractionIn x 0 = x := by
  simp [momentumFractionIn_def]

@[simp]
lemma momentumFractionOut_zero_right (x : ℝ) : momentumFractionOut x 0 = x := by
  simp [momentumFractionOut_def]

lemma momentumFractionIn_pos {x ξ : ℝ} (hξ : -1 < ξ) (hx : -ξ < x) :
    0 < momentumFractionIn x ξ :=
  div_pos (by linarith) (by linarith)

lemma momentumFractionIn_le_one {x ξ : ℝ} (hξ : -1 < ξ) (hx : x ≤ 1) :
    momentumFractionIn x ξ ≤ 1 := by
  rw [momentumFractionIn_def, div_le_one (by linarith)]
  linarith

lemma momentumFractionOut_pos {x ξ : ℝ} (hξ : ξ < 1) (hx : ξ < x) : 0 < momentumFractionOut x ξ :=
  div_pos (sub_pos.2 hx) (sub_pos.2 hξ)

lemma momentumFractionOut_le_one {x ξ : ℝ} (hξ : ξ < 1) (hx : x ≤ 1) :
    momentumFractionOut x ξ ≤ 1 := by
  rw [momentumFractionOut_def, div_le_one (sub_pos.2 hξ)]
  linarith

/-- As `x` decreases to the skewness, the outgoing momentum fraction decreases to `0`. -/
lemma tendsto_momentumFractionOut_nhdsGT {ξ : ℝ} (hξ : ξ < 1) :
    Tendsto (momentumFractionOut · ξ) (𝓝[>] ξ) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun x => (x - ξ) / (1 - ξ)) (𝓝 ξ) (𝓝 ((ξ - ξ) / (1 - ξ))) :=
      ((continuous_id.sub continuous_const).div_const _).tendsto ξ
    simpa [momentumFractionOut_def] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using momentumFractionOut_pos hξ hx

end

/-! ### Off-forward kinematics of light-front momenta -/

namespace OffForwardKinematics

open EpsilonEridani.LightFront

variable {M : ℝ}

/-- The off-forward kinematics of two on-shell hadron momenta `p`, `p'` of mass `M` with positive
plus components, with the light-like direction `ofLightFront 0 1 0`, which defines the light-front
plus component, `⟪ofLightFront 0 1 0, q⟫ₘ = q⁺` (`minkowskiProduct_ofLightFront_left`). -/
def ofLightFrontMomenta {p p' : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = M ^ 2)
    (hp' : ⟪p', p'⟫ₘ = M ^ 2) (hpos : 0 < plusComponent p) (hpos' : 0 < plusComponent p') :
    OffForwardKinematics 3 M where
  p := p
  pPrime := p'
  n := ofLightFront 0 1 0
  minkowskiProduct_p_self := hp
  minkowskiProduct_pPrime_self := hp'
  minkowskiProduct_n_self := by simp
  minkowskiProduct_n_p_pos := by simpa using hpos
  minkowskiProduct_n_pPrime_pos := by simpa using hpos'

section

variable {p p' : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = M ^ 2) (hp' : ⟪p', p'⟫ₘ = M ^ 2)
  (hpos : 0 < plusComponent p) (hpos' : 0 < plusComponent p')

@[simp]
lemma p_ofLightFrontMomenta : (ofLightFrontMomenta hp hp' hpos hpos').p = p := (rfl)

@[simp]
lemma pPrime_ofLightFrontMomenta : (ofLightFrontMomenta hp hp' hpos hpos').pPrime = p' := (rfl)

/-- The light-like direction of `ofLightFrontMomenta`. It is not a `simp` lemma: with it in
the simp set, the pairing `⟪(ofLightFrontMomenta ..).n, q⟫ₘ` is rewritten through this lemma
before `minkowskiProduct_n_ofLightFrontMomenta` can fire, which would take that lemma out of
simp-normal form. -/
lemma n_ofLightFrontMomenta : (ofLightFrontMomenta hp hp' hpos hpos').n = ofLightFront 0 1 0 :=
  (rfl)

/-- The light-like direction of `ofLightFrontMomenta` pairs with any four-momentum `q` to its
light-front plus component: `⟪(ofLightFrontMomenta ..).n, q⟫ₘ = q⁺`. This is the defining
property of that direction, and it is the hypothesis `⟪n, q⟫ₘ = c q⁺` of
`scale_ne_zero_of_minkowskiProduct_n_eq_mul_plusComponent`, `plusComponent_avgMomentum_ne_zero`
and `plusComponent_deltaOrthN_eq_zero` at scale `c = 1`. -/
@[simp]
lemma minkowskiProduct_n_ofLightFrontMomenta (q : Lorentz.Vector 3) :
    ⟪(ofLightFrontMomenta hp hp' hpos hpos').n, q⟫ₘ = plusComponent q := by
  simp [n_ofLightFrontMomenta]

/-- The normalized light-cone direction of `ofLightFrontMomenta` is the light-like direction
`ofLightFront 0 1 0` divided by the plus component `P⁺` of the average momentum. -/
lemma normalizedLightConeDirection_ofLightFrontMomenta :
    (ofLightFrontMomenta hp hp' hpos hpos').normalizedLightConeDirection =
      (plusComponent ((2⁻¹ : ℝ) • (p + p')))⁻¹ • ofLightFront 0 1 0 := by
  simp [normalizedLightConeDirection_def, OnShellPair.avgMomentum_def, n_ofLightFrontMomenta]

end

variable (F : OffForwardKinematics 3 M) {c : ℝ}

/-- If the light-like direction `n` defines the light-front plus component up to a scale `c`,
`⟪n, q⟫ₘ = c q⁺`, the product of the scale with the plus component of the average momentum is
positive. -/
lemma scale_mul_plusComponent_avgMomentum_pos (hn : ∀ q, ⟪F.n, q⟫ₘ = c * plusComponent q) :
    0 < c * plusComponent F.avgMomentum := by
  rw [← hn]
  exact F.minkowskiProduct_n_avgMomentum_pos

/-- If the light-like direction `n` defines the light-front plus component up to a scale `c`,
`⟪n, q⟫ₘ = c q⁺`, the scale is non-zero. -/
lemma scale_ne_zero_of_minkowskiProduct_n_eq_mul_plusComponent
    (hn : ∀ q, ⟪F.n, q⟫ₘ = c * plusComponent q) : c ≠ 0 :=
  left_ne_zero_of_mul (F.scale_mul_plusComponent_avgMomentum_pos hn).ne'

/-- If the light-like direction `n` defines the light-front plus component up to a scale `c`,
`⟪n, q⟫ₘ = c q⁺`, the average momentum has non-zero light-front plus component. -/
lemma plusComponent_avgMomentum_ne_zero (hn : ∀ q, ⟪F.n, q⟫ₘ = c * plusComponent q) :
    plusComponent F.avgMomentum ≠ 0 :=
  right_ne_zero_of_mul (F.scale_mul_plusComponent_avgMomentum_pos hn).ne'

/-- If the light-like direction `n` defines the light-front plus component up to a scale `c`,
`⟪n, q⟫ₘ = c q⁺`, the vector `w = Δ + 2 ξ P` has vanishing light-front plus component. -/
lemma plusComponent_deltaOrthN_eq_zero (hn : ∀ q, ⟪F.n, q⟫ₘ = c * plusComponent q) :
    plusComponent F.deltaOrthN = 0 := by
  have h := F.minkowskiProduct_n_deltaOrthN_eq_zero
  rw [hn, mul_eq_zero] at h
  exact h.resolve_left (F.scale_ne_zero_of_minkowskiProduct_n_eq_mul_plusComponent hn)

end OffForwardKinematics

end GPD
end Parton
end Particles
end EpsilonEridani
