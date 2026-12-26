/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The field strength of a gauge link and the variation of a straight link

A `GaugeLink` records the parallel transport along straight segments and no gauge potential. The
field strength is still determined by it, as the infinitesimal holonomy around a parallelogram.
For the link `W = P exp(-i g ∫ A · dz)` and `F_{μν} = ∂_μ A_ν - ∂_ν A_μ - i g [A_μ, A_ν]`, the
link around the closed path `x → x + ε v → x + ε v + s n → x + s n → x` is

`1 + i ε s g F(n, v)(x) + …`,  `F(n, v) = n^μ v^ν F_{μν}`.

`GaugeLink.rectangleLink` is the link around that path, and `GaugeLink.HasFieldStrengthAt` says that
its mixed second derivative at `x`, first in `ε` and then in `s`, is `i E`, so `E` is
`g F(n, v)(x)` in the given representation. This is a condition on arbitrarily small parallelograms
at `x` only.

The main result integrates this along a segment of finite length. Displacing the segment from `x`
to `x + s n` sideways by `ε v` changes the link by an insertion of the field strength at every point
of the segment, transported back to `x`:

`∂_ε (holonomy) = i ∫₀ˢ dt 𝒲[x, x + t n] g F(n, v)(x + t n) 𝒲[x + t n, x]`.

That the link of a finite segment can be differentiated in `ε` at all is part of the result: a long
parallelogram is subdivided into short ones, for which the local condition applies.
This is the first-order form of the non-abelian Stokes theorem. It turns the transverse
derivative of a bilocal light-cone operator into a quark-gluon-quark operator.

## Main definitions

* `GaugeLink.rectangleLink`: the link around a parallelogram.
* `GaugeLink.HasFieldStrengthAt`: the field strength of a link at a point, in a representation.

## Main results

* `GaugeLink.HasFieldStrengthAt.unique`, `GaugeLink.HasFieldStrengthAt.smul`,
  `GaugeLink.HasFieldStrengthAt.of_conj`: uniqueness, gauge covariance and translation covariance.
* `GaugeLink.rectangleLink_add_smul`: the link around a subdivided parallelogram.
* `GaugeLink.differentiableAt_rectangleLink`: differentiability in the width passes from short
  parallelograms to long ones.
* `GaugeLink.hasDerivAt_rectangleLink`: the variation of a straight link.
* `GaugeLink.hasFieldStrengthAt_ofBilin`: the linear abelian potential `A(z) · w = B z w` has the
  constant field strength `B n v - B v n`.

## References

* I. I. Balitsky and V. M. Braun, *Evolution equations for QCD string operators*, Nucl. Phys. B
  **311** (1989) 541: derivatives of light-ray operators with gauge links.
* I. Ya. Aref'eva, *Non-Abelian Stokes formula*, Theor. Math. Phys. **43** (1980) 353.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.TMD.GaugeLink

open MeasureTheory
open scoped Topology

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G] (W : GaugeLink V G)

/-- The link around the parallelogram with corners `x`, `x + v`, `x + v + w`, `x + w`, traversed in
this order: the staple with leg `v` and far segment `w`, closed by the straight link back to `x`. -/
def rectangleLink (x w v : V) : G := W.pathLink (staplePath v w x (x + w)) * W (x + w) x

theorem rectangleLink_def (x w v : V) :
    W.rectangleLink x w v = W.pathLink (staplePath v w x (x + w)) * W (x + w) x := (rfl)

/-- The link around a parallelogram as the product of the links of its four sides. -/
theorem rectangleLink_eq_mul (x w v : V) :
    W.rectangleLink x w v =
      W x (x + v) * W (x + v) (x + v + w) * W (x + v + w) (x + w) * W (x + w) x := by
  rw [rectangleLink_def, pathLink_staplePath, transverseLink_def]

/-- A parallelogram without width has trivial link. -/
@[simp]
theorem rectangleLink_zero_right (x w : V) : W.rectangleLink x w 0 = 1 := by
  simp [rectangleLink_eq_mul, W.apply_swap_eq_inv x (x + w)]

/-- A parallelogram without length has trivial link. -/
@[simp]
theorem rectangleLink_zero_left (x v : V) : W.rectangleLink x 0 v = 1 := by
  simp [rectangleLink_eq_mul, W.apply_swap_eq_inv x (x + v)]

/-- The link around a parallelogram is conjugated by a gauge transformation at its base point. -/
@[simp]
theorem rectangleLink_smul (Ω : V → G) (x w v : V) :
    (Ω • W).rectangleLink x w v = Ω x * W.rectangleLink x w v * (Ω x)⁻¹ := by
  simp only [rectangleLink_eq_mul, smul_apply]
  group

/-- **Subdivision of a parallelogram.** Cutting a parallelogram along a line parallel to `v` writes
its link as the product of the links around the two pieces, the second transported to the base
point of the first. -/
theorem rectangleLink_add_smul (x n v : V) (s t : ℝ) :
    W.rectangleLink x ((s + t) • n) v =
      W.rectangleLink x (s • n) v * (W x (x + s • n) *
        W.rectangleLink (x + s • n) (t • n) v * W (x + s • n) x) := by
  have h₁ := W.apply_add_smul_add_smul x n s (s + t)
  have h₂ := W.apply_add_smul_add_smul (x + v) n s (s + t)
  have e₁ : x + s • n + t • n = x + (s + t) • n := by module
  have e₂ : x + s • n + v = x + v + s • n := by module
  have e₃ : x + v + s • n + t • n = x + v + (s + t) • n := by module
  simp only [rectangleLink_eq_mul, e₁, e₂, e₃, h₂, W.apply_swap_eq_inv x (x + _ • n),
    W.apply_swap_eq_inv (x + s • n) (x + (s + t) • n), h₁,
    W.apply_swap_eq_inv (x + s • n) (x + v + s • n)]
  group

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (ρ : G →* 𝔸)

/-- The gauge link `W` has the field strength `E = g F(n, v) = g n^μ v^ν F_{μν}` at `x` in the
representation `ρ`: for all sufficiently small `s` the link around the parallelogram with sides
`ε v` and `s n` at `x` is differentiable in `ε` at `0`, and the derivative of the result in `s` at
`0` is `i E`. Only the germ of the link around small parallelograms at `x` enters; for segments of
finite length see `hasDerivAt_rectangleLink`. The convention is `W = P exp(-i g ∫ A · dz)`. -/
def HasFieldStrengthAt (n v : V) (E : 𝔸) (x : V) : Prop :=
  ∃ h : ℝ → 𝔸,
    (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) (h s) 0) ∧
    HasDerivAt h (Complex.I • E) 0

theorem hasFieldStrengthAt_iff {n v : V} {E : 𝔸} {x : V} :
    W.HasFieldStrengthAt ρ n v E x ↔
      ∃ h : ℝ → 𝔸,
        (∀ᶠ s : ℝ in 𝓝 0,
          HasDerivAt (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) (h s) 0) ∧
        HasDerivAt h (Complex.I • E) 0 := Iff.rfl

variable {W ρ} {n v x : V} {E E' : 𝔸}

/-- The field strength of a gauge link at a point is unique. -/
theorem HasFieldStrengthAt.unique (h : W.HasFieldStrengthAt ρ n v E x)
    (h' : W.HasFieldStrengthAt ρ n v E' x) : E = E' := by
  obtain ⟨k, hk, hE⟩ := h
  obtain ⟨k', hk', hE'⟩ := h'
  have hkk' : k =ᶠ[𝓝 0] k' := by
    filter_upwards [hk, hk'] with s hs hs' using hs.unique hs'
  exact smul_right_injective 𝔸 Complex.I_ne_zero (hE.unique (hE'.congr_of_eventuallyEq hkk'))

/-- If the links around the parallelograms at `y` are those at `x` conjugated by an invertible
`a`, then the field strengths are conjugated by `a`. For a link which is covariant under
translations this moves the field strength from one point to another. -/
theorem HasFieldStrengthAt.of_conj {W' : GaugeLink V G} {y : V} {a b : 𝔸}
    (h : W.HasFieldStrengthAt ρ n v E x)
    (hW : ∀ s ε : ℝ, ρ (W'.rectangleLink y (s • n) (ε • v)) =
      a * ρ (W.rectangleLink x (s • n) (ε • v)) * b) :
    W'.HasFieldStrengthAt ρ n v (a * E * b) y := by
  obtain ⟨k, hk, hE⟩ := h
  refine ⟨fun s => a * k s * b, hk.mono fun s hs => ?_, ?_⟩
  · simpa only [hW] using (hs.const_mul a).mul_const b
  · simpa only [mul_smul_comm, smul_mul_assoc] using (hE.const_mul a).mul_const b

/-- **Gauge covariance**: the field strength transforms in the adjoint. -/
theorem HasFieldStrengthAt.smul (h : W.HasFieldStrengthAt ρ n v E x) (Ω : V → G) :
    (Ω • W).HasFieldStrengthAt ρ n v (ρ (Ω x) * E * ρ (Ω x)⁻¹) x :=
  h.of_conj fun s ε => by rw [rectangleLink_smul, map_mul, map_mul]

/-- **From short to long parallelograms.** If at every point of the line `x + t n` the links around
all sufficiently short parallelograms are differentiable in the width at zero width, then so is the
link around a parallelogram of any length. No uniformity in `t` is assumed. -/
theorem differentiableAt_rectangleLink [HasSummableGeomSeries 𝔸]
    (h : ∀ t : ℝ, ∀ᶠ s : ℝ in 𝓝 0,
      DifferentiableAt ℝ (fun ε : ℝ => ρ (W.rectangleLink (x + t • n) (s • n) (ε • v))) 0) (s : ℝ) :
    DifferentiableAt ℝ (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) 0 := by
  -- By subdivision, differentiability at length `t` is a locally constant property of `t`.
  let P (t : ℝ) : Prop :=
    DifferentiableAt ℝ (fun ε : ℝ => ρ (W.rectangleLink x (t • n) (ε • v))) 0
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun t => ?_
    rw [← map_add_left_nhds_zero t, Filter.eventually_map]
    filter_upwards [h t] with r hr
    let g (ε : ℝ) : G := W x (x + t • n) * W.rectangleLink (x + t • n) (r • n) (ε • v) *
      W (x + t • n) x
    have hg : DifferentiableAt ℝ (fun ε => ρ (g ε)) 0 := by
      simpa only [g, map_mul] using (hr.const_mul (ρ (W x (x + t • n)))).mul_const
        (ρ (W (x + t • n) x))
    have hg' : DifferentiableAt ℝ (fun ε => ρ (g ε)⁻¹) 0 := by
      have hinv (a : G) : ρ a⁻¹ = Ring.inverse (ρ a) := by
        rw [← ρ.coe_toHomUnits a, Ring.inverse_unit, ← map_inv, ρ.coe_toHomUnits]
      simpa only [hinv] using hg.inverse ((Group.isUnit (g 0)).map ρ)
    have hadd (ε : ℝ) : W.rectangleLink x ((t + r) • n) (ε • v) =
        W.rectangleLink x (t • n) (ε • v) * g ε := W.rectangleLink_add_smul x n (ε • v) t r
    refine propext ⟨fun hd => ?_, fun hd => ?_⟩
    · simpa [hadd, ← map_mul] using hd.fun_mul hg'
    · simpa only [P, hadd, map_mul] using hd.fun_mul hg
  have h0 : P 0 := by simp [P]
  exact (hP.apply_eq_of_preconnectedSpace 0 s).mp h0

/-- The first-order variation `k s` of the link of the segment from `x` to `x + s n` under a
sideways displacement along `v` exists, vanishes at `s = 0`, and grows with the length of the
segment at the rate `i 𝒲[x, x + s n] g F(n, v)(x + s n) 𝒲[x + s n, x]`. -/
theorem exists_hasDerivAt_rectangleLink [HasSummableGeomSeries 𝔸] {E : ℝ → 𝔸}
    (h : ∀ t : ℝ, W.HasFieldStrengthAt ρ n v (E t) (x + t • n)) :
    ∃ k : ℝ → 𝔸, k 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) (k s) 0) ∧
      ∀ s : ℝ, HasDerivAt k
        (Complex.I • (ρ (W x (x + s • n)) * E s * ρ (W (x + s • n) x))) s := by
  have hdiff := differentiableAt_rectangleLink fun t =>
    let ⟨_, hl, _⟩ := h t
    hl.mono fun _ hs => hs.differentiableAt
  let k (s : ℝ) : 𝔸 := deriv (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) 0
  have hk (s : ℝ) : HasDerivAt (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v))) (k s) 0 :=
    (hdiff s).hasDerivAt
  refine ⟨k, (hk 0).unique (by simpa using hasDerivAt_const (0 : ℝ) (1 : 𝔸)), hk, fun s => ?_⟩
  obtain ⟨l, hl, hE⟩ := h s
  -- By subdivision of the parallelogram, `k` is additive up to transport to `x`.
  have hkl : (fun r => k (s + r)) =ᶠ[𝓝 0]
      fun r => k s + ρ (W x (x + s • n)) * l r * ρ (W (x + s • n) x) := by
    filter_upwards [hl] with r hr
    refine (hk (s + r)).unique ?_
    have := (hk s).fun_mul
      ((hr.const_mul (ρ (W x (x + s • n)))).mul_const (ρ (W (x + s • n) x)))
    simpa [rectangleLink_add_smul, ← map_mul, W.apply_swap_eq_inv x (x + s • n)] using this
  have hd := ((hE.const_mul (ρ (W x (x + s • n)))).mul_const
    (ρ (W (x + s • n) x))).const_add (k s)
  have hd' := hd.congr_of_eventuallyEq hkl
  rw [← sub_self s] at hd'
  simpa [mul_smul_comm, smul_mul_assoc] using hd'.comp_sub_const s s

/-- The field strength transported back to `x` along the line `x + t n` is interval integrable as
soon as it is bounded: it is measurable because it is a derivative. -/
theorem intervalIntegrable_mul_mul_of_hasFieldStrengthAt [CompleteSpace 𝔸] {E : ℝ → 𝔸} {c : ℝ}
    (h : ∀ t : ℝ, W.HasFieldStrengthAt ρ n v (E t) (x + t • n))
    (hE : ∀ t : ℝ, ‖ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x)‖ ≤ c) (a b : ℝ) :
    IntervalIntegrable (fun t => ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x))
      volume a b := by
  obtain ⟨k, -, -, hd⟩ := exists_hasDerivAt_rectangleLink h
  have hK : (fun t => ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x)) =
      fun t => (-Complex.I) • deriv k t := by
    funext t
    rw [(hd t).deriv, smul_smul]
    simp
  refine (intervalIntegrable_const (c := c)).mono_fun' ?_ (Filter.Eventually.of_forall hE)
  rw [hK]
  exact ((stronglyMeasurable_deriv k).const_smul (-Complex.I)).aestronglyMeasurable

/-- **Variation of a straight link.** Displacing the segment from `x` to `x + s n` by `ε v` changes
the link, to first order in `ε`, by `i ∫₀ˢ dt 𝒲[x, x + t n] g F(n, v)(x + t n) 𝒲[x + t n, x]`.
Both signs of `s` are allowed. -/
theorem hasDerivAt_rectangleLink [CompleteSpace 𝔸] {E : ℝ → 𝔸} {s : ℝ}
    (h : ∀ t : ℝ, W.HasFieldStrengthAt ρ n v (E t) (x + t • n))
    (hi : IntervalIntegrable (fun t => ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x))
      volume 0 s) :
    HasDerivAt (fun ε : ℝ => ρ (W.rectangleLink x (s • n) (ε • v)))
      (Complex.I • ∫ t in (0 : ℝ)..s, ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x)) 0 := by
  obtain ⟨k, hk0, hk, hd⟩ := exists_hasDerivAt_rectangleLink h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hi.smul Complex.I)
  rw [intervalIntegral.integral_smul, hk0, sub_zero] at hint
  exact hint ▸ hk s

/-- **The field strength of a linear abelian potential.** The link of the potential
`A(z) · w = B z w`, in the defining representation of `U(1)`, has the constant field strength
`F(n, v) = B n v - B v n`. -/
theorem hasFieldStrengthAt_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n v x : V) :
    (ofBilin B).HasFieldStrengthAt Circle.coeHom n v ((B n v - B v n : ℝ) : ℂ) x := by
  have he (s ε : ℝ) : Circle.coeHom ((ofBilin B).rectangleLink x (s • n) (ε • v)) =
      Complex.exp (ε * (s * (Complex.I * (B n v - B v n : ℝ)))) := by
    rw [rectangleLink_def, pathLink_staplePath_ofBilin, apply_swap_eq_inv _ x, mul_right_comm,
      mul_inv_cancel, one_mul]
    refine (Circle.coeHom_apply _).trans ?_
    rw [Circle.coe_exp]
    congr 1
    simp only [add_sub_cancel_left, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨fun s => s * (Complex.I * (B n v - B v n : ℝ)), .of_forall fun s => ?_, ?_⟩
  · simp only [he]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (s * (Complex.I * ((B n v - B v n : ℝ) : ℂ)))).cexp
  · simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * ((B n v - B v n : ℝ) : ℂ))

end EpsilonEridani.Particles.Parton.TMD.GaugeLink
