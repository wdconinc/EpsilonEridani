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

/-!
# The field strength of a gauge link and the variation of a straight link

A `GaugeLink` records the parallel transport along straight segments and no gauge potential. The
field strength is still determined by it, as the infinitesimal holonomy around a parallelogram.
For the link `W = P exp(-i g ∫ A · dz)` and `F_{μν} = ∂_μ A_ν - ∂_ν A_μ - i g [A_μ, A_ν]`, the
link around the closed path `x → x + ε v → x + ε v + s n → x + s n → x` is

`1 + i ε s g F(n, v)(x) + …`,  `F(n, v) = n^μ v^ν F_{μν}`.

`GaugeLink.parallelogramLink` is the link around that path, and `GaugeLink.HasFieldStrengthAt` says
that its mixed second derivative at `x`, first in `ε` and then in `s`, is `i E`, so `E` is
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

* `GaugeLink.parallelogramLink`: the link around a parallelogram.
* `GaugeLink.HasFieldStrengthAt`: the field strength of a link at a point, in a representation.

## Main results

* `GaugeLink.HasFieldStrengthAt.unique`, `GaugeLink.HasFieldStrengthAt.smul`,
  `GaugeLink.HasFieldStrengthAt.translate`: uniqueness, gauge covariance and translation covariance.
* `GaugeLink.parallelogramLink_add_smul`: the link around a subdivided parallelogram.
* `GaugeLink.differentiableAt_parallelogramLink`: differentiability in the width passes from short
  parallelograms to long ones.
* `GaugeLink.hasDerivAt_parallelogramLink`: the variation of a straight link.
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
def parallelogramLink (x w v : V) : G := W.pathLink (staplePath v w x (x + w)) * W (x + w) x

theorem parallelogramLink_def (x w v : V) :
    W.parallelogramLink x w v = W.pathLink (staplePath v w x (x + w)) * W (x + w) x := (rfl)

/-- The link around a parallelogram as the product of the links of its four sides. -/
theorem parallelogramLink_eq_mul (x w v : V) :
    W.parallelogramLink x w v =
      W x (x + v) * W (x + v) (x + v + w) * W (x + v + w) (x + w) * W (x + w) x := by
  rw [parallelogramLink_def, pathLink_staplePath, transverseLink_def]

/-- The straight link displaced sideways by `v`, expressed through the link around the parallelogram
and the undisplaced link. -/
theorem apply_add_add_eq_inv_mul_parallelogramLink_mul (x w v : V) :
    W (x + v) (x + w + v) = (W x (x + v))⁻¹ *
      (W.parallelogramLink x w v * (W x (x + w) * W (x + w) (x + w + v))) := by
  rw [parallelogramLink_eq_mul, add_right_comm x v w, W.apply_swap_eq_inv x (x + w),
    W.apply_swap_eq_inv (x + w) (x + w + v)]
  group

/-- A parallelogram without width has trivial link. -/
@[simp]
theorem parallelogramLink_zero_right (x w : V) : W.parallelogramLink x w 0 = 1 := by
  simp [parallelogramLink_eq_mul, W.apply_swap_eq_inv x (x + w)]

/-- A parallelogram without length has trivial link. -/
@[simp]
theorem parallelogramLink_zero_left (x v : V) : W.parallelogramLink x 0 v = 1 := by
  simp [parallelogramLink_eq_mul, W.apply_swap_eq_inv x (x + v)]

/-- The link around a parallelogram is conjugated by a gauge transformation at its base point. -/
@[simp]
theorem parallelogramLink_smul (Ω : V → G) (x w v : V) :
    (Ω • W).parallelogramLink x w v = Ω x * W.parallelogramLink x w v * (Ω x)⁻¹ := by
  simp only [parallelogramLink_eq_mul, smul_apply]
  group

/-- **Subdivision of a parallelogram.** Cutting a parallelogram along a line parallel to `v` writes
its link as the product of the links around the two pieces, the second transported to the base
point of the first. -/
theorem parallelogramLink_add_smul (x n v : V) (s t : ℝ) :
    W.parallelogramLink x ((s + t) • n) v =
      W.parallelogramLink x (s • n) v * (W x (x + s • n) *
        W.parallelogramLink (x + s • n) (t • n) v * W (x + s • n) x) := by
  have h₁ := W.apply_add_smul_add_smul x n s (s + t)
  have h₂ := W.apply_add_smul_add_smul (x + v) n s (s + t)
  have e₁ : x + s • n + t • n = x + (s + t) • n := by module
  have e₂ : x + s • n + v = x + v + s • n := by module
  have e₃ : x + v + s • n + t • n = x + v + (s + t) • n := by module
  simp only [parallelogramLink_eq_mul, e₁, e₂, e₃, h₂, W.apply_swap_eq_inv x (x + _ • n),
    W.apply_swap_eq_inv (x + s • n) (x + (s + t) • n), h₁,
    W.apply_swap_eq_inv (x + s • n) (x + v + s • n)]
  group

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (ρ : G →* 𝔸)

/-- The gauge link `W` has the field strength `E = g F(n, v) = g n^μ v^ν F_{μν}` at `x` in the
representation `ρ`: for all sufficiently small `s` the link around the parallelogram with sides
`ε v` and `s n` at `x` is differentiable in `ε` at `0`, and the derivative of the result in `s` at
`0` is `i E`. Only the germ of the link around small parallelograms at `x` enters; for segments of
finite length see `hasDerivAt_parallelogramLink`. The convention is `W = P exp(-i g ∫ A · dz)`. -/
def HasFieldStrengthAt (n v : V) (E : 𝔸) (x : V) : Prop :=
  ∃ h : ℝ → 𝔸,
    (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => ρ (W.parallelogramLink x (s • n) (ε • v))) (h s) 0) ∧
    HasDerivAt h (Complex.I • E) 0

theorem hasFieldStrengthAt_iff {n v : V} {E : 𝔸} {x : V} :
    W.HasFieldStrengthAt ρ n v E x ↔
      ∃ h : ℝ → 𝔸,
        (∀ᶠ s : ℝ in 𝓝 0,
          HasDerivAt (fun ε : ℝ => ρ (W.parallelogramLink x (s • n) (ε • v))) (h s) 0) ∧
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

/-- If the links around the parallelograms at `y` are those at `x` multiplied by `a` on the left and
by `b` on the right, then so is the field strength. Conjugation is the case `b = a⁻¹`. -/
theorem HasFieldStrengthAt.of_conj {W' : GaugeLink V G} {y : V} {a b : 𝔸}
    (h : W.HasFieldStrengthAt ρ n v E x)
    (hW : ∀ s ε : ℝ, ρ (W'.parallelogramLink y (s • n) (ε • v)) =
      a * ρ (W.parallelogramLink x (s • n) (ε • v)) * b) :
    W'.HasFieldStrengthAt ρ n v (a * E * b) y := by
  obtain ⟨k, hk, hE⟩ := h
  refine ⟨fun s => a * k s * b, hk.mono fun s hs => ?_, ?_⟩
  · simpa only [hW] using (hs.const_mul a).mul_const b
  · simpa only [mul_smul_comm, smul_mul_assoc] using (hE.const_mul a).mul_const b

/-- **Gauge covariance**: the field strength transforms in the adjoint. -/
theorem HasFieldStrengthAt.smul (h : W.HasFieldStrengthAt ρ n v E x) (Ω : V → G) :
    (Ω • W).HasFieldStrengthAt ρ n v (ρ (Ω x) * E * ρ (Ω x)⁻¹) x :=
  h.of_conj fun s ε => by rw [parallelogramLink_smul, map_mul, map_mul]

/-- **Translation covariance**: if translating the link by `c` conjugates it by an invertible `t` in
the representation `ρ`, the field strength at `x + c` is the one at `x` conjugated by `t`. -/
theorem HasFieldStrengthAt.translate (h : W.HasFieldStrengthAt ρ n v E x) {c : V} (t : 𝔸ˣ)
    (hW : ∀ a b : V, ρ (W (a + c) (b + c)) = t * ρ (W a b) * ↑t⁻¹) :
    W.HasFieldStrengthAt ρ n v (t * E * ↑t⁻¹) (x + c) := by
  refine h.of_conj fun s ε => ?_
  rw [parallelogramLink_eq_mul, parallelogramLink_eq_mul, add_right_comm x c (ε • v),
    add_right_comm (x + ε • v) c (s • n), add_right_comm x c (s • n)]
  simp only [map_mul, hW, mul_assoc, Units.inv_mul_cancel_left]

/-- **From short to long parallelograms.** If at every point of the segment from `x` to `x + s n`
the links around all sufficiently short parallelograms are differentiable in the width at zero
width, then so is the link around the parallelogram on the whole segment. No uniformity along the
segment is assumed. -/
theorem differentiableAt_parallelogramLink [HasSummableGeomSeries 𝔸] {s : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 s, ∀ᶠ r : ℝ in 𝓝 0,
      DifferentiableAt ℝ (fun ε : ℝ => ρ (W.parallelogramLink (x + t • n) (r • n) (ε • v))) 0) :
    DifferentiableAt ℝ (fun ε : ℝ => ρ (W.parallelogramLink x (s • n) (ε • v))) 0 := by
  let P (t : ℝ) : Prop :=
    DifferentiableAt ℝ (fun ε : ℝ => ρ (W.parallelogramLink x (t • n) (ε • v))) 0
  -- By subdivision, `P` is locally constant along the segment.
  have hP (t : ℝ) (ht : t ∈ Set.uIcc 0 s) : ∀ᶠ y in 𝓝[Set.uIcc 0 s] t, (P t ↔ P y) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    rw [← map_add_left_nhds_zero t, Filter.eventually_map]
    filter_upwards [h t ht] with r hr
    let g (ε : ℝ) : G := W x (x + t • n) * W.parallelogramLink (x + t • n) (r • n) (ε • v) *
      W (x + t • n) x
    have hg : DifferentiableAt ℝ (fun ε => ρ (g ε)) 0 := by
      simpa only [g, map_mul] using (hr.const_mul (ρ (W x (x + t • n)))).mul_const
        (ρ (W (x + t • n) x))
    have hg' : DifferentiableAt ℝ (fun ε => ρ (g ε)⁻¹) 0 := by
      have hinv (a : G) : ρ a⁻¹ = Ring.inverse (ρ a) := by
        rw [← ρ.coe_toHomUnits a, Ring.inverse_unit, ← map_inv, ρ.coe_toHomUnits]
      simpa only [hinv] using hg.inverse ((Group.isUnit (g 0)).map ρ)
    have hadd (ε : ℝ) : W.parallelogramLink x ((t + r) • n) (ε • v) =
        W.parallelogramLink x (t • n) (ε • v) * g ε :=
      W.parallelogramLink_add_smul x n (ε • v) t r
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · simpa only [P, hadd, map_mul] using hd.fun_mul hg
    · simpa [P, hadd, ← map_mul] using hd.fun_mul hg'
  have h0 : P 0 := by simp [P]
  exact (isPreconnected_uIcc.induction₂ (fun a b => (P a ↔ P b)) hP
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) Set.left_mem_uIcc
    Set.right_mem_uIcc).1 h0

/-- The first-order variation `k r` of the link of the segment from `x` to `x + r n` under a
sideways displacement along `v` exists for all `r` between `0` and `s`, vanishes at `r = 0`, and
grows with the length of the segment at the rate
`i 𝒲[x, x + r n] g F(n, v)(x + r n) 𝒲[x + r n, x]`. -/
theorem exists_hasDerivAt_parallelogramLink [HasSummableGeomSeries 𝔸] {E : ℝ → 𝔸} {s : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 s, W.HasFieldStrengthAt ρ n v (E t) (x + t • n)) :
    ∃ k : ℝ → 𝔸, k 0 = 0 ∧
      (∀ r ∈ Set.uIcc 0 s,
        HasDerivAt (fun ε : ℝ => ρ (W.parallelogramLink x (r • n) (ε • v))) (k r) 0) ∧
      ∀ r ∈ Set.uIcc 0 s, HasDerivAt k
        (Complex.I • (ρ (W x (x + r • n)) * E r * ρ (W (x + r • n) x))) r := by
  let k (r : ℝ) : 𝔸 := deriv (fun ε : ℝ => ρ (W.parallelogramLink x (r • n) (ε • v))) 0
  have hk (r : ℝ) (hr : r ∈ Set.uIcc 0 s) :
      HasDerivAt (fun ε : ℝ => ρ (W.parallelogramLink x (r • n) (ε • v))) (k r) 0 :=
    (differentiableAt_parallelogramLink fun t ht =>
      let ⟨_, hl, _⟩ := h t (Set.uIcc_subset_uIcc_left hr ht)
      hl.mono fun _ hs => hs.differentiableAt).hasDerivAt
  refine ⟨k, by simp [k], hk, fun r hr => ?_⟩
  obtain ⟨l, hl, hE⟩ := h r hr
  -- By subdivision of the parallelogram, `k` is additive up to transport to `x`.
  have hkl : (fun q => k (r + q)) =ᶠ[𝓝 0]
      fun q => k r + ρ (W x (x + r • n)) * l q * ρ (W (x + r • n) x) := by
    filter_upwards [hl] with q hq
    have hd := (hk r hr).fun_mul
      ((hq.const_mul (ρ (W x (x + r • n)))).mul_const (ρ (W (x + r • n) x)))
    refine HasDerivAt.deriv ?_
    simpa [parallelogramLink_add_smul, ← map_mul, W.apply_swap_eq_inv x (x + r • n)] using hd
  have hd := (((hE.const_mul (ρ (W x (x + r • n)))).mul_const
    (ρ (W (x + r • n) x))).const_add (k r)).congr_of_eventuallyEq hkl
  rw [← sub_self r] at hd
  simpa [mul_smul_comm, smul_mul_assoc] using hd.comp_sub_const r r

/-- The field strength transported back to `x` along the segment from `x` to `x + s n` is interval
integrable as soon as it is bounded: it is measurable because it is a derivative. -/
theorem intervalIntegrable_mul_mul_of_hasFieldStrengthAt [CompleteSpace 𝔸] {E : ℝ → 𝔸} {c s : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 s, W.HasFieldStrengthAt ρ n v (E t) (x + t • n))
    (hE : ∀ t ∈ Set.uIcc 0 s, ‖ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x)‖ ≤ c) :
    IntervalIntegrable (fun t => ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x))
      volume 0 s := by
  obtain ⟨k, -, -, hd⟩ := exists_hasDerivAt_parallelogramLink h
  have hae {p : ℝ → Prop} (hp : ∀ t ∈ Set.uIcc 0 s, p t) :
      ∀ᵐ t ∂volume.restrict (Set.uIoc 0 s), p t :=
    ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => hp t (Set.uIoc_subset_uIcc ht)
  refine (intervalIntegrable_const (c := c)).mono_fun' ?_ (hae hE)
  refine ((stronglyMeasurable_deriv k).const_smul (-Complex.I)).aestronglyMeasurable.congr
    (hae fun t ht => ?_)
  rw [Pi.smul_apply, (hd t ht).deriv, smul_smul]
  simp

/-- **Variation of a straight link.** Displacing the segment from `x` to `x + s n` by `ε v` changes
the link, to first order in `ε`, by `i ∫₀ˢ dt 𝒲[x, x + t n] g F(n, v)(x + t n) 𝒲[x + t n, x]`.
Only the field strength on the segment enters, and both signs of `s` are allowed. -/
theorem hasDerivAt_parallelogramLink [CompleteSpace 𝔸] {E : ℝ → 𝔸} {s : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 s, W.HasFieldStrengthAt ρ n v (E t) (x + t • n))
    (hi : IntervalIntegrable (fun t => ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x))
      volume 0 s) :
    HasDerivAt (fun ε : ℝ => ρ (W.parallelogramLink x (s • n) (ε • v)))
      (Complex.I • ∫ t in (0 : ℝ)..s, ρ (W x (x + t • n)) * E t * ρ (W (x + t • n) x)) 0 := by
  obtain ⟨k, hk0, hk, hd⟩ := exists_hasDerivAt_parallelogramLink h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.smul Complex.I)
  rw [intervalIntegral.integral_smul, hk0, sub_zero] at hint
  exact hint ▸ hk s Set.right_mem_uIcc

/-- **The field strength of a linear abelian potential.** The link of the potential
`A(z) · w = B z w`, in the defining representation of `U(1)`, has the constant field strength
`F(n, v) = B n v - B v n`. -/
theorem hasFieldStrengthAt_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n v x : V) :
    (ofBilin B).HasFieldStrengthAt Circle.coeHom n v ((B n v - B v n : ℝ) : ℂ) x := by
  have he (s ε : ℝ) : Circle.coeHom ((ofBilin B).parallelogramLink x (s • n) (ε • v)) =
      Complex.exp (ε * (s * (Complex.I * (B n v - B v n : ℝ)))) := by
    rw [parallelogramLink_def, pathLink_staplePath_ofBilin, apply_swap_eq_inv _ x, mul_right_comm,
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
