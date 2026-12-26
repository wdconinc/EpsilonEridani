/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.QuarkSpinor
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Derivative
public import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The light-cone constraint on a quark field

For a fixed flavour of mass `m`, the Dirac equation implies
`2 i D⁺ ψ₋ = (i /D_T + m) γ⁺ ψ₊`. Here `ψ₊` and `ψ₋` are the twist-one and twist-two
projections of the quark field. Eliminating the latter is the first step in reducing
twist-three bilinears by the equations of motion.

The inverse of `D⁺` needs a boundary prescription. We integrate along `x + t n₋`, transporting
each colour vector back to `x` by the straight gauge link in the representation `ρ`.
`SatisfiesDiracEquationAt.hasDerivAt_badComponent` identifies the derivative of the transported
bad component. `badComponent_eq_add_integral` reconstructs it from the good field and its
initial value. The latter is the integration constant (the longitudinal zero mode in light-cone
gauge). No decay at infinity or exclusion of zero modes is implicit.

We work with classical fields. Transport is given by `TMD.GaugeLink`, with differentiability
required of the transported field. The derivative in direction `v` is taken at `s = 0` after
transport from `x + s v` to `x`. Thus the transverse derivative includes the gauge field even
in light-cone gauge. With `W = P exp(-i g ∫ A)` the convention is `D = ∂ - i g A`.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D1 (1970) 2901.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open Fermion Fermion.Dirac LinearMap.BilinForm MeasureTheory
open Lorentz.Vector (minkowskiProduct basis)

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

namespace QuarkSpinor

open EpsilonEridani.Particles.Parton.QuarkSpinor (endLift endLift_apply endLift_endLift)

variable {C : Type*} [AddCommGroup C] [Module ℂ C]

/-- The good (twist-one) component of a quark spinor in the light-cone basis `L`. -/
def goodComponent : Module.End ℂ (QuarkSpinor C) :=
  endLift L.goodProjector

/-- The bad (twist-two) component of a quark spinor in the light-cone basis `L`. -/
def badComponent : Module.End ℂ (QuarkSpinor C) :=
  endLift L.badProjector

variable (ψ : QuarkSpinor C)

@[simp]
theorem goodComponent_apply (ℓ : Module.Dual ℂ Dirac) :
    goodComponent L ψ ℓ = ψ (ℓ ∘ₗ L.goodProjector) :=
  endLift_apply _ _ _

@[simp]
theorem badComponent_apply (ℓ : Module.Dual ℂ Dirac) :
    badComponent L ψ ℓ = ψ (ℓ ∘ₗ L.badProjector) :=
  endLift_apply _ _ _

/-- The two light-cone components recover the full quark spinor. -/
@[simp]
theorem goodComponent_add_badComponent : goodComponent L ψ + badComponent L ψ = ψ := by
  rw [goodComponent, badComponent, ← LinearMap.add_apply, ← map_add]
  simp

@[simp]
theorem goodComponent_goodComponent : goodComponent L (goodComponent L ψ) = goodComponent L ψ := by
  rw [goodComponent, endLift_endLift, L.goodProjector_mul_self]

@[simp]
theorem badComponent_badComponent : badComponent L (badComponent L ψ) = badComponent L ψ := by
  rw [badComponent, endLift_endLift, L.badProjector_mul_self]

@[simp]
theorem goodComponent_badComponent : goodComponent L (badComponent L ψ) = 0 := by
  rw [goodComponent, badComponent, endLift_endLift, L.goodProjector_mul_badProjector_eq_zero,
    map_zero, LinearMap.zero_apply]

@[simp]
theorem badComponent_goodComponent : badComponent L (goodComponent L ψ) = 0 := by
  rw [badComponent, goodComponent, endLift_endLift, L.badProjector_mul_goodProjector_eq_zero,
    map_zero, LinearMap.zero_apply]

/-- The real-bilinear map `(v, w) ↦ D v (ℓ ∘ /w)` of a spinor-valued differential `D` tested against
`ℓ`. Its contraction with the inverse metric is the test of `/D` against `ℓ`. -/
def slashBilin (D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C) (ℓ : Module.Dual ℂ Dirac) :
    Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] C :=
  (LinearMap.lcomp ℝ C ((LinearMap.compRight ℝ ℓ).comp gammaMatrix)).comp
    ((LinearMap.restrictScalarsₗ ℝ ℂ _ _ ℝ).comp D)

@[simp]
theorem slashBilin_apply (D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C) (ℓ : Module.Dual ℂ Dirac)
    (v w : Lorentz.Vector) : slashBilin D ℓ v w = D v (ℓ ∘ₗ gammaMatrix w) := by
  simp only [slashBilin, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply, LinearMap.compRight_apply]

end QuarkSpinor

open HigherTwist.QuarkSpinor

variable {G C : Type*} [Group G] [NormedAddCommGroup C] [NormedSpace ℂ C]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* (C →L[ℂ] C)) (m : ℝ)
  (ψ : Lorentz.Vector → QuarkSpinor C)

/-- The classical quark Dirac equation `i /D ψ = m ψ` at `x`. The real-linear differential
`D` is specified by differentiating straight-link transports. The slash contracts the
derivative and Clifford multiplication with the Cartesian inverse metric. -/
def SatisfiesDiracEquationAt (x : Lorentz.Vector) : Prop :=
  ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
    (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
    ∀ ℓ : Module.Dual ℂ Dirac,
      Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
        D (minkowskiMatrix μ μ • basis μ) (ℓ ∘ₗ gammaMatrix (basis μ))) = (m : ℂ) • ψ x ℓ

variable {W ρ m ψ} in
theorem satisfiesDiracEquationAt_iff {x : Lorentz.Vector} :
    SatisfiesDiracEquationAt W ρ m ψ x ↔
    ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
      (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
      ∀ ℓ : Module.Dual ℂ Dirac,
        Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
          D (minkowskiMatrix μ μ • basis μ) (ℓ ∘ₗ gammaMatrix (basis μ))) =
          (m : ℂ) • ψ x ℓ := Iff.rfl

variable {W ρ m ψ} in
/-- The Cartesian slash contraction splits as `γ⁻ D⁺ + γ⁺ D⁻ + /D_T` in any light-cone
basis. Projecting both slots of the inverse metric gives its transverse part. -/
theorem satisfiesDiracEquationAt_iff_lightCone {x : Lorentz.Vector} :
    SatisfiesDiracEquationAt W ρ m ψ x ↔
    ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
      (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
      ∀ ℓ : Module.Dual ℂ Dirac,
        Complex.I • (D L.nMinus (ℓ ∘ₗ gammaMatrix L.nPlus) +
          D L.nPlus (ℓ ∘ₗ gammaMatrix L.nMinus) +
          ∑ μ : Fin 1 ⊕ Fin 3, D (L.transverseProj (minkowskiMatrix μ μ • basis μ))
            (ℓ ∘ₗ gammaMatrix (L.transverseProj (basis μ)))) = (m : ℂ) • ψ x ℓ := by
  rw [satisfiesDiracEquationAt_iff]
  refine exists_congr fun D => and_congr_right fun _ => forall_congr' fun ℓ => ?_
  -- Pair the two real-linear slots (derivative and Clifford multiplication) against ℓ.
  simp only [← slashBilin_apply, map_smul, LinearMap.smul_apply,
    EpsilonEridani.sum_minkowskiMatrix_smul_eq_add_transverseProj L (slashBilin D ℓ)]

variable {W ρ m ψ} in
/-- **Translation of the Dirac equation.** If the field `χ` translated by `c` is the image of `ψ`
under a colour operator `B`, and `B` intertwines the links with the translated links, the Dirac
equation passes from `ψ` at `x` to `χ` at `x + c`. -/
theorem SatisfiesDiracEquationAt.translate {χ : Lorentz.Vector → QuarkSpinor C}
    {x c : Lorentz.Vector} (h : SatisfiesDiracEquationAt W ρ m ψ x) (B : C →L[ℂ] C)
    (hχ : ∀ z ℓ, χ (z + c) ℓ = B (ψ z ℓ))
    (hW : ∀ a b y, ρ (W (a + c) (b + c)) (B y) = B (ρ (W a b) y)) :
    SatisfiesDiracEquationAt W ρ m χ (x + c) := by
  obtain ⟨D, hD, hE⟩ := satisfiesDiracEquationAt_iff.1 h
  refine satisfiesDiracEquationAt_iff.2
    ⟨((LinearMap.llcomp ℂ (Module.Dual ℂ Dirac) C C B.toLinearMap).restrictScalars ℝ).comp D,
      fun v ℓ => ?_, fun ℓ => ?_⟩
  · have hd := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD v ℓ)
    refine hd.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [add_right_comm x c, hχ, hW, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']
  · have hE' := congrArg B (hE ℓ)
    rw [map_smul, map_smul, map_sum] at hE'
    simpa only [hχ, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.llcomp_apply, ContinuousLinearMap.coe_coe] using hE'

/-- The source `(2i)⁻¹ (i /D_T + m) γ⁺ ψ` for the twist-two quark component, tested
against `ℓ`. Only the twist-one projection of `ψ` contributes. The transverse derivatives
are meaningful when the transported components are differentiable, as required in
`SatisfiesDiracEquationAt`. -/
def badComponentSource (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) : C :=
  (2 * Complex.I)⁻¹ •
    (Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
      let v := L.transverseProj (minkowskiMatrix μ μ • basis μ)
      W.covariantDerivAlong ρ x v (fun s => ψ (x + s • v)
        (ℓ ∘ₗ (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus))) 0) +
      (m : ℂ) • ψ x (ℓ ∘ₗ gammaMatrix L.nMinus))

theorem badComponentSource_apply (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) :
    badComponentSource L W ρ m ψ x ℓ =
      (2 * Complex.I)⁻¹ •
        (Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
          let v := L.transverseProj (minkowskiMatrix μ μ • basis μ)
          W.covariantDerivAlong ρ x v (fun s => ψ (x + s • v)
            (ℓ ∘ₗ (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus))) 0) +
          (m : ℂ) • ψ x (ℓ ∘ₗ gammaMatrix L.nMinus)) := (rfl)

/-- The source factors through the good projection, including in its derivative term. -/
@[simp]
theorem badComponentSource_goodComponent :
    badComponentSource L W ρ m (fun y => goodComponent L (ψ y)) =
      badComponentSource L W ρ m ψ := by
  funext x ℓ
  simp only [badComponentSource_apply, goodComponent_apply, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp, mul_assoc, L.gammaMatrix_nMinus_mul_goodProjector]

/-- A purely bad field contributes no source. -/
@[simp]
theorem badComponentSource_badComponent :
    badComponentSource L W ρ m (fun y => badComponent L (ψ y)) = 0 := by
  funext x ℓ
  simp [badComponentSource_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, mul_assoc,
    L.gammaMatrix_nMinus_mul_badProjector_eq_zero]

/-- Projecting the output onto the bad subspace leaves the source unchanged. -/
@[simp]
theorem badComponentSource_comp_badProjector (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) :
    badComponentSource L W ρ m ψ x (ℓ ∘ₗ L.badProjector) =
      badComponentSource L W ρ m ψ x ℓ := by
  -- Keep explicit proofs of composition rewrites so the kernel need not reduce gamma matrices.
  simp -implicitDefEqProofs only [badComponentSource_apply, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp,
    (L.commute_badProjector_gammaMatrix_of_mem_transverse
      (L.isProj_transverseProj.map_mem _)).left_comm, L.badProjector_mul_gammaMatrix_nMinus]

/-- The good projection of the source vanishes. -/
@[simp]
theorem badComponentSource_comp_goodProjector (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) :
    badComponentSource L W ρ m ψ x (ℓ ∘ₗ L.goodProjector) = 0 := by
  simp -implicitDefEqProofs [badComponentSource_apply, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp,
    (L.commute_goodProjector_gammaMatrix_of_mem_transverse
      (L.isProj_transverseProj.map_mem _)).left_comm,
    L.goodProjector_mul_gammaMatrix_nMinus_eq_zero]

variable {L W ρ m ψ}

open scoped Topology

variable (L W ρ m) in
/-- Only the germ of the field at the base point enters the transverse derivatives
and the mass term of the source. -/
theorem badComponentSource_congr {χ : Lorentz.Vector → QuarkSpinor C} {x : Lorentz.Vector}
    (h : ψ =ᶠ[𝓝 x] χ) :
    badComponentSource L W ρ m ψ x = badComponentSource L W ρ m χ x := by
  funext ℓ
  have hd (v : Lorentz.Vector) (k : Module.Dual ℂ Dirac) :
      W.covariantDerivAlong ρ x v (fun s => ψ (x + s • v) k) 0 =
        W.covariantDerivAlong ρ x v (fun s => χ (x + s • v) k) 0 := by
    have ht : Filter.Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun s : ℝ => x + s • v) by fun_prop).tendsto 0
    exact W.covariantDerivAlong_congr ρ x v ((h.comp_tendsto ht).fun_comp (· k))
  simp only [badComponentSource_apply, hd, h.eq_of_nhds]

variable (L) in
/-- The local constraint `D⁺ ψ₋ = (2i)⁻¹ (i /D_T + m) γ⁺ ψ₊`, with the link based at
the point where the derivative is taken. -/
theorem SatisfiesDiracEquationAt.hasDerivAt_badComponent_zero {x : Lorentz.Vector}
    (h : SatisfiesDiracEquationAt W ρ m ψ x) (ℓ : Module.Dual ℂ Dirac) :
    HasDerivAt (fun s : ℝ => ρ (W x (x + s • L.nMinus))
      (badComponent L (ψ (x + s • L.nMinus)) ℓ)) (badComponentSource L W ρ m ψ x ℓ) 0 := by
  obtain ⟨D, hD, hEq⟩ := (satisfiesDiracEquationAt_iff_lightCone L).mp h
  -- Apply γ⁺ to the full equation. It kills the D⁻ term and anticommutes through /D_T.
  have he := hEq (ℓ ∘ₗ gammaMatrix L.nMinus)
  simp -implicitDefEqProofs only [LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    L.gammaMatrix_nMinus_mul_self_eq_zero,
    L.gammaMatrix_nMinus_mul_gammaMatrix_nPlus_eq_two_smul_badProjector, two_smul ℂ,
    L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero
      (L.plus_transverseProj_eq_zero _), LinearMap.comp_neg, LinearMap.comp_add,
    LinearMap.comp_zero, map_add, map_zero, add_zero, map_neg, Finset.sum_neg_distrib] at he
  suffices hs : badComponentSource L W ρ m ψ x ℓ = D L.nMinus (ℓ ∘ₗ L.badProjector) by
    simp only [hs, badComponent_apply]
    exact hD _ _
  simp only [badComponentSource_apply, W.covariantDerivAlong_zero_eq_of_hasDerivAt ρ x _ (hD _ _),
    ← he]
  rw [inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  module

variable (L) in
/-- After parallel transport to a common base point, the covariant constraint is an
ordinary derivative in the light-cone parameter. -/
theorem SatisfiesDiracEquationAt.hasDerivAt_badComponent {x : Lorentz.Vector} {t : ℝ}
    (h : SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus)) (ℓ : Module.Dual ℂ Dirac) :
    HasDerivAt (fun s : ℝ => ρ (W x (x + s • L.nMinus))
      (badComponent L (ψ (x + s • L.nMinus)) ℓ))
      (ρ (W x (x + t • L.nMinus)) (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)) t := by
  -- Move the local derivative from zero to t, then compose the two collinear links.
  have hd := h.hasDerivAt_badComponent_zero L ℓ
  have ht := ((ρ (W x (x + t • L.nMinus))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using hd))
  have he (s : ℝ) : x + t • L.nMinus + (s - t) • L.nMinus = x + s • L.nMinus := by
    module
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', he,
    W.map_apply_map_apply_add_smul ρ] at ht
  exact ht

/-- Equal sources on the null segment and equal initial bad components determine equal
bad components at the endpoint. No integrability assumption is needed. -/
theorem badComponent_eq_of_badComponentSource_eq {χ : Lorentz.Vector → QuarkSpinor C}
    {x : Lorentz.Vector} {b : ℝ}
    (hψ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (hχ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m χ (x + t • L.nMinus))
    (hs : ∀ t ∈ Set.uIcc 0 b, badComponentSource L W ρ m ψ (x + t • L.nMinus) =
      badComponentSource L W ρ m χ (x + t • L.nMinus))
    (hb : badComponent L (ψ x) = badComponent L (χ x)) :
    badComponent L (ψ (x + b • L.nMinus)) = badComponent L (χ (x + b • L.nMinus)) := by
  refine LinearMap.ext fun ℓ => ?_
  have hd (t) (ht : t ∈ Set.uIcc 0 b) := by
    have h := ((hψ t ht).hasDerivAt_badComponent L ℓ).sub
      ((hχ t ht).hasDerivAt_badComponent L ℓ)
    rw [hs t ht, sub_self] at h
    exact h
  have bound := (convex_uIcc (𝕜 := ℝ) 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h₀ := LinearMap.congr_fun hb ℓ
  apply W.map_apply_injective ρ x (x + b • L.nMinus)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at bound
  simpa only [Pi.sub_apply, zero_smul, add_zero, h₀, sub_self, sub_eq_zero] using bound

/-- Agreement of the good fields near each point of the null segment gives uniqueness
of the bad component from its initial value. -/
theorem badComponent_eq_of_goodComponent_eq {χ : Lorentz.Vector → QuarkSpinor C}
    {x : Lorentz.Vector} {b : ℝ}
    (hψ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (hχ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m χ (x + t • L.nMinus))
    (hg : ∀ t ∈ Set.uIcc 0 b, (fun y => goodComponent L (ψ y)) =ᶠ[𝓝 (x + t • L.nMinus)]
      fun y => goodComponent L (χ y))
    (hb : badComponent L (ψ x) = badComponent L (χ x)) :
    badComponent L (ψ (x + b • L.nMinus)) = badComponent L (χ (x + b • L.nMinus)) := by
  apply badComponent_eq_of_badComponentSource_eq hψ hχ _ hb
  intro t ht
  simpa only [badComponentSource_goodComponent] using
    badComponentSource_congr L W ρ m (hg t ht)

variable [CompleteSpace C]

/-- **Elimination of the twist-two quark component.** The straight-link inverse of `D⁺`
reconstructs the bad field at the end of the segment, transported to the base point, from
the initial bad component and the source of the good field. Both signs of `b` are allowed. -/
theorem badComponent_eq_add_integral {x : Lorentz.Vector} {b : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (ℓ : Module.Dual ℂ Dirac)
    (hi : IntervalIntegrable (fun t => ρ (W x (x + t • L.nMinus))
      (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)) volume 0 b) :
    ρ (W x (x + b • L.nMinus)) (badComponent L (ψ (x + b • L.nMinus)) ℓ) =
      badComponent L (ψ x) ℓ + ∫ t in (0 : ℝ)..b, ρ (W x (x + t • L.nMinus))
        (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ) := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (h t ht).hasDerivAt_badComponent L ℓ) hi
  simp [ht]

/-- In light-cone gauge the longitudinal transport drops out of the inverse derivative.
The transverse links in the source remain. -/
theorem badComponent_eq_add_integral_of_isAxialGauge {x : Lorentz.Vector} {b : ℝ}
    (hW : W.IsAxialGauge L.nMinus)
    (h : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (ℓ : Module.Dual ℂ Dirac)
    (hi : IntervalIntegrable (fun t => badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)
      volume 0 b) :
    badComponent L (ψ (x + b • L.nMinus)) ℓ =
      badComponent L (ψ x) ℓ + ∫ t in (0 : ℝ)..b,
        badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ := by
  rw [TMD.GaugeLink.isAxialGauge_iff] at hW
  simpa only [hW x, map_one, one_apply_eq_self] using
    badComponent_eq_add_integral h ℓ (by
      simpa only [hW x, map_one, one_apply_eq_self] using hi)

end EpsilonEridani.Particles.Parton.HigherTwist
