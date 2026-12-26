/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Sqrt
public import TauCeti.MeasureTheory.Measure.WithDensity
import EpsilonEridani.Relativity.LorentzGroup.Boosts.ApplyExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.ContinuousAction
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Measurable

/-!
# The Lorentz-invariant one-body phase-space measure

A particle of mass `m` in `d` spatial dimensions has four-momenta on the mass shell
`p⁰ = E(p) = √(m² + |p|²)`, parametrised by the spatial momentum `p ∈ ℝᵈ` (see
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell` for the shell and the map
`massShellMap` a Lorentz transformation induces on it). The invariant one-body measure is

  `d^d p / (2 E(p))`,

Lebesgue measure on the spatial momenta with density `1 / (2E)`. Its invariance under orthochronous
Lorentz transformations is the reason phase space is written this way: such a transformation `Λ`
moves the point `(E(p), p)` to another point of the shell. The induced map on spatial momenta does
not preserve `d^d p`, but its Jacobian `E(Λp) / E(p)` is cancelled exactly by the density.

* `oneBodyMeasure m` is `d^d p / (2E)`, a σ-finite measure on `EuclideanSpace ℝ (Fin d)`. The
  massless case `m = 0` is included: `1 / (2E)` blows up as `p → 0`, but the density is
  evaluated as `0` at `p = 0` itself (the real inverse of `0` is `0`), and for `d ≥ 1` the
  point `{0}` is Lebesgue-null anyway.
* `measurePreserving_massShellMap_boost`: a boost along any coordinate axis preserves
  `oneBodyMeasure m`. Along the boost axis, at fixed transverse momentum `p_⊥`, the energy is
  `√(m² + |p_⊥|² + q²)` and the boost acts as `q ↦ γ (q - β E)`, a bijection of the line with
  derivative `E' / E`, where `E' = γ (E - β q)` is the boosted energy.
* `measurePreserving_oneBodyMeasure_linearIsometryEquiv`: every linear isometry of the spatial
  momenta, a rotation or reflection, preserves it, since it preserves `d^d p` and `|p|`, hence
  `E`. A Lorentz transformation with time-time entry `1` acts on `p` as such an isometry,
  `LorentzGroup.spatialLinearIsometryEquiv`, so it preserves the measure as well
  (`measurePreserving_massShellMap_of_timeComponent_eq_one`), in particular every element of
  Physlib's subgroup `LorentzGroup.Rotations d` (`measurePreserving_massShellMap_rotation`).

* `measurePreserving_massShellMap_of_isOrthochronous` extends the invariance to every
  orthochronous Lorentz transformation, including the restricted group.
* `massShellMeasure m` transports the chart measure to the space of four-momenta using
  `onShellMomentum m`. It is concentrated on the nonnegative-energy mass shell, and
  `measurePreserving_smul_massShellMeasure_of_isOrthochronous` gives its orthochronous Lorentz
  invariance directly on four-vectors.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics*, Wiley (1973), for the invariant
  one-particle phase space and its orthochronous Lorentz invariance.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Kinematics
namespace PhaseSpace

open MeasureTheory LorentzGroup
open scoped ENNReal Lorentz.Vector

variable {d : ℕ}

/-! ### The one-body measure -/

/-- The one-body phase-space measure `d^d p / (2 E(p))` on the spatial momenta of a particle
of mass `m`, invariant under orthochronous Lorentz transformations. -/
def oneBodyMeasure (m : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun p => ENNReal.ofReal (2 * onShellEnergy m p)⁻¹

/-- Defining expression for `oneBodyMeasure`. -/
theorem oneBodyMeasure_def (m : ℝ) :
    oneBodyMeasure (d := d) m =
      volume.withDensity fun p => ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ :=
  (rfl)

instance (m : ℝ) : SigmaFinite (oneBodyMeasure (d := d) m) := by
  rw [oneBodyMeasure_def]
  exact SigmaFinite.withDensity_ofReal _

private theorem measurable_density (m : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ :=
  ENNReal.measurable_ofReal.comp ((continuous_onShellEnergy m).measurable.const_mul 2).inv

/-- The `oneBodyMeasure m` of a set is the integral of the weight `1 / (2E)` over it. -/
theorem oneBodyMeasure_apply (m : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    oneBodyMeasure m s = ∫⁻ p in s, ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ := by
  rw [oneBodyMeasure_def, withDensity_apply' _ s]

/-- Integrating against `oneBodyMeasure m` is integrating against Lebesgue measure with the
weight `1 / (2E)`. -/
theorem lintegral_oneBodyMeasure (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ p, f p ∂oneBodyMeasure m = ∫⁻ p, ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ * f p :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_density m)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f

/-! ### Boosts along a coordinate axis -/

/-- On the line `d = 1`, the energy at mass `√a` of the momentum `q` is `√(a + q²)`. -/
private theorem onShellEnergy_sqrt_single {a : ℝ} (ha : 0 ≤ a) (q : ℝ) :
    onShellEnergy √a (WithLp.toLp 2 ![q] : EuclideanSpace ℝ (Fin 1)) = √(a + q ^ 2) := by
  rw [onShellEnergy_def, Real.sq_sqrt ha, EuclideanSpace.norm_sq_eq]
  simp

/-- On the line `d = 1` at mass `√a`, the boost acts as `q ↦ γ (q - β √(a + q²))`. -/
private theorem massShellMap_boost_single {a β : ℝ} (ha : 0 ≤ a) (hβ : |β| < 1) (q : ℝ) :
    massShellMap (boost 0 β hβ) √a (WithLp.toLp 2 ![q] : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 ![γ β * (q - β * √(a + q ^ 2))] := by
  ext j
  obtain rfl := Subsingleton.elim j 0
  rw [massShellMap_boost_apply_self, onShellEnergy_sqrt_single ha]
  simp

/-- In `1 + 1` dimensions with transverse mass `√a`, the boosted momentum
`q' = γ (q - β E)` has energy `E' = γ (E - β q)`: the case `d = 1`, `m = √a` of
`onShellEnergy_massShellMap_boost`. -/
private theorem sqrt_add_sq_boost {a β : ℝ} (q : ℝ) (ha : 0 ≤ a) (hβ : |β| < 1) :
    √(a + (γ β * (q - β * √(a + q ^ 2))) ^ 2) = γ β * (√(a + q ^ 2) - β * q) := by
  have h := onShellEnergy_massShellMap_boost 0 hβ √a
    (WithLp.toLp 2 ![q] : EuclideanSpace ℝ (Fin 1))
  rw [massShellMap_boost_single ha, onShellEnergy_sqrt_single ha,
    onShellEnergy_sqrt_single ha] at h
  simpa using h

/-- The boost with velocity `-β` undoes the boost with velocity `β` on the line of transverse
mass `√a`: the case `d = 1`, `m = √a` of `massShellMap_boost_neg_boost`. -/
private theorem boost_neg_boost {a β : ℝ} (q : ℝ) (ha : 0 ≤ a) (hβ : |β| < 1) :
    γ (-β) * (γ β * (q - β * √(a + q ^ 2)) - -β * √(a + (γ β * (q - β * √(a + q ^ 2))) ^ 2))
      = q := by
  have h := congrArg (· 0) (massShellMap_boost_neg_boost 0 hβ √a
    (WithLp.toLp 2 ![q] : EuclideanSpace ℝ (Fin 1)))
  simp only [massShellMap_boost_single ha] at h
  simpa using h

/-- On the line of transverse mass `√a`, a positive energy strictly exceeds `β q`: the case
`d = 1`, `m = √a` of `abs_mul_apply_lt_onShellEnergy`. -/
private theorem mul_lt_sqrt_add_sq {a β : ℝ} (q : ℝ) (ha : 0 ≤ a) (hβ : |β| < 1)
    (hE : 0 < √(a + q ^ 2)) : β * q < √(a + q ^ 2) := by
  have h := abs_mul_apply_lt_onShellEnergy hβ √a
    (p := (WithLp.toLp 2 ![q] : EuclideanSpace ℝ (Fin 1)))
    (by rw [onShellEnergy_sqrt_single ha]; exact hE) 0
  rw [onShellEnergy_sqrt_single ha] at h
  exact (le_abs_self _).trans_lt (by simpa using h)

/-- Away from `q = 0`, where `√(a + q²)` may fail to be differentiable when `a = 0`, the
one-dimensional boost `q ↦ γ (q - β √(a + q²))` has derivative `γ (1 - β q / √(a + q²))`. -/
private theorem hasDerivAt_boost_single {a q : ℝ} (β : ℝ) (ha : 0 ≤ a) (hq : q ≠ 0) :
    HasDerivAt (fun q => γ β * (q - β * √(a + q ^ 2))) (γ β * (1 - β * (q / √(a + q ^ 2))))
      q := by
  have h : HasDerivAt (fun q => √(a + q ^ 2)) (q / √(a + q ^ 2)) q := by
    simpa only [add_comm (_ ^ 2) a] using
      Real.hasDerivAt_sqrt_sq_add (p := a) q (by positivity)
  exact ((hasDerivAt_id' q).sub (h.const_mul β)).const_mul (γ β)

/-- The one-dimensional core of boost invariance: on the line of transverse mass `√a`, the
measure `dq / (2 √(a + q²))` is invariant under the boost `q ↦ γ (q - β √(a + q²))`. -/
private theorem map_withDensity_boost {a β : ℝ} (ha : 0 ≤ a) (hβ : |β| < 1) :
    (volume.withDensity fun q => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹).map
        (fun q => γ β * (q - β * √(a + q ^ 2))) =
      volume.withDensity fun q => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ := by
  set g : ℝ → ℝ := fun q => γ β * (q - β * √(a + q ^ 2)) with hg
  set w : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ with hw
  have hβ' : |-β| < 1 := by rwa [abs_neg]
  -- `g` is a bijection of `ℝ`, with inverse the boost with velocity `-β`
  have hinv : Function.LeftInverse (fun y => γ (-β) * (y - -β * √(a + y ^ 2))) g :=
    fun q => boost_neg_boost q ha hβ
  have hinv' : Function.RightInverse (fun y => γ (-β) * (y - -β * √(a + y ^ 2))) g := by
    intro y
    simpa only [neg_neg, hg] using boost_neg_boost y ha hβ'
  have hbij : Function.Bijective g := ⟨hinv.injective, hinv'.surjective⟩
  have hderiv : ∀ q ∈ ({0}ᶜ : Set ℝ),
      HasDerivWithinAt g (γ β * (1 - β * (q / √(a + q ^ 2)))) {0}ᶜ q := fun q hq =>
    (hasDerivAt_boost_single β ha (Set.mem_compl_singleton_iff.mp hq)).hasDerivWithinAt
  have key := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := w)
    (measurableSet_singleton 0).compl hderiv hbij.injective.injOn
  rw [Set.image_compl_eq hbij, Set.image_singleton, restrict_compl_singleton,
    restrict_compl_singleton] at key
  refine (congrArg (Measure.map g) ?_).trans key
  -- off `q = 0`, the Jacobian `E' / E` cancels against the density `1 / (2 E')` at the image
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with q hq
  have hq : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have hE : 0 < √(a + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hE' : 0 < √(a + q ^ 2) - β * q := sub_pos.2 (mul_lt_sqrt_add_sq q ha hβ hE)
  have hγ := γ_pos hβ
  have hd : γ β * (1 - β * (q / √(a + q ^ 2))) =
      γ β * (√(a + q ^ 2) - β * q) / √(a + q ^ 2) := by
    field_simp [hE.ne']
  -- with `E = √(a + q²)` and `E' = γ (E - β q)`: `(E' / E) / (2 E') = 1 / (2 E)`
  have hJ : γ β * (√(a + q ^ 2) - β * q) / √(a + q ^ 2) *
      (2 * (γ β * (√(a + q ^ 2) - β * q)))⁻¹ = (2 * √(a + q ^ 2))⁻¹ := by
    have cancel : ∀ {E y c : ℝ}, E ≠ 0 → y ≠ 0 → c ≠ 0 →
        c * y / E * (2 * (c * y))⁻¹ = (2 * E)⁻¹ :=
      fun h₁ h₂ h₃ => by field_simp
    exact cancel hE.ne' hE'.ne' hγ.ne'
  simp only [hg, hw]
  rw [sqrt_add_sq_boost q ha hβ, ← ENNReal.ofReal_mul (abs_nonneg _), hd,
    abs_of_pos (by positivity), hJ]

/-- The one-dimensional boost invariance, integrated against a measurable function. -/
private theorem lintegral_comp_boost {a β : ℝ} (ha : 0 ≤ a) (hβ : |β| < 1) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ q, ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ * h (γ β * (q - β * √(a + q ^ 2))) =
      ∫⁻ q, ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ * h q := by
  have hw : Measurable fun q : ℝ => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ := by fun_prop
  have hfin : ∀ᵐ q : ℝ, ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹ < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmp : MeasurePreserving (fun q => γ β * (q - β * √(a + q ^ 2)))
      (volume.withDensity fun q => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹)
      (volume.withDensity fun q => ENNReal.ofReal (2 * √(a + q ^ 2))⁻¹) :=
    ⟨by fun_prop, map_withDensity_boost ha hβ⟩
  exact ((lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw hfin _).symm.trans
    (hmp.lintegral_comp hh)).trans
      (lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw hfin h)

private theorem lintegral_comp_massShellMap_boost (i : Fin d) {β : ℝ} (hβ : |β| < 1) (m : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (massShellMap (boost i β hβ) m p) ∂oneBodyMeasure m =
      ∫⁻ p, f p ∂oneBodyMeasure m := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  -- split `p` into its component `q` along the boost axis and the transverse rest `r`
  set e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  have hsymm : ∀ q r, e.symm (q, r) = WithLp.toLp 2 (Fin.insertNth i q r) := fun q r => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hE : ∀ q r, onShellEnergy m (e.symm (q, r)) = √((m ^ 2 + ∑ k, r k ^ 2) + q ^ 2) := by
    intro q r
    rw [hsymm, onShellEnergy_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.norm_eq_abs,
      sq_abs]
    congr 1
    ring
  have hT : ∀ q r, massShellMap (boost i β hβ) m (e.symm (q, r)) =
      e.symm (γ β * (q - β * √((m ^ 2 + ∑ k, r k ^ 2) + q ^ 2)), r) := by
    intro q r
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · rw [massShellMap_boost_apply_self, hE, hsymm, hsymm]
      simp
    · rw [massShellMap_boost_apply_of_ne (Fin.succAbove_ne i k), hsymm, hsymm]
      simp
  have hmeas : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      Measurable g → Measurable fun x : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (2 * onShellEnergy m (e.symm x))⁻¹ * f (g (e.symm x)) := fun g hg =>
    ((measurable_density m).comp e.symm.measurable).mul (hf.comp (hg.comp e.symm.measurable))
  have hm₂ : Measurable fun x : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (2 * onShellEnergy m (e.symm x))⁻¹ * f (e.symm x) :=
    hmeas id measurable_id
  rw [lintegral_oneBodyMeasure, lintegral_oneBodyMeasure,
    ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding,
    ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod_symm _ (hmeas _ (continuous_massShellMap _ m).measurable).aemeasurable,
    lintegral_prod_symm _ hm₂.aemeasurable]
  -- at fixed transverse momentum this is the one-dimensional statement
  refine lintegral_congr fun r => ?_
  simp only [hT, hE]
  exact lintegral_comp_boost (by positivity) hβ
    (hf.comp (e.symm.measurable.comp measurable_prodMk_right))

/-- **Boost invariance.** A boost along a coordinate axis preserves the one-body measure
`d^d p / (2E)`, for every mass `m`, the massless case included. -/
theorem measurePreserving_massShellMap_boost (i : Fin d) {β : ℝ} (hβ : |β| < 1) (m : ℝ) :
    MeasurePreserving (massShellMap (boost i β hβ) m) (oneBodyMeasure m)
      (oneBodyMeasure m) :=
  ⟨(continuous_massShellMap _ m).measurable, Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf (continuous_massShellMap _ m).measurable]
    exact lintegral_comp_massShellMap_boost i hβ m hf⟩

/-! ### Rotations and spatial reflections -/

/-- A linear isometry of the spatial momenta — a rotation or
reflection — preserves the one-body measure, since it preserves Lebesgue measure and `|p|`, hence
the energy. -/
theorem measurePreserving_oneBodyMeasure_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    MeasurePreserving L (oneBodyMeasure m) (oneBodyMeasure m) := by
  refine ⟨L.continuous.measurable, ?_⟩
  rw [oneBodyMeasure_def, ← L.coe_toMeasurableEquiv, MeasurableEquiv.map_withDensity,
    L.coe_toMeasurableEquiv, L.measurePreserving.map_eq]
  congr 1
  funext q
  rw [L.coe_symm_toMeasurableEquiv, onShellEnergy_def, onShellEnergy_def, L.symm.norm_map]

/-- A Lorentz transformation with time-time entry `1` — a spatial rotation or reflection —
preserves the one-body measure. -/
theorem measurePreserving_massShellMap_of_timeComponent_eq_one {Λ : LorentzGroup d}
    (hΛ : Λ.val (Sum.inl 0) (Sum.inl 0) = 1) (m : ℝ) :
    MeasurePreserving (massShellMap Λ m) (oneBodyMeasure m) (oneBodyMeasure m) := by
  rw [massShellMap_eq_spatialLinearIsometryEquiv hΛ m]
  exact measurePreserving_oneBodyMeasure_linearIsometryEquiv _ m

/-- **Rotation invariance.** An element of Physlib's rotation subgroup preserves the one-body
measure. -/
theorem measurePreserving_massShellMap_rotation (Λ : Rotations d) (m : ℝ) :
    MeasurePreserving (massShellMap (Λ : LorentzGroup d) m) (oneBodyMeasure m)
      (oneBodyMeasure m) :=
  measurePreserving_massShellMap_of_timeComponent_eq_one (rotation_timeComponent_eq_one Λ) m

/-! ### Invariance under arbitrary orthochronous Lorentz transformations -/

/-- Every orthochronous Lorentz transformation preserves the one-body measure in spatial
momentum coordinates. This includes the massless case and spatial reflections. -/
theorem measurePreserving_massShellMap_of_isOrthochronous {Λ : LorentzGroup d}
    (hΛ : IsOrthochronous Λ) (m : ℝ) :
    MeasurePreserving (massShellMap Λ m) (oneBodyMeasure m) (oneBodyMeasure m) := by
  classical
  -- Induct on the set of spatial coordinates in which the first column can be nonzero.
  suffices h : ∀ s : Finset (Fin d), ∀ A : LorentzGroup d, IsOrthochronous A →
      (∀ j ∉ s, (toVector A).spatialPart j = 0) →
      MeasurePreserving (massShellMap A m) (oneBodyMeasure m) (oneBodyMeasure m) by
    exact h Finset.univ Λ hΛ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA hz
    have hp : (toVector A).spatialPart = 0 := by
      ext j
      simpa using hz j (by simp)
    exact measurePreserving_massShellMap_of_timeComponent_eq_one
      (timeComponent_eq_one_of_toVector_spatialPart_eq_zero hA hp) m
  | @insert i s _ ih =>
    intro A hA hz
    obtain ⟨β, hβ, hi, hother⟩ := exists_boost_mul_toVector_spatialPart_apply_eq_zero A i
    let B := boost i β hβ
    have hBA := isOrthochronous_mul (isOrthochronous_boost i hβ) hA
    have hremove : ∀ j ∉ s, (toVector (B * A)).spatialPart j = 0 := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact hi
      · exact (hother j hji).trans (hz j (by simp [hji, hj]))
    have hpres := ih (B * A) hBA hremove
    have hinv : MeasurePreserving (massShellMap B⁻¹ m) (oneBodyMeasure m)
        (oneBodyMeasure m) := by
      dsimp only [B]
      rw [boost_inverse]
      exact measurePreserving_massShellMap_boost i (by rwa [abs_neg]) m
    have h := hinv.comp hpres
    rw [← massShellMap_mul_of_isOrthochronous _ hBA, inv_mul_cancel_left] at h
    exact h

/-! ### The measure on four-momenta -/

/-- The mass-shell measure on four-momenta, invariant under orthochronous Lorentz transformations,
obtained by pushing forward `d^d p / (2 E(p))` along the nonnegative-energy on-shell embedding. -/
def massShellMeasure (m : ℝ) : Measure (Lorentz.Vector d) :=
  (oneBodyMeasure m).map (onShellMomentum m)

/-- The mass-shell measure is the pushforward of the spatial-momentum measure. -/
theorem massShellMeasure_def (m : ℝ) :
    massShellMeasure (d := d) m = (oneBodyMeasure m).map (onShellMomentum m) := (rfl)

/-- The mass-shell measure is σ-finite since it is the pushforward of the σ-finite one-body
measure along the on-shell embedding. -/
instance (m : ℝ) : SigmaFinite (massShellMeasure (d := d) m) := by
  rw [massShellMeasure_def]
  exact (isClosedEmbedding_onShellMomentum m).measurableEmbedding.sigmaFinite_map

/-- The on-shell embedding transports the spatial-momentum measure to the mass-shell measure. -/
theorem measurePreserving_onShellMomentum (m : ℝ) :
    MeasurePreserving (onShellMomentum (d := d) m) (oneBodyMeasure m) (massShellMeasure m) := by
  rw [massShellMeasure_def]
  exact (continuous_onShellMomentum m).measurable.measurePreserving (oneBodyMeasure m)

/-- The measure of a set of four-momenta is its weighted spatial-momentum integral. -/
theorem massShellMeasure_apply (m : ℝ) (s : Set (Lorentz.Vector d)) :
    massShellMeasure m s =
      ∫⁻ p in onShellMomentum m ⁻¹' s, ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ := by
  rw [massShellMeasure_def, (isClosedEmbedding_onShellMomentum m).measurableEmbedding.map_apply,
    oneBodyMeasure_apply]

/-- Almost every four-momentum for the mass-shell measure has Minkowski square `m²` and
nonnegative energy. -/
theorem ae_onShell_massShellMeasure (m : ℝ) :
    ∀ᵐ v ∂massShellMeasure (d := d) m, ⟪v, v⟫ₘ = m ^ 2 ∧ 0 ≤ v.timeComponent := by
  simp only [← exists_onShellMomentum_eq_iff, ← Set.mem_range, massShellMeasure_def]
  exact ae_map_mem_range (isClosedEmbedding_onShellMomentum m).isClosed_range.measurableSet
    (continuous_onShellMomentum m).measurable.aemeasurable

/-- Nonnegative integrals on four-momenta reduce to weighted integrals in spatial coordinates. -/
@[simp]
theorem lintegral_massShellMeasure (m : ℝ) (f : Lorentz.Vector d → ℝ≥0∞) :
    ∫⁻ v, f v ∂massShellMeasure m =
      ∫⁻ p, ENNReal.ofReal (2 * onShellEnergy m p)⁻¹ * f (onShellMomentum m p) := by
  rw [massShellMeasure_def, (isClosedEmbedding_onShellMomentum m).measurableEmbedding.lintegral_map,
    lintegral_oneBodyMeasure]

/-- Projecting the mass-shell measure to spatial momenta recovers the original chart measure. -/
@[simp]
theorem map_spatialPart_massShellMeasure (m : ℝ) :
    (massShellMeasure (d := d) m).map Lorentz.Vector.spatialPart = oneBodyMeasure m := by
  have hcomp : Lorentz.Vector.spatialPart ∘ onShellMomentum (d := d) m = id :=
    funext (spatialPart_onShellMomentum m)
  rw [massShellMeasure_def, Measure.map_map Lorentz.Vector.measurable_spatialPart
    (continuous_onShellMomentum m).measurable,
    hcomp, Measure.map_id]

/-- The mass-shell measure on four-momenta is invariant under every orthochronous Lorentz
transformation, in particular every member of the restricted Lorentz group. -/
theorem measurePreserving_smul_massShellMeasure_of_isOrthochronous {Λ : LorentzGroup d}
    (hΛ : IsOrthochronous Λ) (m : ℝ) :
    MeasurePreserving (fun v : Lorentz.Vector d => Λ • v) (massShellMeasure m)
      (massShellMeasure m) :=
  (measurePreserving_onShellMomentum m).of_semiconj
    (measurePreserving_massShellMap_of_isOrthochronous hΛ m)
    (onShellMomentum_massShellMap_of_isOrthochronous hΛ m) (measurable_const_smul Λ)

end PhaseSpace
end Kinematics
end Scattering
end QFT
end EpsilonEridani
