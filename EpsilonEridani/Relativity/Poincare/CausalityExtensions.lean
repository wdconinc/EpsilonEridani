/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.Relativity.Poincare.Causality
public import EpsilonEridani.Relativity.Causality.CausallyFollowsExtensions

/-!
# Extensions of the action of orthochronous transformations on the causal future

An orthochronous Lorentz transformation preserves the causal future of the origin
(`PoincareGroup.causallyFollows_zero_smul`), so it keeps a vector in the causal future of the
origin there (`timeComponent_smul_nonneg_of_isOrthochronous_of_causallyFollows_zero`), and in
particular keeps a vector there with positive Minkowski square at positive energy:
`timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos`.
This is what carries an elastic transition of positive energies to one of positive energies.
An orthochronous Poincaré transformation therefore preserves the chronological order of events
(`smul_mem_interiorFutureLightCone_iff`), and an orthochronous Lorentz transformation in particular
preserves the chronological future of the origin, the time-like vectors of positive energy
(`smul_mem_interiorFutureLightCone_zero_iff`).
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- An orthochronous Lorentz transformation keeps a vector in the causal future of the origin
there: it preserves the causal future of the origin (`PoincareGroup.causallyFollows_zero_smul`),
so the nonnegative time component survives the transformation. -/
lemma timeComponent_smul_nonneg_of_isOrthochronous_of_causallyFollows_zero
    {d : ℕ} {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d}
    (hx : causallyFollows 0 x) : 0 ≤ (Λ • x).timeComponent :=
  (causallyFollows_zero_iff.1 (PoincareGroup.causallyFollows_zero_smul hΛ hx)).2

/-- An orthochronous Lorentz transformation keeps a vector in the causal future of the origin with
positive Minkowski square at positive energy: it preserves the causal future of the origin
(`PoincareGroup.causallyFollows_zero_smul`) and the Minkowski square
(`minkowskiProduct_invariant`), and a vector in the causal future of the origin with positive
Minkowski square has positive time component. -/
lemma timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
    {d : ℕ} {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d}
    (hx : causallyFollows 0 x) (hx2 : 0 < ⟪x, x⟫ₘ) : 0 < (Λ • x).timeComponent :=
  timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos
    (PoincareGroup.causallyFollows_zero_smul hΛ hx)
    (by rw [minkowskiProduct_invariant]; exact hx2)

/-- An orthochronous Poincaré transformation preserves the chronological order: `g • y` is in the
chronological future of `g • x` exactly when `y` is in the chronological future of `x`. -/
lemma smul_mem_interiorFutureLightCone_iff {d : ℕ} {g : PoincareGroup d}
    (hg : g.IsOrthochronous) {x y : SpaceTime d} :
    g • y ∈ interiorFutureLightCone (g • x) ↔ y ∈ interiorFutureLightCone x := by
  have key {g : PoincareGroup d} (hg : g.IsOrthochronous) {x y : SpaceTime d}
      (h : y ∈ interiorFutureLightCone x) : g • y ∈ interiorFutureLightCone (g • x) := by
    rw [mem_interiorFutureLightCone_iff] at h
    rw [mem_interiorFutureLightCone_iff, PoincareGroup.smul_sub_smul]
    refine ⟨by rw [minkowskiProduct_invariant]; exact h.1, ?_⟩
    exact
      timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
        hg (Or.inl (mem_interiorFutureLightCone_zero_iff.2 h)) h.1
  exact ⟨fun h => by simpa using key hg.inv h, key hg⟩

/-- An orthochronous Lorentz transformation preserves the chronological future of the origin, the
time-like vectors of positive time component. -/
lemma smul_mem_interiorFutureLightCone_zero_iff {d : ℕ} {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d} :
    Λ • x ∈ interiorFutureLightCone 0 ↔ x ∈ interiorFutureLightCone 0 := by
  have h := smul_mem_interiorFutureLightCone_iff
    (g := (⟨0, Λ⟩ : PoincareGroup d)) hΛ (x := (0 : SpaceTime d)) (y := x)
  simpa only [PoincareGroup.smul_def, smul_zero, add_zero, zero_add] using h

end Vector
end Lorentz
