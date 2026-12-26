/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.CausallyFollows

/-!
# Extensions of the causal and chronological future

A vector in the causal future of the origin with positive Minkowski square has positive time
component (`timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos`):
`causallyFollows_zero_iff` gives `0 ≤ y⁰`, and a time-like vector has `y⁰ ≠ 0`
(`time_component_ne_zero_of_timelike`). It is what keeps the energy of an on-shell momentum of
positive mass positive under an orthochronous Lorentz transformation.

The Minkowski product of two vectors in the causal future of the origin is non-negative
(`minkowskiProduct_nonneg_of_causallyFollows`), by the reverse Cauchy-Schwarz inequality. In
particular the light-cone component of a physical momentum along a future-directed light-like
direction is non-negative. Conversely, a vector with non-negative Minkowski square and positive
Minkowski product with a vector in the causal future of the origin is itself in that future
(`causallyFollows_zero_of_minkowskiProduct_pos`).

The chronological future `interiorFutureLightCone x` of an event `x` consists of the events `y`
whose displacement `y - x` has positive Minkowski square and positive time component
(`mem_interiorFutureLightCone_iff`). At the origin (`mem_interiorFutureLightCone_zero_iff`) this is
the companion of Physlib's `causallyFollows_zero_iff`.

## References

* PhyslibFrontier's `Lorentz.Vector.mem_interiorFutureLightCone_iff` is the same characterisation
  of the chronological future of an arbitrary event.
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- An event `y` is in the chronological future of `x` exactly when the displacement `y - x` is
time-like, `0 < ⟪y - x, y - x⟫ₘ`, with positive time component. -/
lemma mem_interiorFutureLightCone_iff {d : ℕ} {x y : Vector d} :
    y ∈ interiorFutureLightCone x ↔ 0 < ⟪y - x, y - x⟫ₘ ∧ 0 < (y - x).timeComponent := by
  rw [interiorFutureLightCone, Set.mem_ofPred_eq, timeLike_iff_norm_sq_pos]

/-- A vector is in the chronological future of the origin exactly when it is time-like,
`0 < ⟪y, y⟫ₘ`, with positive time component. -/
lemma mem_interiorFutureLightCone_zero_iff {d : ℕ} {y : Vector d} :
    y ∈ interiorFutureLightCone 0 ↔ 0 < ⟪y, y⟫ₘ ∧ 0 < y.timeComponent := by
  rw [mem_interiorFutureLightCone_iff, sub_zero]

/-- A vector in the causal future of the origin with positive Minkowski square, `0 < ⟪y, y⟫ₘ`,
has positive time component. -/
lemma timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos {d : ℕ} {y : Vector d}
    (h : causallyFollows 0 y) (hy : 0 < ⟪y, y⟫ₘ) : 0 < y.timeComponent :=
  (causallyFollows_zero_iff.mp h).2.lt_of_ne'
    (time_component_ne_zero_of_timelike ((timeLike_iff_norm_sq_pos y).mpr hy))

/-- The Minkowski product of two vectors in the causal future of the origin is non-negative. -/
lemma minkowskiProduct_nonneg_of_causallyFollows {d : ℕ} {u v : Vector d}
    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) : 0 ≤ ⟪u, v⟫ₘ :=
  (by positivity : (0 : ℝ) ≤ √⟪u, u⟫ₘ * √⟪v, v⟫ₘ).trans
    (sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hu hv)

/-- A vector with non-negative Minkowski square is in the causal future of the origin if its
Minkowski product with some vector in that future is positive. -/
lemma causallyFollows_zero_of_minkowskiProduct_pos {d : ℕ} {u v : Vector d}
    (hu : 0 ≤ ⟪u, u⟫ₘ) (hv : causallyFollows 0 v) (huv : 0 < ⟪u, v⟫ₘ) : causallyFollows 0 u := by
  refine causallyFollows_zero_iff.2 ⟨hu, not_lt.1 fun ht => ?_⟩
  -- Otherwise `-u` is in the causal future, and its product with `v` is non-negative.
  have hneg : causallyFollows 0 (-u) :=
    causallyFollows_zero_iff.2 ⟨by simpa using hu, by simpa [timeComponent] using ht.le⟩
  have := minkowskiProduct_nonneg_of_causallyFollows hneg hv
  simp only [map_neg, _root_.neg_apply] at this
  linarith

end Vector
end Lorentz
