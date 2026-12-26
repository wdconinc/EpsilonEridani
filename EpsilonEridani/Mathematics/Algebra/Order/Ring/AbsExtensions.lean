/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Extensions of the absolute-value order lemmas

Elementary order bounds in a linearly ordered ring, expressed through the absolute value. The
denominator `1 - a²` is positive in the range `|a| < 1` and non-zero away from `|a| = 1`.
We also bound `1 - a * b` when `|a| < 1` and `|b| ≤ 1`, and show that the interval
`[-1, 1]` is closed under multiplication.

Such bounds control the light-cone momentum fractions of parton kinematics, where `a` is a
skewness `ξ`: `1 - ξ²` is the denominator of the minimal momentum transfer of off-forward parton
distributions at skewness `ξ`.
The product bounds keep the longitudinal photon velocity in `[-1, 1]` and ensure positivity
of the eikonal denominator `1 - βw` for a massive charged particle of velocity `β` and a causal
photon direction `w`.

## Main results

* `one_sub_sq_ne_zero`: `1 - a ^ 2 ≠ 0` away from `|a| = 1`.
* `one_sub_sq_pos`: `0 < 1 - a ^ 2` in the range `|a| < 1`.
* `EpsilonEridani.mul_mem_Icc_neg_one_one`: the interval `[-1, 1]` is closed under multiplication.
* `EpsilonEridani.one_sub_mul_pos_of_abs_lt_of_abs_le`: `0 < 1 - a * b` when `|a| < 1` and
  `|b| ≤ 1`.
-/

public section

variable {α : Type*}

section LinearOrderedRing

variable [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- `1 - a²` is non-zero away from `|a| = 1`. -/
lemma one_sub_sq_ne_zero {a : α} (h : |a| ≠ 1) : 1 - a ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (sq_ne_one_iff.mpr
    ⟨fun h' => h (by simp [h']), fun h' => h (by simp [h'])⟩))

/-- `1 - a²` is positive in the range `|a| < 1`. -/
lemma one_sub_sq_pos {a : α} (h : |a| < 1) : 0 < 1 - a ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr h)

namespace EpsilonEridani

/-- The interval `[-1, 1]` is closed under multiplication in a linearly ordered ring. -/
lemma mul_mem_Icc_neg_one_one {a b : α} (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) :
    a * b ∈ Set.Icc (-1) 1 := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg b) (abs_le.mpr ha)).trans (abs_le.mpr hb)

/-- `1 - a * b` is positive when `|a| < 1` and `|b| ≤ 1`. -/
lemma one_sub_mul_pos_of_abs_lt_of_abs_le {a b : α} (ha : |a| < 1) (hb : |b| ≤ 1) :
    0 < 1 - a * b := by
  apply sub_pos.mpr
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg a) hb).trans_lt ha

end EpsilonEridani

end LinearOrderedRing
