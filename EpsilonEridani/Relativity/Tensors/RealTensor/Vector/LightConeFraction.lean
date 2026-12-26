/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Physlib.Relativity.Causality.CausallyFollows
import EpsilonEridani.Relativity.Causality.CausallyFollowsExtensions

/-!
# The light-cone momentum fraction missing from a system

`lightConeFractionLost P n p` is the fraction of the momentum component `P·n` of a target of
momentum `P`, along a light-cone direction `n`, that is not carried by a system of momentum `p`. For
the complete final state of a scattering process it is the fraction `x` of the struck parton, and
for a target-like part of the final state it is the fraction `ξ` lost by the target. For future
causal momenta it is at most one (`lightConeFractionLost_le_one`), and it decreases when a system is
added (`lightConeFractionLost_le_of_causallyFollows`), which gives `x ≤ ξ`.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz.Vector

/-- The fraction of the light-cone momentum `P·n` of a target of momentum `P` that is not carried by
a system of momentum `p`. -/
def lightConeFractionLost {d : ℕ} (P n p : Lorentz.Vector d) : ℝ := ⟪P - p, n⟫ₘ / ⟪P, n⟫ₘ

variable {d : ℕ}

theorem lightConeFractionLost_def (P n p : Lorentz.Vector d) :
    lightConeFractionLost P n p = ⟪P - p, n⟫ₘ / ⟪P, n⟫ₘ := (rfl)

/-- The missing fraction is continuous in the momentum. -/
@[fun_prop]
theorem continuous_lightConeFractionLost (P n : Lorentz.Vector d) :
    Continuous (lightConeFractionLost P n) := by
  have h : lightConeFractionLost P n = fun p => ⟪n, P - p⟫ₘ / ⟪P, n⟫ₘ := by
    ext p
    rw [lightConeFractionLost_def, minkowskiProduct_symm]
  rw [h]
  exact ((minkowskiProduct n).continuous.comp (continuous_const.sub continuous_id)).div_const _

/-- The missing fraction is measurable in the momentum, for the Borel σ-algebra. -/
@[fun_prop]
theorem measurable_lightConeFractionLost (P n : Lorentz.Vector d) :
    @Measurable (Lorentz.Vector d) ℝ (borel (Lorentz.Vector d)) inferInstance
      (lightConeFractionLost P n) :=
  (continuous_lightConeFractionLost P n).borel_measurable

variable {P n : Lorentz.Vector d}

/-- Adding a further system of momentum `r` to the final state changes the fraction lost by
subtracting `⟪r, n⟫ₘ / ⟪P, n⟫ₘ`. -/
theorem lightConeFractionLost_add (P n p r : Lorentz.Vector d) :
    lightConeFractionLost P n (p + r) = lightConeFractionLost P n p - ⟪r, n⟫ₘ / ⟪P, n⟫ₘ := by
  rw [lightConeFractionLost_def, lightConeFractionLost_def, ← sub_div, ← sub_sub, map_sub _ (P - p),
    sub_apply]

/-- Without a final state the target loses its whole momentum. -/
@[simp]
theorem lightConeFractionLost_zero (h : ⟪P, n⟫ₘ ≠ 0) : lightConeFractionLost P n 0 = 1 := by
  rw [lightConeFractionLost_def, sub_zero, div_self h]

/-- A final state with the momentum of the target loses nothing. -/
@[simp]
theorem lightConeFractionLost_self (P n : Lorentz.Vector d) :
    lightConeFractionLost P n P = 0 := by
  simp [lightConeFractionLost_def]

/-- A system with future causal momentum leaves at most the whole momentum of the target. -/
theorem lightConeFractionLost_le_one (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    {p : Lorentz.Vector d} (hp : causallyFollows 0 p) : lightConeFractionLost P n p ≤ 1 := by
  rw [lightConeFractionLost_def, div_le_one hP]
  simpa using minkowskiProduct_nonneg_of_causallyFollows hp hn

/-- Adding a system with future causal momentum to `p'` lowers the fraction lost. For the complete
final state `p` and the target-like system `p'` this is `x ≤ ξ`. -/
theorem lightConeFractionLost_le_of_causallyFollows (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    {p p' : Lorentz.Vector d} (h : causallyFollows p' p) :
    lightConeFractionLost P n p ≤ lightConeFractionLost P n p' := by
  rw [lightConeFractionLost_def, lightConeFractionLost_def]
  refine div_le_div_of_nonneg_right ?_ hP.le
  have := minkowskiProduct_nonneg_of_causallyFollows (causallyFollows_zero_sub h) hn
  simp only [map_sub, sub_apply] at this ⊢
  linarith

end EpsilonEridani
