/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Limits of division and multiplication in ordered fields

A positive constant divided by a variable tending to zero from the right tends to positive
infinity. In regulated integrals this lets an upper endpoint expressed as a positive fixed
cutoff divided by the regulator tend to infinity as the regulator tends to zero.

A neighbourhood of a point `x` contains the start `x, x r, …, x r ^ N` of a geometric progression
of any given length, for some ratio `0 < r < 1` (`exists_mem_Ioo_forall_mul_pow_mem`).
-/

public section

namespace EpsilonEridani

open Filter
open scoped Topology

/-- Dividing a positive constant by a variable tending to zero from the right gives a limit of
positive infinity. -/
theorem tendsto_const_div_nhdsGT_zero_atTop {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (fun x : 𝕜 => c / x) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc

/-- Every neighbourhood `s` of `x` contains the points `x * r ^ n` with `n ≤ N`, for some ratio `r`
strictly between zero and one. -/
theorem exists_mem_Ioo_forall_mul_pow_mem {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {x : 𝕜} {s : Set 𝕜}
    (hs : s ∈ 𝓝 x) (N : ℕ) : ∃ r ∈ Set.Ioo (0 : 𝕜) 1, ∀ n ≤ N, x * r ^ n ∈ s := by
  have h : ∀ᶠ r in 𝓝[<] (1 : 𝕜), ∀ n ∈ Set.Iic N, x * r ^ n ∈ s := by
    refine (Filter.eventually_all_finite (Set.finite_Iic N)).2 fun n _ => ?_
    have hcont : ContinuousAt (fun r : 𝕜 => x * r ^ n) 1 := by fun_prop
    exact (hcont.mono_left nhdsWithin_le_nhds).eventually_mem (by simpa using hs)
  obtain ⟨r, hr, hr'⟩ := (h.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨r, hr', hr⟩

end EpsilonEridani
