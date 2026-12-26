/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Measurable

/-!
# Extensions of the basic API of four-velocities

* The rest velocity `0 : Velocity d` is the basis vector `e₀ = (1, 0)` (`Velocity.val_zero`), so
  it has vanishing spatial part (`Velocity.zero_spatialPart`), companion to Physlib's
  `Velocity.zero_timeComponent`. It is why the generalised boost taking a velocity `u` to rest
  (`EpsilonEridani.Relativity.LorentzGroup.Boosts.GeneralizedExtensions`) maps `u` to a vector
  with no spatial part.
* `Vector.velocity P` is the four-velocity `P / √(P²)` of a time-like vector `P` of positive energy
  (`Vector.sqrt_minkowskiProduct_self_smul_velocity`), defined for every `P` through Physlib's chart
  `Velocity.ofSpatialPart` of the four-velocities, and measurable in `P`
  (`Vector.measurable_velocity`). It does not change when `P` is multiplied by a positive number
  (`Vector.velocity_smul_of_pos`), and the four-velocity of a four-velocity is itself
  (`Vector.velocity_val`).
-/

public section

namespace Lorentz
namespace Velocity

/-- The rest velocity is the basis vector `e₀ = (1, 0)`. -/
lemma val_zero {d : ℕ} : (0 : Velocity d).val = Vector.basis (Sum.inl 0) := rfl

/-- The rest velocity `(1, 0)` has vanishing spatial part. -/
@[simp]
lemma zero_spatialPart {d : ℕ} : (0 : Velocity d).val.spatialPart = 0 := by
  rw [val_zero]
  ext i
  exact Vector.spatialPart_basis_sum_inl i

end Velocity

namespace Vector

/-- The four-velocity with spatial part `P.spatialPart / √(P²)`. For a time-like vector `P` of
positive energy it is `P / √(P²)`, see `sqrt_minkowskiProduct_self_smul_velocity`. -/
noncomputable def velocity {d : ℕ} (P : Vector d) : Velocity d :=
  Velocity.ofSpatialPart ((√⟪P, P⟫ₘ)⁻¹ • P.spatialPart)

/-- Defining expression for `velocity`. -/
lemma velocity_def {d : ℕ} (P : Vector d) :
    P.velocity = Velocity.ofSpatialPart ((√⟪P, P⟫ₘ)⁻¹ • P.spatialPart) := (rfl)

/-- A time-like vector `P` of positive energy is `√(P²)` times its four-velocity. -/
@[simp]
lemma sqrt_minkowskiProduct_self_smul_velocity {d : ℕ} {P : Vector d}
    (hPP : 0 < ⟪P, P⟫ₘ) (hP0 : 0 < P.timeComponent) : √⟪P, P⟫ₘ • P.velocity.val = P := by
  have hm : 0 < √⟪P, P⟫ₘ := Real.sqrt_pos.2 hPP
  have hu : (√⟪P, P⟫ₘ)⁻¹ • P ∈ Velocity d := by
    refine Velocity.mem_iff.mpr ⟨?_, ?_⟩
    · rw [minkowskiProduct_smul_self, inv_pow, Real.sq_sqrt hPP.le, inv_mul_cancel₀ hPP.ne']
    · simp only [apply_smul]
      exact mul_pos (inv_pos.mpr hm) hP0
  have h := Velocity.ofSpatialPart_spatialPart ⟨_, hu⟩
  rw [spatialPart_smul, ← velocity_def] at h
  rw [h, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

/-- A positive multiple of a vector has the same four-velocity. -/
@[simp]
lemma velocity_smul_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (P : Vector d) :
    (r • P).velocity = P.velocity := by
  rw [velocity_def, velocity_def, sqrt_minkowskiProduct_smul_self hr.le, spatialPart_smul,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

/-- The four-velocity of a four-velocity is itself. -/
@[simp]
lemma velocity_val {d : ℕ} (u : Velocity d) : u.val.velocity = u := by
  rw [velocity_def, Velocity.minkowskiProduct_self_eq_one, Real.sqrt_one, inv_one, one_smul,
    Velocity.ofSpatialPart_spatialPart]

/-- The four-velocity of a vector depends measurably on the vector. -/
@[fun_prop]
lemma measurable_velocity {d : ℕ} : Measurable (velocity : Vector d → Velocity d) := by
  have hchart : Continuous fun p : EuclideanSpace ℝ (Fin d) => (Velocity.ofSpatialPart p).val :=
    continuous_subtypeVal.comp Velocity.continuous_ofSpatialPart
  have hscale : Measurable fun P : Vector d => (√⟪P, P⟫ₘ)⁻¹ • P.spatialPart := by fun_prop
  exact (hchart.measurable.comp hscale).subtype_mk

end Vector
end Lorentz
