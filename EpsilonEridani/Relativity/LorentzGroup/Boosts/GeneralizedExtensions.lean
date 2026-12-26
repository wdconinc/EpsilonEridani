/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Generalized
public import EpsilonEridani.Relativity.Causality.BasicExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Velocity.BasicExtensions
import Physlib.Relativity.Causality.TimeLike

/-!
# Extensions of the generalised boosts

* A time-like vector `P` of positive energy is brought to rest by a restricted Lorentz
  transformation (`LorentzGroup.exists_mem_restricted_spatialPart_smul_eq_zero`), namely the
  generalised boost `generalizedBoost u 0` taking its velocity `u = P / √(P²)`
  (`Lorentz.Vector.velocity`) to rest, which maps
  `u` to the rest velocity `0` (Physlib's `generalizedBoost_apply_fst`), whose spatial part
  vanishes (`Lorentz.Velocity.zero_spatialPart`). This is how an elastic transition is brought to
  its Breit frame.
* Conversely `generalizedBoost 0 u` takes the rest vector `(√(P²), 0)` to `P`
  (`LorentzGroup.generalizedBoost_zero_velocity_smul`).
* The action of `generalizedBoost u v` is measurable jointly in the two velocities and the vector
  acted on (`Measurable.generalizedBoost_smul`).
* A spacelike vector can be brought to an equal-time frame by a restricted Lorentz
  transformation (`LorentzGroup.exists_mem_restricted_timeComponent_smul_eq_zero_iff`).
  The only other vector admitting such a frame is the zero vector.
-/

public section

namespace LorentzGroup

open Lorentz Lorentz.Vector

/-- A time-like vector `P` of positive energy is brought to rest by a restricted Lorentz
transformation `Λ`: `Λ P` has no spatial part. -/
lemma exists_mem_restricted_spatialPart_smul_eq_zero {d : ℕ} {P : Vector d}
    (hPP : 0 < ⟪P, P⟫ₘ) (hP0 : 0 < P.timeComponent) :
    ∃ Λ ∈ restricted d, (Λ • P).spatialPart = 0 := by
  refine ⟨generalizedBoost P.velocity 0, generalizedBoost_mem_restricted _ 0, ?_⟩
  nth_rw 2 [← sqrt_minkowskiProduct_self_smul_velocity hPP hP0]
  rw [smul_comm, generalizedBoost_apply_fst, spatialPart_smul, Velocity.zero_spatialPart,
    _root_.smul_zero]

/-- The generalised boost from rest to the four-velocity of a time-like vector `P` of positive
energy takes the rest vector `(√(P²), 0)` to `P`. -/
@[simp]
lemma generalizedBoost_zero_velocity_smul {d : ℕ} {P : Vector d}
    (hPP : 0 < ⟪P, P⟫ₘ) (hP0 : 0 < P.timeComponent) :
    generalizedBoost 0 P.velocity • ofTimeAndSpatial √⟪P, P⟫ₘ 0 = P := by
  rw [ofTimeAndSpatial_zero_right, ← Velocity.val_zero, smul_comm, generalizedBoost_apply_fst,
    sqrt_minkowskiProduct_self_smul_velocity hPP hP0]

/-- The generalised boost taking the velocity `u a` to `v a`, acting on `g a`, is measurable in `a`
for measurable `u`, `v` and `g`. -/
@[fun_prop]
lemma _root_.Measurable.generalizedBoost_smul {α : Type*} [MeasurableSpace α] {d : ℕ}
    {u v : α → Velocity d} {g : α → Vector d} (hu : Measurable u) (hv : Measurable v)
    (hg : Measurable g) : Measurable fun a => generalizedBoost (u a) (v a) • g a := by
  simp only [generalizedBoost_apply_expand]
  fun_prop

-- Pre-order simplification fires before the existential over the Lorentz-group subtype expands.
/-- A Lorentz vector can be brought to an equal-time frame by a proper orthochronous Lorentz
transformation exactly when it is zero or spacelike. -/
@[simp↓]
theorem exists_mem_restricted_timeComponent_smul_eq_zero_iff {d : ℕ} {v : Vector d} :
    (∃ Λ ∈ restricted d, (Λ • v).timeComponent = 0) ↔
      v = 0 ∨ causalCharacter v = .spaceLike := by
  constructor
  · rintro ⟨Λ, -, hΛ⟩
    by_cases hv : v = 0
    · exact Or.inl hv
    · exact Or.inr (by
        rw [← causalCharacter_invariant v Λ]
        exact causalCharacter_eq_spaceLike_of_timeComponent_eq_zero hΛ
          ((smul_ne_zero_iff_ne Λ).2 hv))
  · rintro (rfl | hv)
    · exact ⟨1, (restricted d).one_mem, by simp⟩
    -- Choose a future-timelike vector orthogonal to `v` and bring it to rest.
    obtain ⟨u, hu, hu0, huv⟩ := v.exists_future_timeLike_orthogonal_of_spaceLike hv
    obtain ⟨Λ, hΛ, hrest⟩ := exists_mem_restricted_spatialPart_smul_eq_zero hu hu0
    refine ⟨Λ, hΛ, ?_⟩
    have htime : (Λ • u).timeComponent ≠ 0 :=
      timelike_time_component_ne_zero (by rwa [causalCharacter_invariant, timeLike_iff_norm_sq_pos])
    have horth := minkowskiProduct_invariant u v Λ
    rw [huv, minkowskiProduct_eq_timeComponent_spatialPart, hrest, inner_zero_left,
      sub_zero] at horth
    exact (mul_eq_zero.mp horth).resolve_left htime

end LorentzGroup
