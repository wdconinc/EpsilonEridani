/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Bounds

/-!
# The target mass and the kinematic factor `γ`

`DisKinematics` carries no mass field, so the squared target mass is recovered from the hadron
momentum as the invariant `M² := p·p` (`DisKinematics.M2`). It is the mass that enters the
hadronic invariant mass, `W² = M² + 2 p·q - Q²` (`DisKinematics.W2_eq_with_Q2`).

The kinematic factor

  `γ² := 4 M² x² / Q²`

measures the target mass against the hard scale. In polarised deep-inelastic scattering `γ²` is
the coefficient with which `g₂` enters the longitudinal asymmetry, and `γ` the coefficient of
`g₁ + g₂` in the transverse one, so it decides how well each asymmetry constrains each structure
function; in unpolarised scattering `1 + γ²` is the target-mass factor of the longitudinal
structure function.

## Main results

* `DisKinematics.W2_eq_M2_add_Q2_mul_inv_xBj_sub_one`: for a symmetric form and `Q² ≠ 0`, the
  hadronic invariant mass in terms of the Bjorken variable, `W² = M² + Q² (1/x - 1)`.
* `DisKinematics.M2_le_W2_iff_Q2_le_two_mul_pq`: for a symmetric form, the inelastic threshold
  `W² ≥ M²` is `Q² ≤ 2 p·q`; with a spacelike probe it forces `p·q > 0`
  (`DisKinematics.pq_pos_of_M2_le_W2`).
* `DisKinematics.W2_sub_M2_sq_div_four_le`: at or above threshold, for `Q² ≥ 0` and `M² ≥ 0`, the
  lower bound `(W² - M²)² / 4 ≤ (p·q)² + Q² M²`.
* `DisKinematics.tendsto_pq`, `DisKinematics.tendsto_pq_sq_add_Q2_mul_M2`: the limits of `p·q`
  and of `(p·q)² + Q² M²` from those of `Q²`, `W²` and `M²`.
* `DisKinematics.M2_le_W2_iff_xBj_le_one`, `DisKinematics.W2_eq_M2_iff_xBj_eq_one`: for a
  symmetric form and `p·q > 0` (respectively `p·q ≠ 0`), the inelastic threshold `W² ≥ M²` is the
  bound `x ≤ 1`, and elastic scattering `W² = M²` is its edge `x = 1`. With the target mass set
  to the mass of a nucleus this is the kinematic origin of the support of nuclear parton
  densities.
* `DisKinematics.gammaSq_eq_M2_mul_Q2_div`: the equivalent invariant form
  `γ² = M² Q² / (p·q)²`, which needs no hypotheses.
* `DisKinematics.gammaSq_pos`, `DisKinematics.gamma_pos`: for a massive target, a spacelike
  probe and `x ≠ 0` (in particular on the physical region of `BasicAssumptions`), `γ² > 0` and
  `γ > 0`.
* `DisKinematics.gamma_eq_zero_iff`: for a massive target and a spacelike probe, `γ = 0`
  exactly when `x = 0`.
* `DisKinematics.tendsto_gammaSq_zero`, `DisKinematics.tendsto_gamma_zero`: in the Bjorken
  limit `Q² → ∞` at fixed `x` and fixed target mass, `γ → 0`; for a massive target and `x ≠ 0`
  the limit is approached through positive values (`DisKinematics.tendsto_gamma_nhdsGT_zero`).

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1; arXiv:hep-ph/9501369, §2.
* B. Lampe and E. Reya, *Spin physics and polarized structure functions*, Phys. Rept. **332**
  (2000) 1; arXiv:hep-ph/9810270, §2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

namespace DisKinematics

open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The squared target mass `M² := p·p`, the invariant of the hadron momentum.
`DisKinematics` has no mass field, and this is how the target mass is recovered. -/
def M2 (g : Bilin V) (K : DisKinematics V) : ℝ :=
  g K.p K.p

lemma M2_def (g : Bilin V) (K : DisKinematics V) : K.M2 g = g K.p K.p := (rfl)

/-- **The hadronic invariant mass in terms of `x`**: for a symmetric form and a probe with
`Q² ≠ 0`, `W² = M² + Q² (1/x - 1)`. When `p·q = 0` the Bjorken variable is the junk value `0` and
both sides are `M² - Q²`. -/
theorem W2_eq_M2_add_Q2_mul_inv_xBj_sub_one (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V)
    (hQ : K.Q2 g ≠ 0) : K.W2 g = K.M2 g + K.Q2 g * ((K.xBj g)⁻¹ - 1) := by
  rw [W2_eq_with_Q2 g K hg, M2_def, xBj, inv_div]
  field_simp
  ring

/-- **The inelastic threshold in raw form**: for a symmetric form, the hadronic final state is at
or above the target mass, `W² ≥ M²`, exactly when `Q² ≤ 2 p·q`. -/
theorem M2_le_W2_iff_Q2_le_two_mul_pq (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V) :
    K.M2 g ≤ K.W2 g ↔ K.Q2 g ≤ 2 * g K.p K.q := by
  rw [W2_eq_with_Q2 g K hg, M2_def]
  constructor <;> intro h <;> linarith

/-- Above the inelastic threshold a spacelike probe has `p·q > 0`: for a symmetric form,
`Q² > 0` and `W² ≥ M²` force `0 < p·q`. -/
theorem pq_pos_of_M2_le_W2 (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V)
    (hQ : 0 < K.Q2 g) (hW : K.M2 g ≤ K.W2 g) : 0 < g K.p K.q := by
  have h := hQ.trans_le ((M2_le_W2_iff_Q2_le_two_mul_pq g hg K).1 hW)
  linarith

/-- At or above the inelastic threshold, `(p·q)² + Q² M²` is bounded below in terms of the
invariant mass alone: for a symmetric form, `Q² ≥ 0` and `M² ≥ 0`,
`(W² - M²)² / 4 ≤ (p·q)² + Q² M²`. -/
theorem W2_sub_M2_sq_div_four_le (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V)
    (hQ : 0 ≤ K.Q2 g) (hM : 0 ≤ K.M2 g) (hW : K.M2 g ≤ K.W2 g) :
    (K.W2 g - K.M2 g) ^ 2 / 4 ≤ g K.p K.q ^ 2 + K.Q2 g * K.M2 g := by
  have hpq := K.Q2_add_W2_sub_apply_p_p_eq_two_mul g hg
  rw [← K.M2_def] at hpq
  have h : (K.W2 g - K.M2 g) / 2 ≤ g K.p K.q := by linarith
  calc (K.W2 g - K.M2 g) ^ 2 / 4 = ((K.W2 g - K.M2 g) / 2) ^ 2 := by ring
    _ ≤ g K.p K.q ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    _ ≤ g K.p K.q ^ 2 + K.Q2 g * K.M2 g := le_add_of_nonneg_right (mul_nonneg hQ hM)

/-- Along a family of kinematics whose virtuality, invariant mass squared and target mass squared
tend to `Q²`, `W²` and `M²`, the product `p·q` tends to `(Q² + W² - M²) / 2`. -/
theorem tendsto_pq (g : Bilin V) (hg : g.IsSymm) {ι : Type*} {l : Filter ι}
    {K : ι → DisKinematics V} {Q2 W2 M2 : ℝ} (hQ : Tendsto (fun i => (K i).Q2 g) l (𝓝 Q2))
    (hW : Tendsto (fun i => (K i).W2 g) l (𝓝 W2)) (hM : Tendsto (fun i => (K i).M2 g) l (𝓝 M2)) :
    Tendsto (fun i => g (K i).p (K i).q) l (𝓝 ((Q2 + W2 - M2) / 2)) := by
  refine (((hQ.add hW).sub hM).div_const 2).congr fun i => ?_
  rw [(K i).M2_def, (K i).Q2_add_W2_sub_apply_p_p_eq_two_mul g hg]
  ring

/-- Along a family of kinematics whose virtuality, invariant mass squared and target mass squared
tend to `Q²`, `W²` and `M²`, the combination `(p·q)² + Q² M²` tends to
`((Q² + W² - M²) / 2)² + Q² M²`. -/
theorem tendsto_pq_sq_add_Q2_mul_M2 (g : Bilin V) (hg : g.IsSymm) {ι : Type*} {l : Filter ι}
    {K : ι → DisKinematics V} {Q2 W2 M2 : ℝ} (hQ : Tendsto (fun i => (K i).Q2 g) l (𝓝 Q2))
    (hW : Tendsto (fun i => (K i).W2 g) l (𝓝 W2)) (hM : Tendsto (fun i => (K i).M2 g) l (𝓝 M2)) :
    Tendsto (fun i => g (K i).p (K i).q ^ 2 + (K i).Q2 g * (K i).M2 g) l
      (𝓝 (((Q2 + W2 - M2) / 2) ^ 2 + Q2 * M2)) :=
  ((tendsto_pq g hg hQ hW hM).pow 2).add (hQ.mul hM)

/-- **The inelastic threshold is `x ≤ 1`**: for a symmetric form and `p·q > 0`, the hadronic
final state is at or above the target mass, `W² ≥ M²`, exactly when `x ≤ 1`. -/
theorem M2_le_W2_iff_xBj_le_one (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V)
    (hpq : 0 < g K.p K.q) : K.M2 g ≤ K.W2 g ↔ K.xBj g ≤ 1 :=
  (M2_le_W2_iff_Q2_le_two_mul_pq g hg K).trans (xBj_le_one_iff g K hpq).symm

/-- **Elastic scattering is `x = 1`**: for a symmetric form and `p·q ≠ 0`, the hadronic final
state has exactly the target mass, `W² = M²`, exactly when `x = 1`. -/
theorem W2_eq_M2_iff_xBj_eq_one (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V)
    (hpq : g K.p K.q ≠ 0) : K.W2 g = K.M2 g ↔ K.xBj g = 1 := by
  rw [W2_eq_with_Q2 g K hg, M2_def, xBj, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hpq)]
  constructor <;> intro h <;> linarith

/-- The kinematic factor `γ² := 4 M² x² / Q²`. -/
def gammaSq (g : Bilin V) (K : DisKinematics V) : ℝ :=
  4 * K.M2 g * K.xBj g ^ 2 / K.Q2 g

lemma gammaSq_def (g : Bilin V) (K : DisKinematics V) :
    K.gammaSq g = 4 * K.M2 g * K.xBj g ^ 2 / K.Q2 g := (rfl)

/-- **The invariant form of `γ²`**: `γ² = M² Q² / (p·q)²`. Both sides are junk-valued `0` when
`Q² = 0` or `p·q = 0`, so the identity holds with no hypotheses. -/
theorem gammaSq_eq_M2_mul_Q2_div (g : Bilin V) (K : DisKinematics V) :
    K.gammaSq g = K.M2 g * K.Q2 g / g K.p K.q ^ 2 := by
  rw [gammaSq, xBj]
  rcases eq_or_ne (K.Q2 g) 0 with hQ | hQ
  · simp [hQ]
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  field_simp
  ring

/-- `γ²` is non-negative for a target of non-negative squared mass and a spacelike probe. -/
lemma gammaSq_nonneg (g : Bilin V) (K : DisKinematics V) (hM : 0 ≤ K.M2 g)
    (hQ : 0 ≤ K.Q2 g) : 0 ≤ K.gammaSq g := by
  rw [gammaSq]
  positivity

/-- `γ² > 0` for a massive target, a spacelike probe and `x ≠ 0`. -/
theorem gammaSq_pos (g : Bilin V) (K : DisKinematics V) (hM : 0 < K.M2 g)
    (hx : K.xBj g ≠ 0) (hQ : 0 < K.Q2 g) : 0 < K.gammaSq g := by
  rw [gammaSq]
  positivity

/-- **The Bjorken limit of `γ²`.** Along a family of kinematics with fixed target mass and
fixed Bjorken variable `x` whose hard scale `Q²` tends to infinity, `γ² → 0`. -/
theorem tendsto_gammaSq_zero (g : Bilin V) {ι : Type*} {l : Filter ι}
    (K : ι → DisKinematics V) {M2 x : ℝ} (hM : ∀ i, (K i).M2 g = M2)
    (hx : ∀ i, (K i).xBj g = x) (hQ : Tendsto (fun i => (K i).Q2 g) l atTop) :
    Tendsto (fun i => (K i).gammaSq g) l (𝓝 0) := by
  have h := (hQ.inv_tendsto_atTop).const_mul (4 * M2 * x ^ 2)
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  simp only [Pi.inv_apply, gammaSq, hM, hx, div_eq_mul_inv]

/-- The kinematic factor `γ := √γ²`; on the physical region this is `2 M x / Q`. -/
def gamma (g : Bilin V) (K : DisKinematics V) : ℝ :=
  Real.sqrt (K.gammaSq g)

lemma gamma_def (g : Bilin V) (K : DisKinematics V) :
    K.gamma g = Real.sqrt (K.gammaSq g) := (rfl)

lemma gamma_nonneg (g : Bilin V) (K : DisKinematics V) : 0 ≤ K.gamma g :=
  Real.sqrt_nonneg _

/-- `γ` squares to `γ²` whenever `γ²` is non-negative, in particular for a target of
non-negative squared mass and a spacelike probe (`gammaSq_nonneg`). -/
lemma gamma_sq (g : Bilin V) (K : DisKinematics V) (h : 0 ≤ K.gammaSq g) :
    K.gamma g ^ 2 = K.gammaSq g :=
  Real.sq_sqrt h

/-- `γ > 0` for a massive target, a spacelike probe and `x ≠ 0`. -/
theorem gamma_pos (g : Bilin V) (K : DisKinematics V) (hM : 0 < K.M2 g)
    (hx : K.xBj g ≠ 0) (hQ : 0 < K.Q2 g) : 0 < K.gamma g :=
  Real.sqrt_pos.mpr (gammaSq_pos g K hM hx hQ)

/-- **The Bjorken limit of `γ`.** Along a family of kinematics with fixed target mass and
fixed Bjorken variable `x` whose hard scale `Q²` tends to infinity, `γ → 0`. -/
theorem tendsto_gamma_zero (g : Bilin V) {ι : Type*} {l : Filter ι}
    (K : ι → DisKinematics V) {M2 x : ℝ} (hM : ∀ i, (K i).M2 g = M2)
    (hx : ∀ i, (K i).xBj g = x) (hQ : Tendsto (fun i => (K i).Q2 g) l atTop) :
    Tendsto (fun i => (K i).gamma g) l (𝓝 0) := by
  simpa [gamma] using (tendsto_gammaSq_zero g K hM hx hQ).sqrt

/-- For a massive target and a spacelike probe, `γ` vanishes exactly at `x = 0`. -/
theorem gamma_eq_zero_iff (g : Bilin V) (K : DisKinematics V) (hM : 0 < K.M2 g)
    (hQ : 0 < K.Q2 g) : K.gamma g = 0 ↔ K.xBj g = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hx
    exact (gamma_pos g K hM hx hQ).ne' h
  · simp [gamma, gammaSq, h]

/-- **The Bjorken limit of `γ`, from above.** Along a family of kinematics with fixed positive
target mass and fixed nonzero Bjorken variable `x` whose hard scale `Q²` tends to infinity, `γ`
tends to `0` through positive values. -/
theorem tendsto_gamma_nhdsGT_zero (g : Bilin V) {ι : Type*} {l : Filter ι}
    (K : ι → DisKinematics V) {M2 x : ℝ} (hM2 : 0 < M2) (hx0 : x ≠ 0)
    (hM : ∀ i, (K i).M2 g = M2) (hx : ∀ i, (K i).xBj g = x)
    (hQ : Tendsto (fun i => (K i).Q2 g) l atTop) :
    Tendsto (fun i => (K i).gamma g) l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_gamma_zero g K hM hx hQ,
    (hQ.eventually_gt_atTop 0).mono fun i hi =>
      gamma_pos g (K i) (hM i ▸ hM2) (hx i ▸ hx0) hi⟩

end DisKinematics

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
