/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PhotonAbsorption
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# The real-photon limit of the virtual-photon cross sections

A hadronic tensor `W` at photon momentum `q` and target momentum `p` determines the cross sections
for the absorption of a transverse and of a longitudinal virtual photon. In Hand's convention for
the virtual-photon flux they are

  `σ_T = 8π²α / (W² - M²) · F₁`,  `σ_L = 8π²α / (W² - M²) · W(p_T, p_T) / (p_T · p_T)`,

where `F₁` is the transverse measurement `Hadronic.projectedF1`, `p_T = p - (p·q / q²) q` is the
direction of the longitudinal polarisation, `W²` is the squared photon–target invariant mass and
`M² = p·p`. This module studies them as the virtuality `Q² = -q²` vanishes.

Both are total functions of the kinematics. The transverse cross section keeps its physical meaning
at `Q² = 0`, where it is the photoproduction cross section. The longitudinal one is physically
meaningful only for `Q² ≠ 0`, `W² ≠ M²` and `p_T · p_T ≠ 0`: a real photon has no longitudinal
polarisation, and at `Q² = 0` the formal value comes from the convention for division by zero. Its
behaviour as `Q² → 0` is controlled by current conservation. Since `W(q, ·) = W(·, q) = 0`, the
polarisation `p_T` may be replaced by `p` when `Q² ≠ 0`, and

  `σ_L = 8π²α / (W² - M²) · Q² W(p, p) / ((p·q)² + Q² M²)`

(`longitudinalPhotonCrossSection_eq`), so that away from threshold `σ_L = O(Q²)` as soon as the
component `W(p, p)` stays bounded. This is a hypothesis on that one component only, not on the
whole hadronic tensor. For comparison, the conserved tensor with `F₂ = 0` satisfies, wherever
`Q² ≠ 0` and `p_T · p_T ≠ 0`, the pointwise identity `σ_L = -8π²α / (W² - M²) · F₁`, in which no
factor `Q²` appears (`longitudinalPhotonCrossSection_fromF1F2_zero`).

## Main definitions

* `handFactor g K α`: the factor `8π²α / (W² - M²)`.
* `transversePhotonCrossSection g K α e`, `longitudinalPhotonCrossSection g K α`: the two cross
  sections, as linear functionals of the hadronic tensor. The vector `e` is a transverse
  polarisation, of any normalisation.

## Main statements

* `longitudinalPhotonCrossSection_eq_of_isF1F2Decomposition`: `σ_L` in terms of the structure
  functions of a decomposed tensor.
* `abs_longitudinalPhotonCrossSection_le`: for a conserved tensor, `Q² > 0` and a target with
  `M² ≥ 0`, above threshold, `|σ_L| ≤ 32π²|α| |W(p, p)| / (W² - M²)³ · Q²`. The coefficient of
  `Q²` depends on the kinematics only through `W² - M²` and on the tensor only through `W(p, p)`.
* `isBigO_longitudinalPhotonCrossSection`, `tendsto_longitudinalPhotonCrossSection_zero`: for
  conserved tensors with `W(p, p)` bounded, the longitudinal photon decouples, at least linearly
  in `Q²`. Correspondingly `F_L = O(Q⁴)` (`isBigO_projectedFL`).
* `tendsto_transversePhotonCrossSection_add_longitudinalPhotonCrossSection`: if moreover `F₁` tends
  to its value at a real-photon point, then `σ_T + σ_L` tends to the photoproduction cross section
  there.
* `isBigO_projectedF2_iff`: `F₂ = O(Q²)` if and only if `σ_T + σ_L` stays bounded.
* `tendsto_projectedF2_div_Q2`: if `σ_T + σ_L → σ`, then `F₂ / Q² → σ / (4π²α)`.

The limits are taken along an arbitrary family of kinematics and tensors with `Q² → 0` and with
invariant mass and target mass converging to values with `W² ≠ M²`. Fixed invariant mass is the
special case of a constant `W²`. The limits that involve `σ_L` or `F₂` also require `Q² ≠ 0`
eventually along the family: points with `Q² = 0` are excluded because `σ_L` has only a formal
value there. The estimate of `F_L` needs no such condition, since `F_L = 0` at `Q² = 0`; its
hypotheses on the invariant masses and the tensor concern only the points with `Q² ≠ 0`.

## References

* L. N. Hand, *Experimental investigation of pion electroproduction*, Phys. Rev. **129** (1963)
  1834, for the flux convention.
* T. H. Bauer, R. D. Spital, D. R. Yennie and F. M. Pipkin, *The hadronic properties of the photon
  in high-energy interactions*, Rev. Mod. Phys. **50** (1978) 261.
* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open Asymptotics Filter Real Topology
open LinearMap (applyₗ)
open DIS.Kinematics DIS.Tensors.Hadronic

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### The cross sections -/

/-- The factor `8π²α / (W² - M²)` between a photoabsorption cross section and the corresponding
dimensionless structure function, for the virtual-photon flux in Hand's convention: the flux of
the real photon that gives the same photon–target invariant mass. -/
def handFactor (g : Bilin V) (K : DisKinematics V) (α : ℝ) : ℝ :=
  8 * π ^ 2 * α / (K.W2 g - K.M2 g)

theorem handFactor_def (g : Bilin V) (K : DisKinematics V) (α : ℝ) :
    handFactor g K α = 8 * π ^ 2 * α / (K.W2 g - K.M2 g) := (rfl)

/-- The factor is non-negative at non-negative coupling, at or above threshold. -/
theorem handFactor_nonneg {g : Bilin V} {K : DisKinematics V} {α : ℝ} (hα : 0 ≤ α)
    (hMW : K.M2 g ≤ K.W2 g) : 0 ≤ handFactor g K α := by
  rw [handFactor_def]
  exact div_nonneg (by positivity) (sub_nonneg.2 hMW)

/-- The cross section for the absorption of a photon of polarisation `e` transverse to `p` and
`q`, as a linear functional of the hadronic tensor: `8π²α / (W² - M²)` times the transverse
structure function measured along `e`. At `Q² = 0` this is the photoproduction cross section. -/
def transversePhotonCrossSection (g : Bilin V) (K : DisKinematics V) (α : ℝ) (e : V) :
    Bilin V →ₗ[ℝ] ℝ :=
  handFactor g K α • projectedF1 g e

@[simp]
theorem transversePhotonCrossSection_apply (g : Bilin V) (K : DisKinematics V) (α : ℝ) (e : V)
    (W : Bilin V) :
    transversePhotonCrossSection g K α e W = handFactor g K α * projectedF1 g e W := by
  simp [transversePhotonCrossSection]

/-- The cross section for the absorption of a longitudinal virtual photon, as a linear functional
of the hadronic tensor: `8π²α / (W² - M²)` times the component of the tensor along the
longitudinal polarisation `p_T / √(p_T · p_T)`. The definition is total, but it is physically
meaningful only for `Q² ≠ 0`, `W² ≠ M²` and `p_T · p_T ≠ 0`. -/
def longitudinalPhotonCrossSection (g : Bilin V) (K : DisKinematics V) (α : ℝ) :
    Bilin V →ₗ[ℝ] ℝ :=
  (handFactor g K α / g (pTransverse g K) (pTransverse g K)) •
    (applyₗ (pTransverse g K) ∘ₗ applyₗ (pTransverse g K))

@[simp]
theorem longitudinalPhotonCrossSection_apply (g : Bilin V) (K : DisKinematics V) (α : ℝ)
    (W : Bilin V) :
    longitudinalPhotonCrossSection g K α W = handFactor g K α *
      (W (pTransverse g K) (pTransverse g K) / g (pTransverse g K) (pTransverse g K)) := by
  simp [longitudinalPhotonCrossSection, div_mul_eq_mul_div, mul_div_assoc]

section Kinematics

variable {g W : Bilin V} {K : DisKinematics V} {α : ℝ}

/-- At non-negative coupling, at or above threshold, the transverse cross section is non-negative
when `g(e, e) ≤ 0` and the tensor is non-negative on the polarisation `e`. -/
theorem transversePhotonCrossSection_nonneg {e : V} (hα : 0 ≤ α) (hMW : K.M2 g ≤ K.W2 g)
    (hee : g e e ≤ 0) (hW : 0 ≤ W e e) : 0 ≤ transversePhotonCrossSection g K α e W := by
  rw [transversePhotonCrossSection_apply]
  exact mul_nonneg (handFactor_nonneg hα hMW) (projectedF1_nonneg hee hW)

/-- At non-negative coupling, at or above threshold, the longitudinal cross section is non-negative
when `p_T · p_T ≥ 0` and the tensor is non-negative on `p_T`. -/
theorem longitudinalPhotonCrossSection_nonneg (hα : 0 ≤ α) (hMW : K.M2 g ≤ K.W2 g)
    (hTT : 0 ≤ g (pTransverse g K) (pTransverse g K))
    (hW : 0 ≤ W (pTransverse g K) (pTransverse g K)) :
    0 ≤ longitudinalPhotonCrossSection g K α W := by
  rw [longitudinalPhotonCrossSection_apply]
  exact mul_nonneg (handFactor_nonneg hα hMW) (div_nonneg hW hTT)

/-- The longitudinal cross section in terms of the longitudinal structure function:
`2 x σ_L = 8π²α / (W² - M²) · F_L`. -/
theorem two_xBj_mul_longitudinalPhotonCrossSection (g W : Bilin V) (K : DisKinematics V) (α : ℝ) :
    2 * K.xBj g * longitudinalPhotonCrossSection g K α W =
      handFactor g K α * projectedFL g K W := by
  rw [longitudinalPhotonCrossSection_apply, projectedFL_apply]
  ring

/-- In a photon frame the average of the transverse cross sections over the two transverse axes is
the absorption `PhotonFrame.sigmaT`, times `8π²α / (W² - M²)`. -/
theorem transversePhotonCrossSection_add_div_two_eq_handFactor_mul_sigmaT
    (B : DIS.Polarized.PhotonFrame g K) (W : Bilin V) :
    (transversePhotonCrossSection g K α (B.basis 1) W +
        transversePhotonCrossSection g K α (B.basis 2) W) / 2 =
      handFactor g K α * B.sigmaT W := by
  simp [B.gram, ← mul_add, mul_div_assoc]

/-- In a photon frame the longitudinal cross section is the absorption `PhotonFrame.sigmaL` on the
unit longitudinal polarisation, times `8π²α / (W² - M²)`. -/
theorem longitudinalPhotonCrossSection_eq_handFactor_mul_sigmaL
    (B : DIS.Polarized.PhotonFrame g K) (W : Bilin V) :
    longitudinalPhotonCrossSection g K α W = handFactor g K α * B.sigmaL W := by
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero B.xBj_pos.ne') ?_
  rw [two_xBj_mul_longitudinalPhotonCrossSection, ← B.two_xBj_mul_sigmaL]
  ring

/-- **Current conservation removes the longitudinal polarisation vector.** For a conserved tensor
and `Q² ≠ 0`,

  `σ_L = 8π²α / (W² - M²) · Q² W(p, p) / ((p·q)² + Q² M²)`.

The right-hand side has no singularity at `Q² = 0` as long as `p·q ≠ 0`. -/
theorem longitudinalPhotonCrossSection_eq (hSymm : g.IsSymm) (hQ : K.Q2 g ≠ 0)
    (hleft : ∀ v, W K.q v = 0) (hright : ∀ v, W v K.q = 0) (α : ℝ) :
    longitudinalPhotonCrossSection g K α W =
      handFactor g K α * (K.Q2 g * W K.p K.p / (g K.p K.q ^ 2 + K.Q2 g * K.M2 g)) := by
  have hTT := Q2_mul_pTransverse_self g K hSymm ((q_sq_ne_zero_iff g K).2 hQ)
  rw [longitudinalPhotonCrossSection_apply,
    apply_pTransverse_pTransverse_eq_apply_p_p hleft hright, K.M2_def,
    add_comm (g K.p K.q ^ 2), ← hTT, mul_div_mul_left _ _ hQ]

/-- **Linear suppression of the longitudinal photon.** For a conserved tensor, `Q² > 0`, a target
of non-negative mass squared and an invariant mass above threshold,

  `|σ_L| ≤ 32π²|α| |W(p, p)| / (W² - M²)³ · Q²`.

The coefficient depends on the kinematics only through `W² - M²` and on the tensor only through
`W(p, p)`, so a bound on `W(p, p)` over a range of invariant masses away from threshold makes the
suppression uniform over that range. -/
theorem abs_longitudinalPhotonCrossSection_le (hSymm : g.IsSymm) (hQ : 0 < K.Q2 g)
    (hM : 0 ≤ K.M2 g) (hMW : K.M2 g < K.W2 g)
    (hleft : ∀ v, W K.q v = 0) (hright : ∀ v, W v K.q = 0) (α : ℝ) :
    |longitudinalPhotonCrossSection g K α W| ≤
      32 * π ^ 2 * |α| * |W K.p K.p| / (K.W2 g - K.M2 g) ^ 3 * K.Q2 g := by
  have hD : 0 < K.W2 g - K.M2 g := sub_pos.2 hMW
  have hden := K.W2_sub_M2_sq_div_four_le g hSymm hQ.le hM hMW.le
  have hdenPos : 0 < g K.p K.q ^ 2 + K.Q2 g * K.M2 g :=
    (by positivity : 0 < (K.W2 g - K.M2 g) ^ 2 / 4).trans_le hden
  rw [longitudinalPhotonCrossSection_eq hSymm hQ.ne' hleft hright, handFactor_def]
  simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos pi_pos, abs_of_pos hD,
    abs_of_pos hQ, abs_of_pos hdenPos]
  calc 8 * π ^ 2 * |α| / (K.W2 g - K.M2 g) *
        (K.Q2 g * |W K.p K.p| / (g K.p K.q ^ 2 + K.Q2 g * K.M2 g))
      ≤ 8 * π ^ 2 * |α| / (K.W2 g - K.M2 g) *
        (K.Q2 g * |W K.p K.p| / ((K.W2 g - K.M2 g) ^ 2 / 4)) := by gcongr
    _ = 32 * π ^ 2 * |α| * |W K.p K.p| / (K.W2 g - K.M2 g) ^ 3 * K.Q2 g := by
        field_simp
        ring

/-- The longitudinal cross section of a tensor with structure functions `F₁` and `F₂ = (p·q) F₂c`:
`σ_L = 8π²α / (W² - M²) · (F₂c (p_T · p_T) - F₁)` at every kinematic point with `Q² ≠ 0` and
`p_T · p_T ≠ 0`. -/
theorem longitudinalPhotonCrossSection_eq_of_isF1F2Decomposition {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hSymm : g.IsSymm) (hQ : K.Q2 g ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (α : ℝ) :
    longitudinalPhotonCrossSection g K α W =
      handFactor g K α * (F2c * g (pTransverse g K) (pTransverse g K) - F1) := by
  rw [longitudinalPhotonCrossSection_apply, apply_pTransverse_self g K _ hSymm
    ((q_sq_ne_zero_iff g K).2 hQ) F1 F2c hW]
  field_simp

/-- The conserved tensor with `F₂ = 0` has longitudinal cross section `-8π²α / (W² - M²) · F₁` at
every kinematic point with `Q² ≠ 0` and `p_T · p_T ≠ 0`. -/
theorem longitudinalPhotonCrossSection_fromF1F2_zero (hSymm : g.IsSymm) (hQ : K.Q2 g ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (α F1 : ℝ) :
    longitudinalPhotonCrossSection g K α (fromF1F2 g K F1 0) = -(handFactor g K α * F1) := by
  simp only [longitudinalPhotonCrossSection_eq_of_isF1F2Decomposition
    (fromF1F2_isDecomposition g K F1 0) hSymm hQ hTT, zero_mul, zero_sub, mul_neg]

/-- **`F₂` in terms of the photoabsorption cross sections.** For `Q² ≠ 0`,

  `8π²α / (W² - M²) · F₂ = Q² (p·q) / ((p·q)² + Q² M²) · (σ_T + σ_L)`. -/
theorem handFactor_mul_projectedF2 (hSymm : g.IsSymm) (hQ : K.Q2 g ≠ 0) (α : ℝ) (e : V)
    (W : Bilin V) :
    handFactor g K α * projectedF2 g K e W =
      K.Q2 g * (g K.p K.q / (g K.p K.q ^ 2 + K.Q2 g * K.M2 g) *
        (transversePhotonCrossSection g K α e W + longitudinalPhotonCrossSection g K α W)) := by
  have hTT := Q2_mul_pTransverse_self g K hSymm ((q_sq_ne_zero_iff g K).2 hQ)
  rw [transversePhotonCrossSection_apply, longitudinalPhotonCrossSection_apply, projectedF2_apply,
    projectedF2Coeff_apply, K.M2_def, add_comm (g K.p K.q ^ 2), ← hTT]
  field_simp
  ring

end Kinematics

/-! ### The limit of vanishing virtuality -/

section Limit

variable {ι : Type*} {l : Filter ι} {g : Bilin V} {K : ι → DisKinematics V} {W : ι → Bilin V}
  {e : ι → V} {α s m : ℝ}

/-- The factor `8π²α / (W² - M²)` is continuous in the invariant mass and the target mass away
from threshold. -/
theorem tendsto_handFactor (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s))
    (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m)) (hs : s ≠ m) (α : ℝ) :
    Tendsto (fun i ↦ handFactor g (K i) α) l (𝓝 (8 * π ^ 2 * α / (s - m))) := by
  simp only [handFactor_def]
  exact tendsto_const_nhds.div (hW2.sub hM2) (sub_ne_zero.2 hs)

/-- **The longitudinal photon decouples at least linearly in the virtuality.** Along a family of
conserved hadronic tensors whose component `W(p, p)` stays bounded as `Q² → 0` through nonzero
values, away from threshold, `σ_L = O(Q²)`. -/
theorem isBigO_longitudinalPhotonCrossSection (hSymm : g.IsSymm)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0)) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s)) (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m))
    (hs : s ≠ m) (hleft : ∀ᶠ i in l, ∀ v, W i (K i).q v = 0)
    (hright : ∀ᶠ i in l, ∀ v, W i v (K i).q = 0)
    (hreg : (fun i ↦ W i (K i).p (K i).p) =O[l] fun _ ↦ (1 : ℝ)) (α : ℝ) :
    (fun i ↦ longitudinalPhotonCrossSection g (K i) α (W i)) =O[l] fun i ↦ (K i).Q2 g := by
  have hne : ((0 + s - m) / 2) ^ 2 + 0 * m ≠ 0 := by
    simpa using sub_ne_zero.2 hs
  have hcoef := ((tendsto_handFactor hW2 hM2 hs α).div
    (DisKinematics.tendsto_pq_sq_add_Q2_mul_M2 g hSymm hQ hW2 hM2) hne).isBigO_one ℝ
  have h := (isBigO_refl (fun i ↦ (K i).Q2 g) l).mul (hcoef.mul hreg)
  simp only [mul_one] at h
  refine h.congr' ?_ .rfl
  filter_upwards [hQ₀, hleft, hright] with i hi hl hr
  rw [longitudinalPhotonCrossSection_eq hSymm hi hl hr, Pi.div_apply]
  ring

/-- **The longitudinal structure function vanishes quadratically in the virtuality.** Along a
family of conserved hadronic tensors whose component `W(p, p)` stays bounded as `Q² → 0`, away from
threshold, `F_L = O(Q⁴)`: one power of `Q²` is that of the longitudinal cross section, and the other
is that of the Bjorken variable in `8π²α / (W² - M²) · F_L = 2 x σ_L`. The family may contain points
with `Q² = 0`, where `F_L = 0`. The other hypotheses on the family are along the
filter `l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}`, so nothing is assumed of the invariant masses or of the tensor
at those points. -/
theorem isBigO_projectedFL (hSymm : g.IsSymm)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0))
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) (l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}) (𝓝 s))
    (hM2 : Tendsto (fun i ↦ (K i).M2 g) (l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}) (𝓝 m)) (hs : s ≠ m)
    (hleft : ∀ᶠ i in l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}, ∀ v, W i (K i).q v = 0)
    (hright : ∀ᶠ i in l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}, ∀ v, W i v (K i).q = 0)
    (hreg : (fun i ↦ W i (K i).p (K i).p) =O[l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}] fun _ ↦ (1 : ℝ)) :
    (fun i ↦ projectedFL g (K i) (W i)) =O[l] fun i ↦ (K i).Q2 g ^ 2 := by
  have hsm : s - m ≠ 0 := sub_ne_zero.2 hs
  have hh₀ : 8 * π ^ 2 * 1 / (s - m) ≠ 0 := by positivity
  have hQ' := hQ.mono_left (inf_le_left (b := 𝓟 {i | (K i).Q2 g ≠ 0}))
  have hcoef := (((DisKinematics.tendsto_pq g hSymm hQ' hW2 hM2).mul
    (DisKinematics.tendsto_pq_sq_add_Q2_mul_M2 g hSymm hQ' hW2 hM2)).inv₀
      (by simpa using hsm)).isBigO_one ℝ
  have h := (isBigO_refl (fun i ↦ (K i).Q2 g ^ 2) _).mul (hcoef.mul hreg)
  simp only [mul_one] at h
  -- The estimate at the points with `Q² ≠ 0`, where `σ_L` has its conserved form.
  have hne : (fun i ↦ projectedFL g (K i) (W i)) =O[l ⊓ 𝓟 {i | (K i).Q2 g ≠ 0}]
      fun i ↦ (K i).Q2 g ^ 2 := by
    refine h.congr' ?_ .rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _), hleft, hright,
      (tendsto_handFactor hW2 hM2 hs 1).eventually_ne hh₀] with i hQi hl hr hi
    refine mul_left_cancel₀ hi ?_
    rw [← two_xBj_mul_longitudinalPhotonCrossSection,
      longitudinalPhotonCrossSection_eq hSymm hQi hl hr, DisKinematics.xBj_def]
    field_simp
  obtain ⟨c, hc⟩ := hne.bound
  refine .of_bound c ((eventually_inf_principal.1 hc).mono fun i hi ↦ ?_)
  by_cases hQi : (K i).Q2 g = 0
  · simp [projectedFL_apply, DisKinematics.xBj_def, hQi]
  · exact hi hQi

/-- **The longitudinal photon decouples.** The longitudinal cross section of a conserved hadronic
tensor whose component `W(p, p)` stays bounded tends to zero as `Q² → 0` through nonzero values,
away from threshold. -/
theorem tendsto_longitudinalPhotonCrossSection_zero (hSymm : g.IsSymm)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0)) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s)) (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m))
    (hs : s ≠ m) (hleft : ∀ᶠ i in l, ∀ v, W i (K i).q v = 0)
    (hright : ∀ᶠ i in l, ∀ v, W i v (K i).q = 0)
    (hreg : (fun i ↦ W i (K i).p (K i).p) =O[l] fun _ ↦ (1 : ℝ)) (α : ℝ) :
    Tendsto (fun i ↦ longitudinalPhotonCrossSection g (K i) α (W i)) l (𝓝 0) :=
  (isBigO_longitudinalPhotonCrossSection hSymm hQ hQ₀ hW2 hM2 hs hleft hright hreg
    α).trans_tendsto hQ

/-- **The photoproduction cross section is the limit of the transverse one.** If the transverse
structure function is continuous at the point `(K₀, e₀, W₀)` along the family, then so is the
transverse cross section, away from threshold. For `Q² = 0` at `K₀` the limit is the
photoproduction cross section. -/
theorem tendsto_transversePhotonCrossSection {K₀ : DisKinematics V} {W₀ : Bilin V} {e₀ : V}
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 (K₀.W2 g)))
    (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 (K₀.M2 g))) (hs : K₀.W2 g ≠ K₀.M2 g)
    (hF1 : Tendsto (fun i ↦ projectedF1 g (e i) (W i)) l (𝓝 (projectedF1 g e₀ W₀))) (α : ℝ) :
    Tendsto (fun i ↦ transversePhotonCrossSection g (K i) α (e i) (W i)) l
      (𝓝 (transversePhotonCrossSection g K₀ α e₀ W₀)) := by
  simp only [transversePhotonCrossSection_apply]
  rw [handFactor_def g K₀]
  exact (tendsto_handFactor hW2 hM2 hs α).mul hF1

/-- **The total virtual-photon cross section tends to the photoproduction cross section.** The
kinematics `K₀` is that of a real photon, approached through nonzero values of `Q²`. The transverse
structure function is assumed continuous there, and the conserved tensors `W i` are assumed to have
a bounded component `W(p, p)`; the longitudinal cross section then drops out of the limit. -/
theorem tendsto_transversePhotonCrossSection_add_longitudinalPhotonCrossSection
    {K₀ : DisKinematics V} {W₀ : Bilin V} {e₀ : V} (hSymm : g.IsSymm) (hK₀ : K₀.Q2 g = 0)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 (K₀.Q2 g))) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 (K₀.W2 g)))
    (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 (K₀.M2 g))) (hs : K₀.W2 g ≠ K₀.M2 g)
    (hleft : ∀ᶠ i in l, ∀ v, W i (K i).q v = 0) (hright : ∀ᶠ i in l, ∀ v, W i v (K i).q = 0)
    (hreg : (fun i ↦ W i (K i).p (K i).p) =O[l] fun _ ↦ (1 : ℝ))
    (hF1 : Tendsto (fun i ↦ projectedF1 g (e i) (W i)) l (𝓝 (projectedF1 g e₀ W₀))) (α : ℝ) :
    Tendsto (fun i ↦ transversePhotonCrossSection g (K i) α (e i) (W i) +
        longitudinalPhotonCrossSection g (K i) α (W i)) l
      (𝓝 (transversePhotonCrossSection g K₀ α e₀ W₀)) := by
  rw [hK₀] at hQ
  simpa using (tendsto_transversePhotonCrossSection hW2 hM2 hs hF1 α).add
    (tendsto_longitudinalPhotonCrossSection_zero hSymm hQ hQ₀ hW2 hM2 hs hleft hright hreg α)

/-- At nonzero coupling, `F₂ / Q²` is `σ_T + σ_L` times a coefficient that tends to
`1 / (4π²α)` as `Q² → 0` through nonzero values, away from threshold. -/
private theorem exists_projectedF2_eq (hSymm : g.IsSymm) (hα : α ≠ 0)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0)) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s)) (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m))
    (hs : s ≠ m) :
    ∃ c : ι → ℝ, Tendsto c l (𝓝 (4 * π ^ 2 * α)⁻¹) ∧
      ∀ᶠ i in l, projectedF2 g (K i) (e i) (W i) = (K i).Q2 g *
        (c i * (transversePhotonCrossSection g (K i) α (e i) (W i) +
          longitudinalPhotonCrossSection g (K i) α (W i))) := by
  have hsm : s - m ≠ 0 := sub_ne_zero.2 hs
  have hh := tendsto_handFactor hW2 hM2 hs α
  have hh₀ : 8 * π ^ 2 * α / (s - m) ≠ 0 := by positivity
  refine ⟨fun i ↦ (handFactor g (K i) α)⁻¹ * (g (K i).p (K i).q /
    (g (K i).p (K i).q ^ 2 + (K i).Q2 g * (K i).M2 g)), ?_, ?_⟩
  · convert (hh.inv₀ hh₀).mul ((DisKinematics.tendsto_pq g hSymm hQ hW2 hM2).div
      (DisKinematics.tendsto_pq_sq_add_Q2_mul_M2 g hSymm hQ hW2 hM2) (by simpa using hsm)) using 2
    simp only [zero_add, zero_mul, add_zero]
    field_simp
    ring
  · filter_upwards [hQ₀, hh.eventually_ne hh₀] with i hi hhi
    refine mul_left_cancel₀ hhi ?_
    rw [handFactor_mul_projectedF2 hSymm hi]
    field_simp

/-- **`F₂` vanishes linearly in `Q²` exactly when the total photoabsorption cross section stays
bounded.** Away from threshold and at nonzero coupling, `F₂ = O(Q²)` as `Q² → 0` through nonzero
values if and only if `σ_T + σ_L = O(1)`. Neither side assumes that the cross sections converge. -/
theorem isBigO_projectedF2_iff (hSymm : g.IsSymm) (hα : α ≠ 0)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0)) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s)) (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m))
    (hs : s ≠ m) :
    ((fun i ↦ projectedF2 g (K i) (e i) (W i)) =O[l] fun i ↦ (K i).Q2 g) ↔
      (fun i ↦ transversePhotonCrossSection g (K i) α (e i) (W i) +
        longitudinalPhotonCrossSection g (K i) α (W i)) =O[l] fun _ ↦ (1 : ℝ) := by
  obtain ⟨c, hc, hF⟩ := exists_projectedF2_eq (e := e) (W := W) hSymm hα hQ hQ₀ hW2 hM2 hs
  have hc₀ : (4 * π ^ 2 * α)⁻¹ ≠ 0 := by positivity
  -- Cancel `Q²`, then the coefficient `c`, which has a nonzero limit.
  have hone : (fun i ↦ (K i).Q2 g / (K i).Q2 g) =ᶠ[l] fun _ ↦ (1 : ℝ) :=
    hQ₀.mono fun _ hi ↦ div_self hi
  rw [isBigO_congr hF .rfl, isBigO_mul_iff_isBigO_div hQ₀, isBigO_congr .rfl hone]
  simp only [mul_comm (c _), ← smul_eq_mul]
  exact (hc.isTheta_smul hc₀).isBigO_congr_left

/-- **The limit of `F₂ / Q²` from that of the total photoabsorption cross section.** If
`σ_T + σ_L` tends to `σ` as `Q² → 0` through nonzero values, away from threshold and at nonzero
coupling, then `F₂ / Q²` tends to `σ / (4π²α)`. When
`tendsto_transversePhotonCrossSection_add_longitudinalPhotonCrossSection` applies, `σ` is the
photoproduction cross section. -/
theorem tendsto_projectedF2_div_Q2 (hSymm : g.IsSymm) (hα : α ≠ 0)
    (hQ : Tendsto (fun i ↦ (K i).Q2 g) l (𝓝 0)) (hQ₀ : ∀ᶠ i in l, (K i).Q2 g ≠ 0)
    (hW2 : Tendsto (fun i ↦ (K i).W2 g) l (𝓝 s)) (hM2 : Tendsto (fun i ↦ (K i).M2 g) l (𝓝 m))
    (hs : s ≠ m) {σ : ℝ}
    (hσ : Tendsto (fun i ↦ transversePhotonCrossSection g (K i) α (e i) (W i) +
      longitudinalPhotonCrossSection g (K i) α (W i)) l (𝓝 σ)) :
    Tendsto (fun i ↦ projectedF2 g (K i) (e i) (W i) / (K i).Q2 g) l
      (𝓝 (σ / (4 * π ^ 2 * α))) := by
  obtain ⟨c, hc, hF⟩ := exists_projectedF2_eq (e := e) (W := W) hSymm hα hQ hQ₀ hW2 hM2 hs
  rw [div_eq_inv_mul]
  refine (hc.mul hσ).congr' ?_
  filter_upwards [hF, hQ₀] with i hi hi₀
  rw [hi, mul_div_cancel_left₀ _ hi₀]

end Limit

end EpsilonEridani.QFT.Scattering.Photoproduction
