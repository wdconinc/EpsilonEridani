/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.StructureFunctions

/-!
# Photon absorption in polarised deep-inelastic scattering

In the target rest frame, write `p = M e₀`, `q = ν e₀ + κ e₃`, with `κ > 0` and
`Q² = κ² - ν² > 0`. The oriented orthonormal frame fixes the transverse photon
polarisations and the sign of the volume form. Spin along `e₃` measures the transverse
helicity difference, while spin along `e₁` measures longitudinal-transverse interference.
The longitudinal photon polarisation is `(κ e₀ + ν e₃)/Q`.

The absorption cross sections are in structure-function units (a common photon-flux
factor has been divided out). The antisymmetric tensor is represented with its factor
of `i` divided out, as in `fromG1G2`. Half the difference `σ₋ − σ₊` of the two circular
transverse absorptions is therefore the antisymmetric `(e₁,e₂)` entry, with the orientation chosen
by the frame determinant. The longitudinal-transverse interference uses the
antisymmetric entry between the longitudinal polarisation and `e₂`.

The unpolarised absorptions satisfy `σ_T = F₁` (`PhotonFrame.sigmaT_eq_F1`) and
`2x σ_L = F_L` (`PhotonFrame.two_xBj_mul_sigmaL`, with `F_L` given by `projectedFL`).
For `σ_T ≠ 0`, the virtual-photon asymmetries `A₁ = σ_TT'/σ_T` (`PhotonFrame.A1`) and
`A₂ = σ_LT'/σ_T` (`PhotonFrame.A2`) are defined. For the decomposed tensor with `F₁ ≠ 0`,
they obey `A₁ = (g₁ − γ² g₂)/F₁`
(`PhotonFrame.A1_eq`) and `A₂ = γ (g₁ + g₂)/F₁` (`PhotonFrame.A2_eq`).
For `F₁ ≠ 0` and `γ ≠ 0`, `g1_eq_and_g2_eq_of_asymmetry_relations` inverts these relations
to recover the spin structure functions as `g₁ = F₁ (A₁ + γ A₂)/(1 + γ²)` and
`g₂ = F₁ (A₂/γ − A₁)/(1 + γ²)`. In the photon frame, `γ` is positive, so
`PhotonFrame.g1_eq_and_g2_eq_of_asymmetries` performs this inversion for `F₁ ≠ 0`.

The condition `γ ≠ 0` is necessary and is a property of the change of basis, not of the
data. The map `(g₁, g₂) ↦ (A₁, A₂)` is injective exactly when `γ ≠ 0`
(`injective_asymmetry_relations_iff`), which for a massive target and a spacelike probe is
`x ≠ 0` (`injective_asymmetry_relations_iff_xBj_ne_zero`). As `γ → 0` the inversion for `g₁`
stays regular (`tendsto_g1_of_asymmetries_nhds_zero`), while the inversion for `g₂`, in which
`A₂` carries the weight `F₁/(γ (1 + γ²))`, diverges for any fixed `A₂ ≠ 0`
(`tendsto_abs_g2_of_asymmetries_nhdsNE_zero`). Along a family of kinematics with `γ → 0`
through positive values the transverse asymmetry therefore loses its grip on `g₂`
(`tendsto_abs_g2_of_asymmetries_of_tendsto_gamma`), in particular in the Bjorken limit
`Q² → ∞` at fixed `x ≠ 0`, where `DisKinematics.tendsto_gamma_nhdsGT_zero` supplies `γ → 0` through
positive values.

References: M. Anselmino, A. Efremov and E. Leader, Phys. Rept. 261 (1995) 1, §§2–3;
B. Lampe and E. Reya, Phys. Rept. 332 (2000) 1, §§2–3.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Kinematics Tensors.Hadronic
open Filter Topology
open LinearMap (applyₗ)
open Module (Basis)

/-- Inversion of the two virtual-photon asymmetry relations for nonzero `F₁` and `γ`,
independent of the choice of photon frame. -/
theorem g1_eq_and_g2_eq_of_asymmetry_relations {F1 γ g₁ g₂ a₁ a₂ : ℝ}
    (hF : F1 ≠ 0) (hγ : γ ≠ 0) (h₁ : a₁ = (g₁ - γ ^ 2 * g₂) / F1)
    (h₂ : a₂ = γ * (g₁ + g₂) / F1) :
    g₁ = F1 * (a₁ + γ * a₂) / (1 + γ ^ 2) ∧
      g₂ = F1 * (a₂ / γ - a₁) / (1 + γ ^ 2) := by
  rw [h₁, h₂]
  have hden : 1 + γ ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp [hF, hγ, hden] <;> ring

/-- **The asymmetries determine the spin structure functions exactly when `γ ≠ 0`.** For
`F₁ ≠ 0`, the change of basis `(g₁, g₂) ↦ (A₁, A₂) = ((g₁ − γ² g₂)/F₁, γ (g₁ + g₂)/F₁)` is
injective if and only if `γ ≠ 0`. At `γ = 0` it sends `(g₁, g₂)` to `(g₁/F₁, 0)` whatever `g₂`
is, so the asymmetries carry no information on `g₂` there. -/
theorem injective_asymmetry_relations_iff {F1 γ : ℝ} (hF : F1 ≠ 0) :
    Function.Injective
        (fun G : ℝ × ℝ => ((G.1 - γ ^ 2 * G.2) / F1, γ * (G.1 + G.2) / F1)) ↔
      γ ≠ 0 := by
  refine ⟨fun h hγ => ?_, fun hγ G G' hGG' => ?_⟩
  · subst hγ
    simpa using @h (0, 0) (0, 1) (by simp)
  · rw [Prod.mk.injEq] at hGG'
    obtain ⟨h₁, h₂⟩ := g1_eq_and_g2_eq_of_asymmetry_relations (g₁ := G.1) (g₂ := G.2) hF hγ
      rfl rfl
    obtain ⟨h₁', h₂'⟩ := g1_eq_and_g2_eq_of_asymmetry_relations (g₁ := G'.1) (g₂ := G'.2) hF hγ
      rfl rfl
    rw [hGG'.1, hGG'.2] at h₁ h₂
    exact Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)

/-- The inversion `g₁ = F₁ (A₁ + γ A₂)/(1 + γ²)` of `g1_eq_and_g2_eq_of_asymmetry_relations`
is regular at `γ = 0`: at fixed `F₁`, `A₁` and `A₂` it tends to `F₁ A₁`, the transverse
asymmetry entering only through the weight `F₁ γ/(1 + γ²)`, which vanishes there. -/
theorem tendsto_g1_of_asymmetries_nhds_zero (F1 a₁ a₂ : ℝ) :
    Tendsto (fun γ : ℝ => F1 * (a₁ + γ * a₂) / (1 + γ ^ 2)) (𝓝 0) (𝓝 (F1 * a₁)) := by
  have hc : Continuous (fun γ : ℝ => F1 * (a₁ + γ * a₂) / (1 + γ ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun γ => by positivity
  simpa using hc.tendsto 0

/-- **The inversion for `g₂` is singular as `γ → 0`.** At fixed `F₁ ≠ 0`, fixed `A₁` and fixed
`A₂ ≠ 0`, the value `g₂ = F₁ (A₂/γ − A₁)/(1 + γ²)` reconstructed by
`g1_eq_and_g2_eq_of_asymmetry_relations` diverges in absolute value as `γ → 0` with `γ ≠ 0`:
the transverse asymmetry enters `g₂` with the weight `F₁/(γ (1 + γ²))`. -/
theorem tendsto_abs_g2_of_asymmetries_nhdsNE_zero {F1 a₁ a₂ : ℝ} (hF : F1 ≠ 0)
    (ha₂ : a₂ ≠ 0) :
    Tendsto (fun γ : ℝ => |F1 * (a₂ / γ - a₁) / (1 + γ ^ 2)|) (𝓝[≠] 0) atTop := by
  -- Away from `γ = 0`, `|g₂| = |γ g₂| · |γ|⁻¹`, and `γ g₂ = F₁ (A₂ − γ A₁)/(1 + γ²)` is
  -- continuous with the nonzero value `F₁ A₂` at `γ = 0`.
  have hc : Continuous (fun γ : ℝ => |F1 * (a₂ - γ * a₁) / (1 + γ ^ 2)|) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun γ => by positivity).abs
  have hlim : Tendsto (fun γ : ℝ => |F1 * (a₂ - γ * a₁) / (1 + γ ^ 2)|) (𝓝[≠] 0)
      (𝓝 |F1 * a₂|) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun γ : ℝ => |γ⁻¹|) (𝓝[≠] 0) atTop :=
    tendsto_norm_inv_nhdsNE_zero_atTop
  refine (hlim.pos_mul_atTop (by positivity) hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
  rw [← abs_mul]
  congr 1
  field_simp

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- **The asymmetries determine the spin structure functions exactly when `x ≠ 0`.** For a
massive target, a spacelike probe and `F₁ ≠ 0`, the change of basis
`(g₁, g₂) ↦ ((g₁ − γ² g₂)/F₁, γ (g₁ + g₂)/F₁)` at the kinematic factor `γ` of `K` is
injective if and only if the Bjorken variable is nonzero. -/
theorem injective_asymmetry_relations_iff_xBj_ne_zero (g : Bilin V) (K : DisKinematics V)
    (hM : 0 < K.M2 g) (hQ : 0 < K.Q2 g) {F1 : ℝ} (hF : F1 ≠ 0) :
    Function.Injective (fun G : ℝ × ℝ =>
        ((G.1 - K.gammaSq g * G.2) / F1, K.gamma g * (G.1 + G.2) / F1)) ↔
      K.xBj g ≠ 0 := by
  rw [← DisKinematics.gamma_sq g K (DisKinematics.gammaSq_nonneg g K hM.le hQ.le),
    injective_asymmetry_relations_iff hF, ne_eq, ne_eq,
    DisKinematics.gamma_eq_zero_iff g K hM hQ]

/-- **As `γ → 0` the transverse asymmetry loses its grip on `g₂`.** Along any family of
kinematics whose kinematic factor `γ` tends to `0` through positive values (small `x` at fixed
`Q²`, or the Bjorken limit), the value `g₂ = F₁ (A₂/γ − A₁)/(1 + γ²)` reconstructed from fixed
asymmetries `A₁` and `A₂ ≠ 0` with `F₁ ≠ 0` diverges in absolute value.

In the Bjorken limit, with fixed target mass `M² > 0`, fixed Bjorken `x ≠ 0` and `Q² → ∞`, the
hypothesis on `γ` is `DisKinematics.tendsto_gamma_nhdsGT_zero`, so the divergence there is
`tendsto_abs_g2_of_asymmetries_of_tendsto_gamma g K
(DisKinematics.tendsto_gamma_nhdsGT_zero g K hM2 hx0 hM hx hQ) hF ha₂`. -/
theorem tendsto_abs_g2_of_asymmetries_of_tendsto_gamma (g : Bilin V) {ι : Type*}
    {l : Filter ι} (K : ι → DisKinematics V) (hγ : Tendsto (fun i => (K i).gamma g) l (𝓝[>] 0))
    {F1 a₁ a₂ : ℝ} (hF : F1 ≠ 0) (ha₂ : a₂ ≠ 0) :
    Tendsto (fun i => |F1 * (a₂ / (K i).gamma g - a₁) / (1 + (K i).gammaSq g)|) l atTop := by
  refine ((tendsto_abs_g2_of_asymmetries_nhdsNE_zero (a₁ := a₁) hF ha₂).comp
    (hγ.mono_right (nhdsWithin_mono _ fun _ h => ne_of_gt h))).congr' ?_
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hγ] with i (hi : 0 < (K i).gamma g)
  rw [DisKinematics.gamma_def, Real.sqrt_pos] at hi
  rw [Function.comp_apply, DisKinematics.gamma_sq g (K i) hi.le]

/-- An oriented orthonormal rest frame of the target with the photon moving along the
positive third spatial axis. The energy and mass are positive and the photon is spacelike.
The basis determines the orientation through its determinant. -/
@[ext]
structure PhotonFrame (g : Bilin V) (K : DisKinematics V) where
  /-- The ordered basis (time, first, second, third spatial directions). -/
  basis : Basis (Fin 4) ℝ V
  /-- The metric has signature `(+,-,-,-)` in this basis. -/
  gram : ∀ i j, g (basis i) (basis j) = if i = j then if i = 0 then 1 else -1 else 0
  /-- The hadron is at rest in the frame. -/
  p_rest : K.p = (basis.repr K.p 0) • basis 0
  /-- The photon has no transverse momentum in the frame. -/
  q_axis : K.q = (basis.repr K.q 0) • basis 0 + (basis.repr K.q 3) • basis 3
  /-- Positive target mass. -/
  mass_coord_pos : 0 < basis.repr K.p 0
  /-- Positive photon energy. -/
  energy_coord_pos : 0 < basis.repr K.q 0
  /-- Positive longitudinal photon momentum. -/
  momentum_coord_pos : 0 < basis.repr K.q 3
  /-- Spacelike virtual photon. -/
  virtuality_pos : 0 < K.Q2 g

namespace PhotonFrame

variable {g : Bilin V} {K : DisKinematics V} (B : PhotonFrame g K)

/-- Target mass in the rest frame. -/
def mass : ℝ := B.basis.repr K.p 0

/-- Photon energy in the target rest frame. -/
def energy : ℝ := B.basis.repr K.q 0

/-- Photon three-momentum magnitude in the target rest frame. -/
def momentum : ℝ := B.basis.repr K.q 3

/-- Incident lepton energy in the target rest frame. -/
def beamEnergy : ℝ := B.basis.repr K.k 0

/-- Signed incident lepton momentum along the first spatial axis. -/
def beamTransverseMomentum : ℝ := B.basis.repr K.k 1

/-- Signed incident lepton momentum along the photon axis. -/
def beamLongitudinalMomentum : ℝ := B.basis.repr K.k 3

local notation "M" => B.mass
local notation "ν" => B.energy
local notation "κ" => B.momentum
local notation "Q" => Real.sqrt (K.Q2 g)
local notation "Eₖ" => B.beamEnergy
local notation "aₖ" => B.beamTransverseMomentum
local notation "bₖ" => B.beamLongitudinalMomentum

lemma mass_def : M = B.basis.repr K.p 0 := (rfl)
lemma energy_def : ν = B.basis.repr K.q 0 := (rfl)
lemma momentum_def : κ = B.basis.repr K.q 3 := (rfl)
lemma beamEnergy_def : B.beamEnergy = B.basis.repr K.k 0 := (rfl)
lemma beamTransverseMomentum_def : B.beamTransverseMomentum = B.basis.repr K.k 1 := (rfl)
lemma beamLongitudinalMomentum_def : B.beamLongitudinalMomentum = B.basis.repr K.k 3 := (rfl)

include B in
/-- The diagonal Gram matrix makes the metric symmetric. -/
lemma isSymm : g.IsSymm := (LinearMap.BilinForm.isSymm_iff_basis B.basis).2 fun i j => by
  by_cases h : i = j
  · subst j; rfl
  · simp [B.gram, h, Ne.symm h]

/-- The Minkowski pairing in the ordered orthonormal photon-frame coordinates. -/
lemma apply_eq_repr (v w : V) :
    g v w = B.basis.repr v 0 * B.basis.repr w 0 - B.basis.repr v 1 * B.basis.repr w 1 -
      B.basis.repr v 2 * B.basis.repr w 2 - B.basis.repr v 3 * B.basis.repr w 3 := by
  rw [← LinearMap.sum_repr_mul_repr_mul B.basis B.basis]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp (disch := simp) only [Finsupp.sum_fintype, Fin.sum_univ_four]
  norm_num [B.gram]
  ring

lemma p_eq : K.p = M • B.basis 0 := B.p_rest
lemma q_eq : K.q = ν • B.basis 0 + κ • B.basis 3 := B.q_axis

/-- The incident lepton in a frame aligned with the scattering plane. -/
lemma k_eq_of_repr_two_eq_zero (hplane : B.basis.repr K.k 2 = 0) :
    K.k = B.beamEnergy • B.basis 0 + B.beamTransverseMomentum • B.basis 1 +
      B.beamLongitudinalMomentum • B.basis 3 := by
  simpa only [Fin.sum_univ_four, hplane, zero_smul, add_zero, beamEnergy_def,
    beamTransverseMomentum_def, beamLongitudinalMomentum_def] using (B.basis.sum_repr K.k).symm

section BeamCoordinates

variable {E a b : ℝ} (hk : K.k = E • B.basis 0 + a • B.basis 1 + b • B.basis 3)

include hk in
lemma beamEnergy_eq_of_k_eq : B.beamEnergy = E := by
  rw [B.beamEnergy_def, hk]
  norm_num [Basis.repr_self_apply]

include hk in
lemma beamTransverseMomentum_eq_of_k_eq : B.beamTransverseMomentum = a := by
  rw [B.beamTransverseMomentum_def, hk]
  norm_num [Basis.repr_self_apply]

include hk in
lemma beamLongitudinalMomentum_eq_of_k_eq : B.beamLongitudinalMomentum = b := by
  rw [B.beamLongitudinalMomentum_def, hk]
  norm_num [Basis.repr_self_apply]

include hk in
lemma repr_two_eq_zero_of_k_eq : B.basis.repr K.k 2 = 0 := by
  rw [hk]
  norm_num [Basis.repr_self_apply]

end BeamCoordinates

lemma mass_pos : 0 < M := B.mass_coord_pos
lemma energy_pos : 0 < ν := B.energy_coord_pos
lemma momentum_pos : 0 < κ := B.momentum_coord_pos

include B in
private lemma Q_ne_zero : Q ≠ 0 := (Real.sqrt_pos.mpr B.virtuality_pos).ne'

/-- The invariant mass is the rest-frame energy of the hadron. -/
lemma M2_eq : K.M2 g = M ^ 2 := by
  rw [DisKinematics.M2_def, B.p_eq]
  norm_num [B.gram]; ring

lemma sqrt_M2_eq : Real.sqrt (K.M2 g) = M := by
  rw [B.M2_eq, Real.sqrt_sq_eq_abs, abs_of_pos B.mass_pos]

/-- Pairing with the rest-frame target momentum extracts the time component. -/
lemma p_dot_eq_mass_mul_repr_zero (v : V) : g K.p v = M * B.basis.repr v 0 := by
  rw [B.apply_eq_repr, B.p_eq]
  norm_num [Basis.repr_self_apply]

lemma p_dot_q : g K.p K.q = M * ν := B.p_dot_eq_mass_mul_repr_zero K.q

include B in
/-- The Bjorken variable is positive in the physical photon frame. -/
lemma xBj_pos : 0 < K.xBj g :=
  DisKinematics.xBj_pos g K B.virtuality_pos
    (by rw [B.p_dot_q]; exact mul_pos B.mass_pos B.energy_pos)

lemma Q2_eq : K.Q2 g = κ ^ 2 - ν ^ 2 := by
  rw [DisKinematics.Q2_def, B.q_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  norm_num [B.gram]; ring

/-- The spacelike photon has energy smaller than its momentum magnitude. -/
lemma energy_lt_momentum : ν < κ := by
  have hQ := B.virtuality_pos
  rw [B.Q2_eq] at hQ
  nlinarith only [hQ, B.energy_pos, B.momentum_pos]

/-- A massless incoming lepton has energy squared equal to its spatial momentum squared. -/
theorem beamEnergy_sq_eq_sum_spatial_sq (hnull : g K.k K.k = 0) :
    Eₖ ^ 2 = aₖ ^ 2 + (B.basis.repr K.k 2) ^ 2 + bₖ ^ 2 := by
  rw [B.apply_eq_repr] at hnull
  rw [B.beamEnergy_def, B.beamTransverseMomentum_def, B.beamLongitudinalMomentum_def]
  linarith

/-- With both leptons massless, the longitudinal beam momentum is fixed by the
energy and virtuality of the photon and the incoming lepton energy. -/
theorem momentum_mul_beamLongitudinalMomentum_eq_energy_mul_beamEnergy_add_Q2_div_two
    (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    κ * bₖ = ν * Eₖ + K.Q2 g / 2 := by
  rw [K.kPrime_eq, Bilin.apply_sub_self g B.isSymm, hnull, q_sq_eq_neg_Q2,
    B.apply_eq_repr, B.q_eq] at hnull'
  norm_num [Basis.repr_self_apply] at hnull'
  rw [B.beamEnergy_def, B.beamLongitudinalMomentum_def]
  linarith

/-- The lepton has positive momentum along the photon axis when both leptons are massless
and the incident lepton has positive energy. -/
theorem beamLongitudinalMomentum_pos (hE : 0 < Eₖ) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) : 0 < bₖ := by
  have ht := B.momentum_mul_beamLongitudinalMomentum_eq_energy_mul_beamEnergy_add_Q2_div_two
    hnull hnull'
  have h := add_pos (mul_pos B.energy_pos hE) (half_pos B.virtuality_pos)
  exact pos_of_mul_pos_right (ht.symm ▸ h) B.momentum_pos.le

/-- The longitudinal momentum component of a massless lepton is at most its nonnegative energy. -/
theorem beamLongitudinalMomentum_le_beamEnergy (hE : 0 ≤ Eₖ)
    (hnull : g K.k K.k = 0) : bₖ ≤ Eₖ := by
  have hs := B.beamEnergy_sq_eq_sum_spatial_sq hnull
  exact le_of_sq_le_sq (by nlinarith only [hs, sq_nonneg aₖ, sq_nonneg (B.basis.repr K.k 2)]) hE

/-- The transverse helicity weight is positive for positive beam energy when the longitudinal
beam momentum is bounded above by that energy. -/
theorem momentum_mul_beamEnergy_sub_energy_mul_beamLongitudinalMomentum_pos
    (hE : 0 < Eₖ) (hbE : bₖ ≤ Eₖ) :
    0 < κ * Eₖ - ν * bₖ := by
  have h₁ := mul_lt_mul_of_pos_right B.energy_lt_momentum hE
  have h₂ := mul_le_mul_of_nonneg_left hbE B.energy_pos.le
  linarith only [h₁, h₂]

lemma gammaSq_eq : K.gammaSq g = K.Q2 g / ν ^ 2 := by
  rw [DisKinematics.gammaSq_eq_M2_mul_Q2_div, B.M2_eq, B.p_dot_q]
  field_simp [B.mass_pos.ne', B.energy_pos.ne']

lemma gamma_eq : K.gamma g = Q / ν := by
  rw [DisKinematics.gamma_def, B.gammaSq_eq, Real.sqrt_div B.virtuality_pos.le,
    Real.sqrt_sq_eq_abs, abs_of_pos B.energy_pos]

include B in
/-- The prefactor `M / (p·q)` of the spin structures, times `Q`, is `γ`. -/
lemma sqrt_M2_div_p_dot_q_mul_sqrt_Q2 : Real.sqrt (K.M2 g) / g K.p K.q * Q = K.gamma g := by
  rw [B.sqrt_M2_eq, B.p_dot_q, B.gamma_eq]
  field_simp [B.mass_pos.ne', B.energy_pos.ne']

/-- The longitudinal photon polarisation, a unit timelike vector orthogonal to `q`. -/
def longitudinalPhoton : V := Q⁻¹ • (κ • B.basis 0 + ν • B.basis 3)

lemma longitudinalPhoton_def : B.longitudinalPhoton =
    Q⁻¹ • (κ • B.basis 0 + ν • B.basis 3) := (rfl)

@[simp] lemma apply_q_longitudinalPhoton_eq_zero : g K.q B.longitudinalPhoton = 0 := by
  rw [B.q_eq, B.longitudinalPhoton_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  norm_num [B.gram, B.Q_ne_zero]; ring

@[simp] lemma apply_longitudinalPhoton_self_eq_one :
    g B.longitudinalPhoton B.longitudinalPhoton = 1 := by
  rw [B.longitudinalPhoton_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  norm_num [B.gram]
  field_simp [B.Q_ne_zero]
  linear_combination -(Real.sq_sqrt B.virtuality_pos.le) - B.Q2_eq

/-- Each transverse frame direction is orthogonal to the photon momentum. -/
lemma apply_q_basis_eq_zero {i : Fin 4} (hi : i ≠ 0) (hi' : i ≠ 3) :
    g K.q (B.basis i) = 0 := by
  rw [B.q_eq]
  simp [B.gram, Ne.symm hi, Ne.symm hi']

/-- Each transverse frame direction is orthogonal to the longitudinal photon polarisation. -/
lemma apply_longitudinalPhoton_basis_eq_zero {i : Fin 4} (hi : i ≠ 0) (hi' : i ≠ 3) :
    g B.longitudinalPhoton (B.basis i) = 0 := by
  rw [B.longitudinalPhoton_def]
  simp [B.gram, Ne.symm hi, Ne.symm hi']

/-- Target polarisation along the photon momentum in the rest frame. -/
def longitudinalTarget : PolarizedKinematics g where
  toDisKinematics := K
  S := B.basis 3
  spin_orthogonal := by rw [B.p_eq]; norm_num [B.gram]
  spin_normalized := by norm_num [B.gram]

/-- Target polarisation along the first transverse direction. -/
def transverseTarget : PolarizedKinematics g where
  toDisKinematics := K
  S := B.basis 1
  spin_orthogonal := by rw [B.p_eq]; norm_num [B.gram]
  spin_normalized := by norm_num [B.gram]

@[simp] lemma longitudinalTarget_toDisKinematics : B.longitudinalTarget.toDisKinematics = K := (rfl)
@[simp] lemma longitudinalTarget_S : B.longitudinalTarget.S = B.basis 3 := (rfl)
@[simp] lemma transverseTarget_toDisKinematics : B.transverseTarget.toDisKinematics = K := (rfl)
@[simp] lemma transverseTarget_S : B.transverseTarget.S = B.basis 1 := (rfl)

/-- The transverse helicity-averaged absorption, in structure-function units. -/
def sigmaT : Bilin V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (applyₗ (B.basis 1) ∘ₗ applyₗ (B.basis 1) +
    applyₗ (B.basis 2) ∘ₗ applyₗ (B.basis 2))

/-- The longitudinal absorption, in the same units as `sigmaT`. -/
def sigmaL : Bilin V →ₗ[ℝ] ℝ := applyₗ B.longitudinalPhoton ∘ₗ applyₗ B.longitudinalPhoton

/-- Half the transverse helicity difference, using the real alternating part of the tensor. -/
def sigmaTTPrime : Bilin V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (applyₗ (B.basis 2) ∘ₗ applyₗ (B.basis 1) -
    applyₗ (B.basis 1) ∘ₗ applyₗ (B.basis 2))

/-- Longitudinal-transverse interference in the orientation of the frame. -/
def sigmaLTPrime : Bilin V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (applyₗ (B.basis 2) ∘ₗ applyₗ B.longitudinalPhoton -
    applyₗ B.longitudinalPhoton ∘ₗ applyₗ (B.basis 2))

@[simp] lemma sigmaT_apply (W : Bilin V) :
    B.sigmaT W = (W (B.basis 1) (B.basis 1) + W (B.basis 2) (B.basis 2)) / 2 := by
  simp [sigmaT, div_eq_inv_mul, mul_add]

@[simp] lemma sigmaL_apply (W : Bilin V) :
    B.sigmaL W = W B.longitudinalPhoton B.longitudinalPhoton := by
  simp [sigmaL]

@[simp] lemma sigmaTTPrime_apply (W : Bilin V) : B.sigmaTTPrime W =
    (W (B.basis 1) (B.basis 2) - W (B.basis 2) (B.basis 1)) / 2 := by
  simp [sigmaTTPrime, div_eq_inv_mul]

@[simp] lemma sigmaLTPrime_apply (W : Bilin V) : B.sigmaLTPrime W =
    (W B.longitudinalPhoton (B.basis 2) - W (B.basis 2) B.longitudinalPhoton) / 2 := by
  simp [sigmaLTPrime, div_eq_inv_mul]

/-- The transverse absorption vanishes on alternating tensors. -/
lemma sigmaT_eq_zero_of_isAlt {A : Bilin V} (hA : A.IsAlt) : B.sigmaT A = 0 := by
  simp [hA.self_eq_zero]

/-- The longitudinal absorption vanishes on alternating tensors. -/
lemma sigmaL_eq_zero_of_isAlt {A : Bilin V} (hA : A.IsAlt) : B.sigmaL A = 0 := by
  simp [hA.self_eq_zero]

/-- The transverse helicity difference vanishes on symmetric tensors. -/
lemma sigmaTTPrime_eq_zero_of_isSymm {W : Bilin V} (hW : W.IsSymm) : B.sigmaTTPrime W = 0 := by
  simp [hW.eq (B.basis 1) (B.basis 2)]

/-- The longitudinal-transverse interference vanishes on symmetric tensors. -/
lemma sigmaLTPrime_eq_zero_of_isSymm {W : Bilin V} (hW : W.IsSymm) : B.sigmaLTPrime W = 0 := by
  simp [hW.eq B.longitudinalPhoton (B.basis 2)]

lemma sigmaTTPrime_eq_of_isAlt {A : Bilin V} (hA : A.IsAlt) :
    B.sigmaTTPrime A = A (B.basis 1) (B.basis 2) := by
  rw [sigmaTTPrime_apply, ← hA.neg_eq (B.basis 1) (B.basis 2)]
  ring

lemma sigmaLTPrime_eq_of_isAlt {A : Bilin V} (hA : A.IsAlt) :
    B.sigmaLTPrime A = A B.longitudinalPhoton (B.basis 2) := by
  rw [sigmaLTPrime_apply, ← hA.neg_eq B.longitudinalPhoton (B.basis 2)]
  ring

/-- For an unpolarised tensor the transverse absorption measures `F₁`. -/
theorem sigmaT_eq_F1 {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) : B.sigmaT W = F1 := by
  have h (i : Fin 4) (hi : i ≠ 0) (hi' : i ≠ 3) : W (B.basis i) (B.basis i) = F1 := by
    have hq := B.apply_q_basis_eq_zero hi hi'
    have hp : g (pTransverse g K) (B.basis i) = 0 := by
      rw [pTransverse_pairing, hq, B.p_eq]
      simp [B.gram, Ne.symm hi]
    have he : g (B.basis i) (B.basis i) ≠ 0 := by simp [B.gram, hi]
    simpa [projectedF1_apply, B.gram, hi] using hW.projectedF1_eq hq hp he
  rw [sigmaT_apply, h 1 (by decide) (by decide), h 2 (by decide) (by decide)]
  ring

/-- Adding an alternating tensor does not change the transverse absorption. -/
lemma sigmaT_add_of_isAlt (W : Bilin V) {A : Bilin V} (hA : A.IsAlt) :
    B.sigmaT (W + A) = B.sigmaT W := by
  rw [map_add, B.sigmaT_eq_zero_of_isAlt hA, add_zero]

/-- Adding an alternating spin-dependent tensor preserves the transverse absorption `F₁`. -/
lemma sigmaT_add_eq_F1 {W A : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hA : A.IsAlt) : B.sigmaT (W + A) = F1 := by
  rw [B.sigmaT_add_of_isAlt W hA, B.sigmaT_eq_F1 hW]

/-- Adding an alternating spin-dependent tensor to a decomposed tensor with `F₁ ≠ 0` gives a
nonzero transverse absorption, so the asymmetries `A1` and `A2` of the sum are defined. -/
lemma sigmaT_add_ne_zero {W A : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (hA : A.IsAlt) :
    B.sigmaT (W + A) ≠ 0 := by
  rwa [B.sigmaT_add_eq_F1 hW hA]

/-- The longitudinal photon vector is the normalized transverse target momentum. -/
lemma pTransverse_eq : pTransverse g K = (M * κ / Q) • B.longitudinalPhoton := by
  have hQ : Q ^ 2 = K.Q2 g := Real.sq_sqrt B.virtuality_pos.le
  have hqq : g K.q K.q = -Q ^ 2 := by rw [q_sq_eq_neg_Q2 g K, hQ]
  rw [pTransverse_eq_sub_smul, hqq, B.p_dot_q, B.p_eq, B.q_eq, B.longitudinalPhoton_def]
  match_scalars <;> field_simp [B.Q_ne_zero]
  linear_combination M * (hQ.trans B.Q2_eq)

/-- The longitudinal absorption agrees with the existing longitudinal structure-function
projection, with its factor `2 x` removed. -/
theorem two_xBj_mul_sigmaL (W : Bilin V) :
    2 * K.xBj g * B.sigmaL W = projectedFL g K W := by
  rw [projectedFL_apply, B.pTransverse_eq, sigmaL_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, B.apply_longitudinalPhoton_self_eq_one,
    mul_one]
  field_simp [B.mass_pos.ne', B.momentum_pos.ne', B.Q_ne_zero]

/-- The transverse helicity difference for target spin parallel to the photon momentum
is `g₁ − γ² g₂`. -/
theorem sigmaTTPrime_fromG1G2 (g₁ g₂ : ℝ) :
    B.sigmaTTPrime (fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂) =
      g₁ - K.gammaSq g * g₂ := by
  rw [B.sigmaTTPrime_eq_of_isAlt (isAlt_fromG1G2 _ _ _ _), fromG1G2_apply,
    spinStructureTwo_eq_smul_sub_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    spinStructureOne_apply, AlternatingMap.bilinMap_apply, B.longitudinalTarget_S,
    B.longitudinalTarget_toDisKinematics]
  rw [B.sqrt_M2_eq, B.p_dot_q, B.gammaSq_eq]
  have h₁ : B.basis.det ![B.basis 1, B.basis 2, K.q, B.basis 3] = ν := by
    rw [B.q_eq, Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
  have h₂ : B.basis.det ![B.basis 1, B.basis 2, K.q, K.p] = -(κ * M) := by
    rw [B.q_eq, B.p_eq, Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
    ring
  have h₃ : g (B.basis 3) K.q = -κ := by rw [B.q_eq]; simp [B.gram]
  rw [h₁, h₂, h₃, B.Q2_eq]
  field_simp [B.mass_pos.ne', B.energy_pos.ne']
  ring

/-- The frame orientation on `(ε_L, e₂, q, e₁)` is the photon virtuality `Q`. -/
lemma det_longitudinalPhoton_basis_two_q_basis_one :
    B.basis.det ![B.longitudinalPhoton, B.basis 2, K.q, B.basis 1] = Q := by
  rw [B.longitudinalPhoton_def, B.q_eq, Basis.det_apply, Matrix.det_fin_four]
  simp [Basis.toMatrix_apply]
  field_simp [B.Q_ne_zero]
  linear_combination -(Real.sq_sqrt B.virtuality_pos.le) - B.Q2_eq

/-- The determinant vanishes if, besides the longitudinal photon and transfer,
a third argument lies in the time and photon-momentum plane. -/
lemma det_longitudinalPhoton_q_eq_zero_of_mem_span (v : V) {w : V}
    (hw : w ∈ Submodule.span ℝ ({B.basis 0, B.basis 3} : Set V)) :
    B.basis.det ![B.longitudinalPhoton, v, K.q, w] = 0 := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp hw
  rw [B.longitudinalPhoton_def, B.q_eq, Basis.det_apply, Matrix.det_fin_four]
  simp [Basis.toMatrix_apply]

/-- Longitudinal-transverse interference for target spin transverse to the photon momentum
is `γ (g₁ + g₂)`. -/
theorem sigmaLTPrime_fromG1G2 (g₁ g₂ : ℝ) :
    B.sigmaLTPrime (fromG1G2 B.basis.det B.transverseTarget g₁ g₂) =
      K.gamma g * (g₁ + g₂) := by
  have hS : g B.transverseTarget.S B.transverseTarget.q = 0 := by
    simp only [B.transverseTarget_S, B.transverseTarget_toDisKinematics]
    rw [B.q_eq]
    simp [B.gram]
  rw [B.sigmaLTPrime_eq_of_isAlt (isAlt_fromG1G2 _ _ _ _), fromG1G2_apply,
    spinStructureTwo_eq_smul_spinStructureOne_of_S_q_eq_zero _ _ hS, spinStructureOne_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, spinStructureOne_apply,
    B.transverseTarget_S, B.transverseTarget_toDisKinematics]
  rw [B.det_longitudinalPhoton_basis_two_q_basis_one, ← B.sqrt_M2_div_p_dot_q_mul_sqrt_Q2,
    B.p_dot_q]
  field_simp [B.mass_pos.ne', B.energy_pos.ne']

/-- The frame orientation on `(e₁, ε_L, q, e₂)` is the photon virtuality `Q`: the arguments
are an even permutation of those of `det_longitudinalPhoton_basis_two_q_basis_one`. -/
lemma det_basis_one_longitudinalPhoton_q_basis_two :
    B.basis.det ![B.basis 1, B.longitudinalPhoton, K.q, B.basis 2] = Q := by
  -- `![e₁, ε_L, q, e₂]` is `![ε_L, e₂, q, e₁]` reindexed by the 3-cycle `(0 1)(0 3)`.
  have hσ : ![B.basis 1, B.longitudinalPhoton, K.q, B.basis 2] =
      ![B.longitudinalPhoton, B.basis 2, K.q, B.basis 1] ∘
        (Equiv.swap 0 1 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hσ, AlternatingMap.map_perm, B.det_longitudinalPhoton_basis_two_q_basis_one]
  simp [Equiv.Perm.sign_mul]

/-- At spin `e₃` along the photon, the spin-linear decomposed tensor `fromG1G2LinearMap` is the
tensor `fromG1G2` of the longitudinal target `PhotonFrame.longitudinalTarget`. -/
theorem fromG1G2LinearMap_basis_three (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 3) =
      fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂ := by
  have h := fromG1G2LinearMap_apply_S B.basis.det B.longitudinalTarget g₁ g₂
  rwa [B.longitudinalTarget_toDisKinematics, B.longitudinalTarget_S] at h

/-- At spin `e₁` transverse to the photon, the spin-linear decomposed tensor
`fromG1G2LinearMap` is the tensor `fromG1G2` of the transverse target
`PhotonFrame.transverseTarget`. -/
theorem fromG1G2LinearMap_basis_one (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1) =
      fromG1G2 B.basis.det B.transverseTarget g₁ g₂ := by
  have h := fromG1G2LinearMap_apply_S B.basis.det B.transverseTarget g₁ g₂
  rwa [B.transverseTarget_toDisKinematics, B.transverseTarget_S] at h

/-- For the spin-linear decomposed tensor `fromG1G2LinearMap`, the transverse helicity
difference at spin `e₃` along the photon is `g₁ − γ² g₂`. -/
theorem sigmaTTPrime_fromG1G2LinearMap (g₁ g₂ : ℝ) :
    B.sigmaTTPrime (fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 3)) =
      g₁ - K.gammaSq g * g₂ := by
  rw [B.fromG1G2LinearMap_basis_three, B.sigmaTTPrime_fromG1G2]

/-- For the spin-linear decomposed tensor `fromG1G2LinearMap`, the longitudinal-transverse
interference at spin `e₁` transverse to the photon is `γ (g₁ + g₂)`. -/
theorem sigmaLTPrime_fromG1G2LinearMap (g₁ g₂ : ℝ) :
    B.sigmaLTPrime (fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1)) =
      K.gamma g * (g₁ + g₂) := by
  rw [B.fromG1G2LinearMap_basis_one, B.sigmaLTPrime_fromG1G2]

/-- Transverse target spin along the first spatial axis gives zero transverse
helicity difference. -/
theorem sigmaTTPrime_fromG1G2LinearMap_basis_one (g₁ g₂ : ℝ) :
    B.sigmaTTPrime (fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1)) = 0 := by
  have hq : g (B.basis 1) K.q = 0 := by
    rw [B.isSymm.eq]
    exact B.apply_q_basis_eq_zero (by decide) (by decide)
  rw [B.sigmaTTPrime_eq_of_isAlt (isAlt_fromG1G2LinearMap _ _ _ _ _ _),
    fromG1G2LinearMap_apply_of_apply_q_eq_zero _ _ _ _ _ hq]
  simp only [LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply]
  have hdet : B.basis.det ![B.basis 1, B.basis 2, K.q, B.basis 1] = 0 :=
    B.basis.det.map_eq_zero_of_eq _ (i := 0) (j := 3) (by simp) (by decide)
  rw [hdet, mul_zero]

/-- Target spin along the photon axis gives zero longitudinal-transverse interference. -/
theorem sigmaLTPrime_fromG1G2LinearMap_basis_three (g₁ g₂ : ℝ) :
    B.sigmaLTPrime (fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 3)) = 0 := by
  rw [B.sigmaLTPrime_eq_of_isAlt (isAlt_fromG1G2LinearMap _ _ _ _ _ _),
    fromG1G2LinearMap_apply, spinStructureTwoLinearMap_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    spinStructureOneLinearMap_apply, AlternatingMap.bilinMap_apply]
  have hspin (x y : ℝ) :
      B.basis.det ![B.longitudinalPhoton, B.basis 2, K.q, x • B.basis 3 - y • K.p] = 0 := by
    apply B.det_longitudinalPhoton_q_eq_zero_of_mem_span
    rw [B.p_eq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have h3 : B.basis.det ![B.longitudinalPhoton, B.basis 2, K.q, B.basis 3] = 0 := by
    exact B.det_longitudinalPhoton_q_eq_zero_of_mem_span (B.basis 2)
      (Submodule.subset_span (by simp))
  rw [h3, hspin]
  ring

/-- For the spin-linear decomposed tensor `fromG1G2LinearMap` at spin `e₁`, the `(e₂, ε_L)`
entry is `-γ (g₁ + g₂)`: by antisymmetry it is minus the interference
`sigmaLTPrime_fromG1G2LinearMap`. -/
theorem fromG1G2LinearMap_basis_one_basis_two_longitudinalPhoton (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1) (B.basis 2) B.longitudinalPhoton =
      -(K.gamma g * (g₁ + g₂)) := by
  have hA := isAlt_fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1)
  rw [← B.sigmaLTPrime_fromG1G2LinearMap, B.sigmaLTPrime_eq_of_isAlt hA, hA.neg_eq]

/-- For the spin-linear decomposed tensor `fromG1G2LinearMap` at spin `e₂`, the `(e₁, ε_L)`
entry is `γ (g₁ + g₂)`, the transverse-spin partner of `sigmaLTPrime_fromG1G2LinearMap`. -/
theorem fromG1G2LinearMap_basis_two_basis_one_longitudinalPhoton (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 2) (B.basis 1) B.longitudinalPhoton =
      K.gamma g * (g₁ + g₂) := by
  have hq : g (B.basis 2) K.q = 0 := by
    rw [B.isSymm.eq]; exact B.apply_q_basis_eq_zero (by decide) (by decide)
  rw [fromG1G2LinearMap_apply_of_apply_q_eq_zero _ _ _ _ _ hq]
  simp only [LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply]
  rw [B.det_basis_one_longitudinalPhoton_q_basis_two, ← B.sqrt_M2_div_p_dot_q_mul_sqrt_Q2]
  ring

/-- The virtual-photon transverse asymmetry, using the tensor with longitudinal target spin.
The physical ratio requires nonzero transverse absorption. -/
def A1 (W : Bilin V) (_hT : B.sigmaT W ≠ 0) : ℝ := B.sigmaTTPrime W / B.sigmaT W

/-- The virtual-photon longitudinal-transverse asymmetry, using the tensor with transverse spin.
The physical ratio requires nonzero transverse absorption. -/
def A2 (W : Bilin V) (_hT : B.sigmaT W ≠ 0) : ℝ := B.sigmaLTPrime W / B.sigmaT W

lemma A1_def (W : Bilin V) (hT : B.sigmaT W ≠ 0) :
    B.A1 W hT = B.sigmaTTPrime W / B.sigmaT W := (rfl)
lemma A2_def (W : Bilin V) (hT : B.sigmaT W ≠ 0) :
    B.A2 W hT = B.sigmaLTPrime W / B.sigmaT W := (rfl)

/-- For a symmetric `W` and an alternating `A`, the asymmetry `A₁` of `W + A` is the transverse
helicity difference of `A` over the transverse absorption of `W`. -/
lemma A1_add_eq {W A : Bilin V} (hW : W.IsSymm) (hA : A.IsAlt) (hT : B.sigmaT (W + A) ≠ 0) :
    B.A1 (W + A) hT = B.sigmaTTPrime A / B.sigmaT W := by
  rw [A1_def, B.sigmaT_add_of_isAlt W hA, map_add, B.sigmaTTPrime_eq_zero_of_isSymm hW, zero_add]

/-- For a symmetric `W` and an alternating `A`, the asymmetry `A₂` of `W + A` is the
longitudinal-transverse interference of `A` over the transverse absorption of `W`. -/
lemma A2_add_eq {W A : Bilin V} (hW : W.IsSymm) (hA : A.IsAlt) (hT : B.sigmaT (W + A) ≠ 0) :
    B.A2 (W + A) hT = B.sigmaLTPrime A / B.sigmaT W := by
  rw [A2_def, B.sigmaT_add_of_isAlt W hA, map_add, B.sigmaLTPrime_eq_zero_of_isSymm hW, zero_add]

/-- The longitudinal-target asymmetry in terms of the two structure-function values. -/
theorem A1_eq {W : Bilin V} {F1 F2c : ℝ} (hW : IsF1F2Decomposition g K W F1 F2c)
    (hF : F1 ≠ 0) (g₁ g₂ : ℝ) :
    B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
        (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _)) =
      (g₁ - K.gammaSq g * g₂) / F1 := by
  rw [B.A1_add_eq (hW.isSymm B.isSymm) (isAlt_fromG1G2 _ _ _ _), B.sigmaT_eq_F1 hW,
    B.sigmaTTPrime_fromG1G2]

/-- The transverse-target asymmetry in terms of the two structure-function values. -/
theorem A2_eq {W : Bilin V} {F1 F2c : ℝ} (hW : IsF1F2Decomposition g K W F1 F2c)
    (hF : F1 ≠ 0) (g₁ g₂ : ℝ) :
    B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
        (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _)) =
      K.gamma g * (g₁ + g₂) / F1 := by
  rw [B.A2_add_eq (hW.isSymm B.isSymm) (isAlt_fromG1G2 _ _ _ _), B.sigmaT_eq_F1 hW,
    B.sigmaLTPrime_fromG1G2]

include B in
/-- The photon-aligned physical frame has nonzero `γ`, so the transverse-target
asymmetry can be inverted. -/
lemma gamma_pos : 0 < K.gamma g := by
  refine DisKinematics.gamma_pos g K ?_ ?_ B.virtuality_pos
  · rw [B.M2_eq]
    exact pow_pos B.mass_pos 2
  · exact B.xBj_pos.ne'

include B in
/-- The kinematic factor `γ` squares to `γ²` in the physical photon frame. -/
lemma gamma_sq : K.gamma g ^ 2 = K.gammaSq g :=
  DisKinematics.gamma_sq g K
    (DisKinematics.gammaSq_nonneg g K (by rw [B.M2_eq]; positivity) B.virtuality_pos.le)

/-- Both structure-function values are recovered from the two photon asymmetries and the
unpolarised transverse absorption. The denominator `1 + γ²` is positive and the frame
supplies the nonzero `γ` needed to recover `g₂`. -/
theorem g1_eq_and_g2_eq_of_asymmetries {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (g₁ g₂ : ℝ) :
    let a₁ := B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    let a₂ := B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    g₁ = F1 * (a₁ + K.gamma g * a₂) / (1 + K.gammaSq g) ∧
      g₂ = F1 * (a₂ / K.gamma g - a₁) / (1 + K.gammaSq g) := by
  dsimp only
  rw [B.A1_eq hW hF, B.A2_eq hW hF, ← B.gamma_sq]
  exact g1_eq_and_g2_eq_of_asymmetry_relations hF B.gamma_pos.ne' rfl rfl

end PhotonFrame

section Example

open Kinematics.Witness (gFour eventFour)

/-- The photon frame of `eventFour`: a massive target at rest and a backward-scattered massless
lepton, with `Q² = 16`, `p·q = 12` and Bjorken `x = 2/3`. -/
private def photonFrame : PhotonFrame gFour eventFour where
  basis := Pi.basisFun ℝ (Fin 4)
  gram := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Pi.basisFun_apply, Pi.single_apply]
  p_rest := by ext i; fin_cases i <;> norm_num [Pi.basisFun_apply, Pi.single_apply]
  q_axis := by ext i; fin_cases i <;> norm_num [Pi.basisFun_apply, Pi.single_apply]
  mass_coord_pos := by norm_num
  energy_coord_pos := by norm_num
  momentum_coord_pos := by norm_num
  virtuality_pos := by norm_num

example :
    photonFrame.A1 (fromF1F2 gFour eventFour 2 1 +
      fromG1G2 photonFrame.basis.det photonFrame.longitudinalTarget (1 / 2) (1 / 4))
      (photonFrame.sigmaT_add_ne_zero (fromF1F2_isDecomposition _ _ _ _) (by norm_num)
        (isAlt_fromG1G2 _ _ _ _)) = 1 / 36 ∧
    photonFrame.A2 (fromF1F2 gFour eventFour 2 1 +
      fromG1G2 photonFrame.basis.det photonFrame.transverseTarget (1 / 2) (1 / 4))
      (photonFrame.sigmaT_add_ne_zero (fromF1F2_isDecomposition _ _ _ _) (by norm_num)
        (isAlt_fromG1G2 _ _ _ _)) = 1 / 2 := by
  rw [photonFrame.A1_eq (fromF1F2_isDecomposition _ _ _ _) (by norm_num),
    photonFrame.A2_eq (fromF1F2_isDecomposition _ _ _ _) (by norm_num),
    photonFrame.gammaSq_eq, photonFrame.gamma_eq]
  norm_num [PhotonFrame.energy, photonFrame]

end Example

end EpsilonEridani.QFT.Scattering.DIS.Polarized
