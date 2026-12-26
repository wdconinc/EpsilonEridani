/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.CrossSection
public import EpsilonEridani.QFT.Scattering.Diffractive.TIntegration

/-!
# Momentum-transfer integrated diffractive structure functions

At fixed inclusive momenta and `ξ` (and hence fixed `β`), a diffractive measurement integrates
its four-fold structure functions over a specified momentum-transfer interval. The density of
final-state configurations and their target-side masses may vary with `t`. The dissociation
bound is held fixed across the interval. As with `hadronicTensorD4`, the correspondence of the
supplied densities with the kinematics is implicit in the data.

`F1D3`, `F2D3` and `FLD3` integrate the projections of the dissociation-bounded tensor.
When the tensor components are integrable, `hadronicTensorD3` integrates that tensor itself.
Projecting the integrated tensor gives the same structure functions as integrating the
projections. In particular the longitudinal relation, with its exact target-mass term,
survives integration, and the reduced cross section integrates with the same inelasticity
coefficient. The componentwise integration uses `HadronicTensorDensity.tensorOn`, so it works
without a choice of basis or topology on the vector space of momenta.

See H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic
scattering cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2–3.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive

open MeasureTheory Set
open _root_.EpsilonEridani.QFT.Scattering.Diffractive
open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Tensors (HadronicTensorDensity)
open Tensors.Hadronic (Assumptions IsLorentzCovariant SpectatorAssumptions pTransverse
  projectedF1 projectedF2 projectedFL)
open Tensors.Longitudinal (FLExact)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : ℝ → Measure Ω}

/-- The transverse structure function integrated over `[tLo, tHi]` at fixed mass bound. -/
def F1D3 (g : Bilin V) (e : V) (w : ∀ t, HadronicTensorDensity V (ν t))
    (mY : ℝ → Ω → ℝ) (MYmax tLo tHi : ℝ) : ℝ :=
  tIntegrate tLo tHi (fun t => F1D4 g e (w t) (mY t) MYmax)

/-- The second structure function integrated over `[tLo, tHi]` at fixed mass bound. -/
def F2D3 (g : Bilin V) (K : DisKinematics V) (e : V) (w : ∀ t, HadronicTensorDensity V (ν t))
    (mY : ℝ → Ω → ℝ) (MYmax tLo tHi : ℝ) : ℝ :=
  tIntegrate tLo tHi (fun t => F2D4 g K e (w t) (mY t) MYmax)

/-- The longitudinal structure function integrated over `[tLo, tHi]` at fixed mass bound. -/
def FLD3 (g : Bilin V) (K : DisKinematics V) (w : ∀ t, HadronicTensorDensity V (ν t))
    (mY : ℝ → Ω → ℝ) (MYmax tLo tHi : ℝ) : ℝ :=
  tIntegrate tLo tHi (fun t => FLD4 g K (w t) (mY t) MYmax)

variable {g : Bilin V} {K : DisKinematics V} {e : V}
  {w : ∀ t, HadronicTensorDensity V (ν t)} {mY : ℝ → Ω → ℝ} {MYmax tLo tHi : ℝ}

lemma F1D3_def : F1D3 g e w mY MYmax tLo tHi =
    tIntegrate tLo tHi (fun t => F1D4 g e (w t) (mY t) MYmax) := (rfl)

lemma F2D3_def : F2D3 g K e w mY MYmax tLo tHi =
    tIntegrate tLo tHi (fun t => F2D4 g K e (w t) (mY t) MYmax) := (rfl)

lemma FLD3_def : FLD3 g K w mY MYmax tLo tHi =
    tIntegrate tLo tHi (fun t => FLD4 g K (w t) (mY t) MYmax) := (rfl)

@[simp]
theorem F1D3_eq_zero_of_ge (h : tHi ≤ tLo) : F1D3 g e w mY MYmax tLo tHi = 0 := by
  rw [F1D3_def, tIntegrate_eq_zero_of_ge h]

@[simp]
theorem F2D3_eq_zero_of_ge (h : tHi ≤ tLo) : F2D3 g K e w mY MYmax tLo tHi = 0 := by
  rw [F2D3_def, tIntegrate_eq_zero_of_ge h]

@[simp]
theorem FLD3_eq_zero_of_ge (h : tHi ≤ tLo) : FLD3 g K w mY MYmax tLo tHi = 0 := by
  rw [FLD3_def, tIntegrate_eq_zero_of_ge h]

/-- If the `F1D4` profile is integrable and nonnegative on `[a, b]`, then `F1D3` over
`[tLo, tHi]` with `a ≤ tLo` and `tHi ≤ b` is at most `F1D3` over `[a, b]`. -/
@[gcongr]
theorem F1D3_mono_set {a b : ℝ}
    (hi : IntegrableOn (fun t => F1D4 g e (w t) (mY t) MYmax) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ F1D4 g e (w t) (mY t) MYmax)
    (ha : a ≤ tLo) (hb : tHi ≤ b) :
    F1D3 g e w mY MYmax tLo tHi ≤ F1D3 g e w mY MYmax a b := by
  simpa only [F1D3_def] using tIntegrate_mono_set hi hn ha hb

/-- If the `F2D4` profile is integrable and nonnegative on `[a, b]`, then `F2D3` over
`[tLo, tHi]` with `a ≤ tLo` and `tHi ≤ b` is at most `F2D3` over `[a, b]`. -/
@[gcongr]
theorem F2D3_mono_set {a b : ℝ}
    (hi : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) MYmax) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ F2D4 g K e (w t) (mY t) MYmax)
    (ha : a ≤ tLo) (hb : tHi ≤ b) :
    F2D3 g K e w mY MYmax tLo tHi ≤ F2D3 g K e w mY MYmax a b := by
  simpa only [F2D3_def] using tIntegrate_mono_set hi hn ha hb

/-- If the `FLD4` profile is integrable and nonnegative on `[a, b]`, then `FLD3` over
`[tLo, tHi]` with `a ≤ tLo` and `tHi ≤ b` is at most `FLD3` over `[a, b]`. -/
@[gcongr]
theorem FLD3_mono_set {a b : ℝ}
    (hi : IntegrableOn (fun t => FLD4 g K (w t) (mY t) MYmax) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ FLD4 g K (w t) (mY t) MYmax)
    (ha : a ≤ tLo) (hb : tHi ≤ b) :
    FLD3 g K w mY MYmax tLo tHi ≤ FLD3 g K w mY MYmax a b := by
  simpa only [FLD3_def] using tIntegrate_mono_set hi hn ha hb

/-- Adjacent momentum-transfer bins give additive transverse structure functions when the
profile is integrable on the full range. -/
theorem F1D3_eq_add_adjacent {tMid : ℝ} (hLo : tLo ≤ tMid) (hHi : tMid ≤ tHi)
    (hi : IntegrableOn (fun t => F1D4 g e (w t) (mY t) MYmax) (Icc tLo tHi)) :
    F1D3 g e w mY MYmax tLo tHi =
      F1D3 g e w mY MYmax tLo tMid + F1D3 g e w mY MYmax tMid tHi := by
  simpa only [F1D3_def] using tIntegrate_eq_add_adjacent hLo hHi hi

/-- Adjacent momentum-transfer bins give additive second structure functions when the profile
is integrable on the full range. -/
theorem F2D3_eq_add_adjacent {tMid : ℝ} (hLo : tLo ≤ tMid) (hHi : tMid ≤ tHi)
    (hi : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) MYmax) (Icc tLo tHi)) :
    F2D3 g K e w mY MYmax tLo tHi =
      F2D3 g K e w mY MYmax tLo tMid + F2D3 g K e w mY MYmax tMid tHi := by
  simpa only [F2D3_def] using tIntegrate_eq_add_adjacent hLo hHi hi

/-- Adjacent momentum-transfer bins give additive longitudinal structure functions when the
profile is integrable on the full range. -/
theorem FLD3_eq_add_adjacent {tMid : ℝ} (hLo : tLo ≤ tMid) (hHi : tMid ≤ tHi)
    (hi : IntegrableOn (fun t => FLD4 g K (w t) (mY t) MYmax) (Icc tLo tHi)) :
    FLD3 g K w mY MYmax tLo tHi =
      FLD3 g K w mY MYmax tLo tMid + FLD3 g K w mY MYmax tMid tHi := by
  simpa only [FLD3_def] using tIntegrate_eq_add_adjacent hLo hHi hi

/-- Raising the dissociation mass bound adds the integrated mass-band contribution for any
linear projection of the hadronic tensor, provided the two mass-bounded profiles are integrable
and the target-side mass is almost everywhere measurable for almost every `t` in `[tLo, tHi]`. -/
theorem tIntegrate_projected_hadronicTensorD4_eq_add_massBand (L : Bilin V →ₗ[ℝ] ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hmY : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), AEMeasurable (mY t) (ν t))
    (ha : IntegrableOn (fun t => L (hadronicTensorD4 (w t) (mY t) a)) (Icc tLo tHi))
    (hb : IntegrableOn (fun t => L (hadronicTensorD4 (w t) (mY t) b)) (Icc tLo tHi)) :
    tIntegrate tLo tHi (fun t => L (hadronicTensorD4 (w t) (mY t) b)) =
      tIntegrate tLo tHi (fun t => L (hadronicTensorD4 (w t) (mY t) a)) +
      tIntegrate tLo tHi (fun t => L ((w t).tensorOn (mY t ⁻¹' Ioc a b))) := by
  have hband : (fun t => L ((w t).tensorOn (mY t ⁻¹' Ioc a b))) =ᵐ[
      volume.restrict (Icc tLo tHi)]
      (fun t => L (hadronicTensorD4 (w t) (mY t) b) -
        L (hadronicTensorD4 (w t) (mY t) a)) := by
    filter_upwards [hmY] with t ht
    rw [hadronicTensorD4_eq_add (w t) ht hab, map_add, add_sub_cancel_left]
  rw [tIntegrate_congr_ae hband, tIntegrate_sub hb ha, add_comm, sub_add_cancel]

/-- Raising the dissociation mass bound adds the integrated transverse structure function of the
newly accepted mass band when `mY t` is almost everywhere measurable for almost every `t` in
`[tLo, tHi]` and both mass-bounded profiles are integrable there. -/
theorem F1D3_eq_add_massBand {a b : ℝ} (hab : a ≤ b)
    (hmY : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), AEMeasurable (mY t) (ν t))
    (ha : IntegrableOn (fun t => F1D4 g e (w t) (mY t) a) (Icc tLo tHi))
    (hb : IntegrableOn (fun t => F1D4 g e (w t) (mY t) b) (Icc tLo tHi)) :
    F1D3 g e w mY b tLo tHi = F1D3 g e w mY a tLo tHi +
      tIntegrate tLo tHi (fun t => projectedF1 g e ((w t).tensorOn (mY t ⁻¹' Ioc a b))) := by
  simp only [F1D3_def, F1D4_def] at ha hb ⊢
  exact tIntegrate_projected_hadronicTensorD4_eq_add_massBand (projectedF1 g e) hab hmY ha hb

/-- Raising the dissociation mass bound adds the integrated second structure function of the
newly accepted mass band when `mY t` is almost everywhere measurable for almost every `t` in
`[tLo, tHi]` and both mass-bounded profiles are integrable there. -/
theorem F2D3_eq_add_massBand {a b : ℝ} (hab : a ≤ b)
    (hmY : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), AEMeasurable (mY t) (ν t))
    (ha : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) a) (Icc tLo tHi))
    (hb : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) b) (Icc tLo tHi)) :
    F2D3 g K e w mY b tLo tHi = F2D3 g K e w mY a tLo tHi +
      tIntegrate tLo tHi (fun t => projectedF2 g K e ((w t).tensorOn (mY t ⁻¹' Ioc a b))) := by
  simp only [F2D3_def, F2D4_def] at ha hb ⊢
  exact tIntegrate_projected_hadronicTensorD4_eq_add_massBand (projectedF2 g K e) hab hmY ha hb

/-- Raising the dissociation mass bound adds the integrated longitudinal structure function of
the newly accepted mass band when `mY t` is almost everywhere measurable for almost every `t`
in `[tLo, tHi]` and both mass-bounded profiles are integrable there. -/
theorem FLD3_eq_add_massBand {a b : ℝ} (hab : a ≤ b)
    (hmY : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), AEMeasurable (mY t) (ν t))
    (ha : IntegrableOn (fun t => FLD4 g K (w t) (mY t) a) (Icc tLo tHi))
    (hb : IntegrableOn (fun t => FLD4 g K (w t) (mY t) b) (Icc tLo tHi)) :
    FLD3 g K w mY b tLo tHi = FLD3 g K w mY a tLo tHi +
      tIntegrate tLo tHi (fun t => projectedFL g K ((w t).tensorOn (mY t ⁻¹' Ioc a b))) := by
  simp only [FLD3_def, FLD4_def] at ha hb ⊢
  exact tIntegrate_projected_hadronicTensorD4_eq_add_massBand (projectedFL g K) hab hmY ha hb

section Spectator

variable (hW : ∀ᵐ t ∂volume.restrict (Icc tLo tHi),
    IsLorentzCovariant g K (hadronicTensorD4 (w t) (mY t) MYmax))
  (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
  (he : e ≠ 0) {e' : V} (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0)
  (he' : e' ≠ 0)
include hW hS hqe hTe he hqe' hTe' he'

/-- Covariance almost everywhere on the measured interval makes `F₁^{D(3)}` independent
of the admissible spectator. -/
theorem F1D3_eq_of_spectator :
    F1D3 g e' w mY MYmax tLo tHi = F1D3 g e w mY MYmax tLo tHi := by
  simp only [F1D3_def]
  exact tIntegrate_congr_ae (hW.mono fun _ ht => F1D4_eq_of_spectator ht hS hqe hTe he
    hqe' hTe' he')

/-- Covariance almost everywhere on the measured interval makes `F₂^{D(3)}` independent
of the admissible spectator. -/
theorem F2D3_eq_of_spectator :
    F2D3 g K e' w mY MYmax tLo tHi = F2D3 g K e w mY MYmax tLo tHi := by
  simp only [F2D3_def]
  exact tIntegrate_congr_ae (hW.mono fun _ ht => F2D4_eq_of_spectator ht hS hqe hTe he
    hqe' hTe' he')

end Spectator

/-- The hadronic tensor integrated over momentum transfer with a fixed dissociation bound.
The integrability hypothesis is componentwise on the actual integration interval. -/
def hadronicTensorD3 (w : ∀ t, HadronicTensorDensity V (ν t)) (mY : ℝ → Ω → ℝ)
    (MYmax tLo tHi : ℝ) (h : ∀ v u : V, IntegrableOn
      (fun t => hadronicTensorD4 (w t) (mY t) MYmax v u) (Icc tLo tHi)) : Bilin V :=
  (HadronicTensorDensity.mk (fun t => hadronicTensorD4 (w t) (mY t) MYmax) h).tensorOn univ

section Tensor

variable (h : ∀ v u : V, IntegrableOn
  (fun t => hadronicTensorD4 (w t) (mY t) MYmax v u) (Icc tLo tHi))
include h

@[simp]
theorem hadronicTensorD3_apply (v u : V) :
    hadronicTensorD3 w mY MYmax tLo tHi h v u = tIntegrate tLo tHi
      (fun t => hadronicTensorD4 (w t) (mY t) MYmax v u) := by
  rw [hadronicTensorD3, HadronicTensorDensity.tensorOn_univ_apply, tIntegrate_def]

/-- Integrating the dissociation-bounded tensors preserves covariance, current conservation and
symmetry at the fixed inclusive kinematics. -/
theorem assumptions_hadronicTensorD3
    (hW : ∀ᵐ t ∂volume.restrict (Icc tLo tHi),
      Assumptions g K (hadronicTensorD4 (w t) (mY t) MYmax)) :
    Assumptions g K (hadronicTensorD3 w mY MYmax tLo tHi h) := by
  unfold hadronicTensorD3
  apply HadronicTensorDensity.assumptions_tensorOn
  simpa only [Measure.restrict_univ] using hW

/-- The transverse projection commutes with momentum-transfer integration. -/
theorem F1D3_eq_projectedF1 :
    F1D3 g e w mY MYmax tLo tHi = projectedF1 g e (hadronicTensorD3 w mY MYmax tLo tHi h) := by
  simp only [F1D3_def, F1D4_def, Tensors.Hadronic.projectedF1_apply, hadronicTensorD3_apply,
    tIntegrate_div_const]

/-- The physical `F₂` projection commutes with momentum-transfer integration. -/
theorem F2D3_eq_projectedF2 :
    F2D3 g K e w mY MYmax tLo tHi = projectedF2 g K e (hadronicTensorD3 w mY MYmax tLo tHi h) := by
  simp only [F2D3_def, F2D4_def, Tensors.Hadronic.projectedF2_apply,
    Tensors.Hadronic.projectedF2Coeff_apply, Tensors.Hadronic.projectedF1_apply,
    hadronicTensorD3_apply, tIntegrate_const_mul, tIntegrate_div_const]
  rw [tIntegrate_add ((h (pTransverse g K) (pTransverse g K)).div_const _)
    ((h e e).div_const _), tIntegrate_div_const, tIntegrate_div_const]

/-- The longitudinal projection commutes with momentum-transfer integration. -/
theorem FLD3_eq_projectedFL :
    FLD3 g K w mY MYmax tLo tHi = projectedFL g K (hadronicTensorD3 w mY MYmax tLo tHi h) := by
  simp only [FLD3_def, FLD4_def, Tensors.Hadronic.projectedFL_apply, hadronicTensorD3_apply,
    tIntegrate_const_mul]

end Tensor

/-- The exact target-mass longitudinal relation survives integration over momentum transfer when
the `F₁^{D(4)}` and `F₂^{D(4)}` profiles are integrable. -/
theorem FLD3_eq_FLExact
    (h₁ : IntegrableOn (fun t => F1D4 g e (w t) (mY t) MYmax) (Icc tLo tHi))
    (h₂ : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) MYmax) (Icc tLo tHi))
    (hW : ∀ᵐ t ∂volume.restrict (Icc tLo tHi),
      Assumptions g K (hadronicTensorD4 (w t) (mY t) MYmax))
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) {M : ℝ}
    (hM : g K.p K.p = M ^ 2) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) :
    FLD3 g K w mY MYmax tLo tHi = FLExact M (K.xBj g) (K.Q2 g)
      (F1D3 g e w mY MYmax tLo tHi) (F2D3 g K e w mY MYmax tLo tHi) := by
  have hFL : (fun t => FLD4 g K (w t) (mY t) MYmax) =ᵐ[volume.restrict (Icc tLo tHi)]
      (fun t => FLExact M (K.xBj g) (K.Q2 g)
        (F1D4 g e (w t) (mY t) MYmax) (F2D4 g K e (w t) (mY t) MYmax)) :=
    hW.mono fun _ ht => FLD4_eq_FLExact ht hSymm hqq hpq hM hTT hS hqe hTe he
  rw [FLD3_def, tIntegrate_congr_ae hFL]
  simp only [Tensors.Longitudinal.FLExact_def, F1D3_def, F2D3_def]
  rw [tIntegrate_sub (h₂.const_mul _) (h₁.const_mul _), tIntegrate_const_mul, tIntegrate_const_mul]

/-- At fixed inelasticity, momentum-transfer integration commutes with the reduced cross section
of any two integrable structure-function profiles. -/
theorem tIntegrate_reducedCrossSectionD4 (y : ℝ) {f₂ fL : ℝ → ℝ}
    (h₂ : IntegrableOn f₂ (Icc tLo tHi)) (hL : IntegrableOn fL (Icc tLo tHi)) :
    tIntegrate tLo tHi (fun t => reducedCrossSectionD4 y (f₂ t) (fL t)) =
      reducedCrossSectionD4 y (tIntegrate tLo tHi f₂) (tIntegrate tLo tHi fL) := by
  simp only [reducedCrossSectionD4_def]
  rw [tIntegrate_sub h₂ (hL.const_mul _), tIntegrate_const_mul]

/-- At fixed inelasticity, the `t`-integrated reduced cross section is the same linear
combination of the two three-fold structure functions as for the four-fold measurement. -/
theorem tIntegrate_reducedCrossSectionD4_F2D4_FLD4 (y : ℝ)
    (h₂ : IntegrableOn (fun t => F2D4 g K e (w t) (mY t) MYmax) (Icc tLo tHi))
    (hL : IntegrableOn (fun t => FLD4 g K (w t) (mY t) MYmax) (Icc tLo tHi)) :
    tIntegrate tLo tHi (fun t => reducedCrossSectionD4 y
      (F2D4 g K e (w t) (mY t) MYmax) (FLD4 g K (w t) (mY t) MYmax)) =
      reducedCrossSectionD4 y (F2D3 g K e w mY MYmax tLo tHi)
        (FLD3 g K w mY MYmax tLo tHi) := by
  simpa only [F2D3_def, FLD3_def] using tIntegrate_reducedCrossSectionD4 y h₂ hL

end EpsilonEridani.QFT.Scattering.DIS.Diffractive
