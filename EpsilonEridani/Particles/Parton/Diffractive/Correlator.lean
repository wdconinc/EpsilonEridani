/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Basic
public import EpsilonEridani.Particles.Parton.PDF.FinalStateSum
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.LightCone
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.TargetLike
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity

/-!
# Diffractive parton distributions as restricted final-state sums

The quark density of a target of momentum `P` is a sum over hadronic final states `X` of the squared
matrix elements `|⟨X| ψ(0) |P⟩|²` of the good, gauge-dressed quark field, at the fraction `x` of the
light-cone momentum of the target that is missing from `X`
(`EpsilonEridani.Particles.Parton.PDF.FinalStateSum`). A diffractive parton distribution is the same
matrix element with the sum restricted to the final states that contain a specified target-like
system of momentum `P'`.

The restriction is explicit data, a `TargetSelection`: a measurable set `S` of final states and the
momentum `P'` of the system identified in each of them. The system is part of the final state, and
it is target-like (`IsTargetLike`): its momentum is not zero, it is at least as heavy as the target,
and it is no heavier than a stated maximal mass. The target has `0 ≤ P²`. The intended reading is
the target itself, or a system of low mass into which the target dissociated. The states in `S` are
resolved in the fraction `ξ` lost by the target, in `t = (P - P')²` and in the fraction `β = x / ξ`
of the lost momentum carried by the parton. Their squared matrix elements define a measure in
`(β, ξ, t)`, `diffractiveSpectrum`, and its Lebesgue density is `diffractiveDensity`.

* **Support.** The target-like system and the rest of the final state have future causal momenta.
  Hence the parton carries at most the momentum lost by the target, and the target loses at most all
  of its momentum: `x ≤ ξ ≤ 1`. The states with `x > 0` have `0 < β ≤ 1` and `0 < ξ ≤ 1`. For these
  states the mass threshold of the target-like system gives `t ≤ 0`
  (`IsTargetLike.minkowskiProduct_sub_self_nonpos`).
* **Reduction.** If countably many target selections partition the final states, the diffractive
  spectra in the physical region, as measures in `x = ξ β`, add up to the inclusive one on `(0, 1]`.
  If, on these sets, the inclusive spectrum is σ-finite and every diffractive one is absolutely
  continuous, `f(x) = ∑ᵢ ∫ dξ dt Dᵢ(x / ξ, ξ, t) / ξ` for almost every `x`. Each `Dᵢ` has its `P'`.

The densities of squared matrix elements, `diffractiveDensity` and the inclusive `quarkDensity`, are
those of the physical scheme, and they are non-negative. The formula for `f(x)` is about them.
The diffractive parton distributions in another scheme are obtained from `diffractiveDensity` by the
finite renormalisation in `β` that defines the scheme (`PDF.FactorizationScheme`), which is the same
at every `(ξ, t)` and for every target selection. They also vanish outside the physical region
`0 < β ≤ 1`, `0 < ξ ≤ 1`, `t ≤ 0`, but non-negativity is only asserted in the physical scheme.

The change of scheme acts on slices at fixed `(ξ, t)`. These are Lebesgue-null, so a density fixed
almost everywhere does not determine them, and a version is chosen (`DiffractiveDensityVersion`).

As for the inclusive density, the dressed field and the existence of a Lebesgue density are inputs,
and the states with `x < 0` belong to the antiquark distribution.

## Main definitions

* `TargetSelection`: the final states selected by a target-like part of momentum `P'`.
* `diffractiveVariables P n p' p`: the triple `(β, ξ, t)` of a final state of momentum `p` with
  target-like momentum `p'`.
* `diffractiveSpectrum`, `diffractiveDensity`: the diffractive measure in `(β, ξ, t)` and its
  density on the physical region.
* `DiffractiveDensityVersion`: a version of the diffractive densities of a family of amplitudes,
  which are determined by the spectra only almost everywhere.
* `DiffractivePartonDistributions.ofFinalStates`: the family of diffractive parton distributions of
  a flavour- and scale-dependent family of amplitudes, in a given factorisation scheme.

## Main results

* `ae_mul_pos_imp_mem_diffractiveRegion_diffractiveSpectrum`: the support of the quark part of the
  spectrum.
* `DiffractivePartonDistributions.isPartonDensity_slice_ofFinalStates_physical`: in the physical
  scheme the distributions at fixed `(ξ, t)` are parton densities in `β`, for a version of the
  densities that is non-negative there, such as the canonical one `diffractiveDensity`.
* `sum_map_restrict_diffractiveSpectrum`, `ae_hasSum_integral_diffractiveDensity`: the reduction
  to the inclusive distribution, for the measures and for the densities.
* `restrictedQuarkBilocal_inter_preimage_eq_setIntegral`: the restricted light-cone correlator is
  the Fourier transform of the diffractive spectrum, at every set of values of `(ξ, t)`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
* J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
  (1998) 3051; erratum Phys. Rev. D **61** (2000) 019902.
* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive hard
  processes in QCD*, Phys. Lett. B **323** (1994) 201.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Lorentz.Vector Set PDF
open QFT.Scattering.DIS.Diffractive.Kinematics (IsTargetLike)
open scoped ENNReal Function InnerProductSpace

/-! ### Selections of final states -/

variable {P n : Lorentz.Vector}

/-- A selection of the final states that contain an identified target-like system. The final states
are a measure space `(Ω, μ)` with total momenta `p`, the target has momentum `P`, and `maxSqMass` is
the largest invariant mass squared of the target-like system. -/
structure TargetSelection {Ω : Type*} [MeasurableSpace Ω] (P : Lorentz.Vector) (maxSqMass : ℝ)
    (μ : Measure Ω) (p : Ω → Lorentz.Vector) where
  /-- The selected final states. -/
  states : Set Ω
  /-- The momentum of the target-like system identified in a final state. -/
  momentum : Ω → Lorentz.Vector
  /-- The set of selected final states is measurable. -/
  measurableSet_states : MeasurableSet states
  /-- No momentum is recorded for the other final states. -/
  momentum_of_notMem : ∀ ω ∉ states, momentum ω = 0
  /-- The identified system is a target-like part of almost every selected final state. -/
  isTargetLike : ∀ᵐ ω ∂μ, ω ∈ states → IsTargetLike P maxSqMass (momentum ω) (p ω)

/-- Two selections are equal when they select the same final states with the same target-like
systems. -/
@[ext]
theorem TargetSelection.ext {Ω : Type*} [MeasurableSpace Ω] {maxSqMass : ℝ} {μ : Measure Ω}
    {p : Ω → Lorentz.Vector} {T T' : TargetSelection P maxSqMass μ p}
    (hstates : T.states = T'.states)
    (hmomentum : ∀ ω ∈ T.states, T.momentum ω = T'.momentum ω) : T = T' := by
  have h : T.momentum = T'.momentum := by
    ext1 ω
    by_cases hω : ω ∈ T.states
    · exact hmomentum ω hω
    · rw [T.momentum_of_notMem ω hω, T'.momentum_of_notMem ω (hstates ▸ hω)]
  cases T
  cases T'
  simp_all

/-! ### The momentum fractions of a final state -/

/-- The diffractive variables `(β, ξ, t)` of a final state of total momentum `p` that contains a
target-like system of momentum `p'`: `ξ` is the light-cone fraction lost by the target, `β = x / ξ`
the share of the parton in it, and `t = (P - p')²`. -/
def diffractiveVariables (P n p' p : Lorentz.Vector) : ℝ × ℝ × ℝ :=
  (lightConeFractionLost P n p / lightConeFractionLost P n p', lightConeFractionLost P n p',
    ⟪P - p', P - p'⟫ₘ)

theorem diffractiveVariables_def (P n p' p : Lorentz.Vector) :
    diffractiveVariables P n p' p =
      (lightConeFractionLost P n p / lightConeFractionLost P n p', lightConeFractionLost P n p',
        ⟪P - p', P - p'⟫ₘ) := (rfl)

@[simp]
theorem diffractiveVariables_fst (P n p' p : Lorentz.Vector) : (diffractiveVariables P n p' p).1 =
    lightConeFractionLost P n p / lightConeFractionLost P n p' := (rfl)

@[simp]
theorem diffractiveVariables_snd_fst (P n p' p : Lorentz.Vector) :
    (diffractiveVariables P n p' p).2.1 = lightConeFractionLost P n p' := (rfl)

@[simp]
theorem diffractiveVariables_snd_snd (P n p' p : Lorentz.Vector) :
    (diffractiveVariables P n p' p).2.2 = ⟪P - p', P - p'⟫ₘ := (rfl)

/-- The diffractive variables are measurable in the final state when the two missing fractions and
the momentum transfer are. -/
theorem aemeasurable_diffractiveVariables {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p p' : Ω → Lorentz.Vector} (hp : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    (hp' : AEMeasurable (fun ω => lightConeFractionLost P n (p' ω)) μ)
    (ht : AEMeasurable (fun ω => ⟪P - p' ω, P - p' ω⟫ₘ) μ) :
    AEMeasurable (fun ω => diffractiveVariables P n (p' ω) (p ω)) μ := by
  simp only [diffractiveVariables_def]
  exact (hp.div hp').prodMk (hp'.prodMk ht)

open QFT.Scattering.DIS.Kinematics (DisKinematics) in
open QFT.Scattering.DIS.Diffractive.Kinematics (xiLC tMom) in
/-- For a diffractive event and the light-cone direction `n₋` of a light-cone basis, `ξ` and `t` are
the light-cone fraction `xiLC` and the momentum transfer `tMom` of the diffractive kinematics. -/
theorem diffractiveVariables_snd_eq
    (L : LinearMap.BilinForm.LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)
    (K : DisKinematics Lorentz.Vector) (p : Lorentz.Vector) :
    (diffractiveVariables K.p L.nMinus K.pPrime p).2 =
      (xiLC L K, tMom (minkowskiProduct (d := 3)).toBilinForm K) := by
  simp [diffractiveVariables_def, lightConeFractionLost_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.xiLC_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.tMom_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.deltaLost_def, minkowskiProduct_symm _ L.nMinus,
    LinearMap.BilinForm.LightConeBasis.plus_apply]

/-- **The identity `x = ξ β`**, for a target that loses a non-zero fraction. -/
theorem diffractiveVariables_snd_fst_mul_fst {p' : Lorentz.Vector} (p : Lorentz.Vector)
    (h : lightConeFractionLost P n p' ≠ 0) :
    (diffractiveVariables P n p' p).2.1 * (diffractiveVariables P n p' p).1 =
      lightConeFractionLost P n p := by
  rw [diffractiveVariables_fst, diffractiveVariables_snd_fst, mul_div_cancel₀ _ h]

/-- **The support of a diffractive final state.** For a target-like part `p'` of the final state the
variables `(β, ξ, t)` are physical exactly for the final states from which a positive momentum
fraction `x` is missing. -/
theorem diffractiveVariables_mem_diffractiveRegion_iff (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    {maxSqMass : ℝ} {p p' : Lorentz.Vector} (h : IsTargetLike P maxSqMass p' p) :
    diffractiveVariables P n p' p ∈ diffractiveRegion ↔
      lightConeFractionLost P n p ∈ Ioc (0 : ℝ) 1 := by
  have h₁ := lightConeFractionLost_le_one hn hP h.causallyFollows_zero
  have h₂ := lightConeFractionLost_le_of_causallyFollows hn hP h.causallyFollows_total
  rw [diffractiveVariables_def]
  constructor
  · intro hmem
    exact ⟨((div_mem_diffractiveRegion_iff (mem_diffractiveRegion_iff.1 hmem).2.1.1 _).1 hmem).1,
      h₂.trans h₁⟩
  · intro hx
    have hξ := hx.1.trans_le h₂
    exact (div_mem_diffractiveRegion_iff hξ _).2
      ⟨hx.1, h₂, h₁, h.minkowskiProduct_sub_self_nonpos hn hP hξ.le⟩

/-! ### The spectra of the final-state sum -/

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  {maxSqMass : ℝ} {μ : Measure Ω} {p : Ω → Lorentz.Vector} (n) (a : Ω → E)
  (T : TargetSelection P maxSqMass μ p)

/-- The diffractive spectrum: the weight of the final states selected by `T`, each with its
identified target-like system, in the diffractive variables `(β, ξ, t)`. -/
def diffractiveSpectrum : Measure (ℝ × ℝ × ℝ) :=
  ((finalStateMeasure μ a).restrict T.states).map
    fun ω => diffractiveVariables P n (T.momentum ω) (p ω)

theorem diffractiveSpectrum_def : diffractiveSpectrum n a T =
    ((finalStateMeasure μ a).restrict T.states).map
      fun ω => diffractiveVariables P n (T.momentum ω) (p ω) :=
  (rfl)

section Integration

variable {n a T}

/-- The diffractive spectrum of a set is the weight of the selected final states with `(β, ξ, t)` in
the set. -/
theorem diffractiveSpectrum_apply
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states)) {s : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet s) :
    diffractiveSpectrum n a T s =
      ∫⁻ ω in (fun ω => diffractiveVariables P n (T.momentum ω) (p ω)) ⁻¹' s, ‖a ω‖ₑ ^ 2
        ∂μ.restrict T.states := by
  rw [diffractiveSpectrum_def, restrict_finalStateMeasure T.measurableSet_states.nullMeasurableSet,
    map_finalStateMeasure_apply hv hs]

/-- The diffractive spectrum is finite exactly when the squared amplitude summed over the selected
final states is. -/
theorem isFiniteMeasure_diffractiveSpectrum_iff
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states)) :
    IsFiniteMeasure (diffractiveSpectrum n a T) ↔ ∫⁻ ω in T.states, ‖a ω‖ₑ ^ 2 ∂μ < ∞ := by
  rw [diffractiveSpectrum_def, Measure.isFiniteMeasure_map_iff
      (hv.mono_ac (restrict_finalStateMeasure_absolutelyContinuous μ a T.states)),
    restrict_finalStateMeasure T.measurableSet_states.nullMeasurableSet,
    isFiniteMeasure_finalStateMeasure_iff]

/-- A lower integral over the diffractive spectrum as a weighted sum over the selected final
states. -/
theorem lintegral_diffractiveSpectrum
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states)) (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) (μ.restrict T.states))
    {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f (diffractiveSpectrum n a T)) :
    ∫⁻ q, f q ∂diffractiveSpectrum n a T =
      ∫⁻ ω in T.states, ‖a ω‖ₑ ^ 2 * f (diffractiveVariables P n (T.momentum ω) (p ω)) ∂μ := by
  rw [diffractiveSpectrum_def,
    restrict_finalStateMeasure T.measurableSet_states.nullMeasurableSet] at hf ⊢
  exact lintegral_map_finalStateMeasure hv ha hf

/-- An integral over the diffractive spectrum as a weighted sum over the selected final states. -/
theorem integral_diffractiveSpectrum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states)) (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) (μ.restrict T.states))
    {f : ℝ × ℝ × ℝ → F} (hf : AEStronglyMeasurable f (diffractiveSpectrum n a T)) :
    ∫ q, f q ∂diffractiveSpectrum n a T =
      ∫ ω in T.states, ‖a ω‖ ^ 2 • f (diffractiveVariables P n (T.momentum ω) (p ω)) ∂μ := by
  rw [diffractiveSpectrum_def,
    restrict_finalStateMeasure T.measurableSet_states.nullMeasurableSet] at hf ⊢
  exact integral_map_finalStateMeasure hv ha hf

end Integration

/-- The diffractive quark density `D(β, ξ, t)`: the Lebesgue density of the absolutely continuous
part of the diffractive spectrum on the physical region `0 < β ≤ 1`, `0 < ξ ≤ 1`, `t ≤ 0`, extended
by zero, with the value `0` where that density is infinite, and `0` if the restricted spectrum has
no Lebesgue decomposition (a σ-finite one has). It is the density of the whole spectrum on that
region, and the diffractive parton distribution in the physical scheme, when the spectrum is
σ-finite and absolutely continuous there (`withDensity_diffractiveDensity`). -/
def diffractiveDensity (q : ℝ × ℝ × ℝ) : ℝ :=
  (diffractiveSpectrum n a T).realDensityOn volume diffractiveRegion q

theorem diffractiveDensity_def : diffractiveDensity n a T =
    (diffractiveSpectrum n a T).realDensityOn volume diffractiveRegion := (rfl)

@[simp]
theorem diffractiveDensity_of_notMem {q : ℝ × ℝ × ℝ} (hq : q ∉ diffractiveRegion) :
    diffractiveDensity n a T q = 0 :=
  Measure.realDensityOn_of_notMem _ _ hq

/-- The diffractive density is non-negative, as a density of squared amplitudes. -/
theorem diffractiveDensity_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ diffractiveDensity n a T q :=
  Measure.realDensityOn_nonneg _ _ _ q

@[fun_prop]
theorem measurable_diffractiveDensity : Measurable (diffractiveDensity n a T) :=
  Measure.measurable_realDensityOn _ _ measurableSet_diffractiveRegion

/-- In the product with the diffractive density, the absolute value of the Jacobian `1 / ξ` between
`x` and `β` may be dropped, since the density vanishes unless `ξ > 0`. -/
private theorem abs_inv_mul_diffractiveDensity (x : ℝ) (q : ℝ × ℝ) :
    |q.1⁻¹| * diffractiveDensity n a T (x / q.1, q) =
      q.1⁻¹ * diffractiveDensity n a T (x / q.1, q) := by
  by_cases hq : (x / q.1, q) ∈ diffractiveRegion
  · rw [abs_of_pos (inv_pos.2 (mem_diffractiveRegion_iff.1 hq).2.1.1)]
  · simp [diffractiveDensity_of_notMem _ _ _ hq]

theorem inv_mul_diffractiveDensity_nonneg (x : ℝ) (q : ℝ × ℝ) :
    0 ≤ q.1⁻¹ * diffractiveDensity n a T (x / q.1, q) := by
  rw [← abs_inv_mul_diffractiveDensity]
  exact mul_nonneg (abs_nonneg _) (diffractiveDensity_nonneg _ _ _ _)

/-- If the diffractive spectrum is σ-finite and absolutely continuous on the physical region, the
diffractive density is its density there. -/
theorem withDensity_diffractiveDensity
    [SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    volume.withDensity (fun q => ENNReal.ofReal (diffractiveDensity n a T q)) =
      (diffractiveSpectrum n a T).restrict diffractiveRegion :=
  Measure.withDensity_ofReal_realDensityOn measurableSet_diffractiveRegion hac

variable {n a T} in
/-- A non-negative density of the diffractive spectrum on the physical region agrees almost
everywhere there with the diffractive density. -/
theorem diffractiveDensity_ae_eq_indicator {g : ℝ × ℝ × ℝ → ℝ}
    (hg : AEMeasurable g (volume.restrict diffractiveRegion))
    (hg0 : ∀ᵐ q, q ∈ diffractiveRegion → 0 ≤ g q)
    (h : (diffractiveSpectrum n a T).restrict diffractiveRegion =
      (volume.restrict diffractiveRegion).withDensity fun q => ENNReal.ofReal (g q)) :
    diffractiveDensity n a T =ᵐ[volume] diffractiveRegion.indicator g :=
  Measure.realDensityOn_ae_eq_indicator measurableSet_diffractiveRegion hg hg0 h

/-! ### The distributions in a factorisation scheme -/

section Scheme

variable {Flavor : Type}

/-- A version of the diffractive densities of a flavour- and scale-dependent family `A` of
amplitudes. A density is determined by the spectrum only up to Lebesgue-null sets of `(β, ξ, t)`,
while a change of scheme acts on functions of `β` at fixed `(ξ, t)`, and a plus distribution also
involves their values at single points. The version, such as a continuous one, is therefore data. -/
@[ext]
structure DiffractiveDensityVersion (A : Flavor → ℝ → Ω → E) where
  /-- The density `D_f(β, ξ, t)` at the scale `μ²`, with arguments in the order `f μ² (β, ξ, t)`. -/
  val : Flavor → ℝ → ℝ × ℝ × ℝ → ℝ
  /-- It agrees almost everywhere with the density of the diffractive spectrum. -/
  ae_eq : ∀ f μ2, val f μ2 =ᵐ[volume] diffractiveDensity n (A f μ2) T
  /-- It vanishes outside the physical region. -/
  support : ∀ f μ2, ∀ q ∉ diffractiveRegion, val f μ2 q = 0

namespace DiffractiveDensityVersion

variable (A : Flavor → ℝ → Ω → E)

/-- The version `diffractiveDensity`, which is non-negative everywhere. -/
def canonical : DiffractiveDensityVersion n T A where
  val f μ2 := diffractiveDensity n (A f μ2) T
  ae_eq _ _ := .rfl
  support _ _ _ hq := diffractiveDensity_of_notMem _ _ _ hq

@[simp]
theorem val_canonical (f : Flavor) (μ2 : ℝ) :
    (canonical n T A).val f μ2 = diffractiveDensity n (A f μ2) T := (rfl)

variable {n T A} (D : DiffractiveDensityVersion n T A)

/-- If the diffractive spectrum is σ-finite and absolutely continuous on the physical region, every
version is its density there. -/
theorem withDensity_val (f : Flavor) (μ2 : ℝ)
    [SigmaFinite ((diffractiveSpectrum n (A f μ2) T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n (A f μ2) T).restrict diffractiveRegion ≪ volume) :
    volume.withDensity (fun q => ENNReal.ofReal (D.val f μ2 q)) =
      (diffractiveSpectrum n (A f μ2) T).restrict diffractiveRegion := by
  rw [← withDensity_diffractiveDensity n (A f μ2) T hac]
  exact withDensity_congr_ae ((D.ae_eq f μ2).fun_comp ENNReal.ofReal)

/-- The densities at fixed `(ξ, t)`, as a family of functions of the flavour, the fraction `β` and
the scale. -/
def slice (ξ t : ℝ) : Pdf Flavor := fun f β μ2 => D.val f μ2 (β, ξ, t)

@[simp]
theorem slice_apply (ξ t : ℝ) (f : Flavor) (β μ2 : ℝ) :
    D.slice ξ t f β μ2 = D.val f μ2 (β, ξ, t) := (rfl)

/-- The physical scheme is defined for all diffractive densities. -/
theorem slice_mem_domain_physical [Fintype Flavor] [DecidableEq Flavor] (ξ t : ℝ) :
    D.slice ξ t ∈ (FactorizationScheme.physical Flavor).domain :=
  FactorizationScheme.mem_domain_physical_iff.2 fun f _ μ2 hβ =>
    D.support f μ2 _ fun hmem => hβ.not_ge (mem_diffractiveRegion_iff.1 hmem).1.2

end DiffractiveDensityVersion

namespace DiffractivePartonDistributions

variable [Fintype Flavor] {n T} {A : Flavor → ℝ → Ω → E} (D : DiffractiveDensityVersion n T A)
  (Z : FactorizationScheme Flavor) (hZ : ∀ ξ t, D.slice ξ t ∈ Z.domain)

/-- **The diffractive parton distributions of a target** in the factorisation scheme `Z`. The
amplitude `A f μ²` is the matrix element of the field of flavour `f` between the target and the
final states, in the physical scheme at the scale `μ²`, and the sum over final states is restricted
to those selected by `T`. The densities `D` of the squared amplitudes are the distributions in the
physical scheme, and those in the scheme `Z` follow by its finite renormalisation in `β`, at fixed
`(ξ, t)`. The hypothesis `hZ` states that the scheme is defined for these densities. As in
`diffractiveDensity`, a part of the spectrum that is singular with respect to the Lebesgue measure
is not included. -/
def ofFinalStates : DiffractivePartonDistributions Flavor where
  scheme := Z
  val f β μ2 ξ t := Z.transform ⟨D.slice ξ t, hZ ξ t⟩ f β μ2
  support f β μ2 ξ t h := Z.transform_eq_zero (fun g z hz hβz =>
    D.support g μ2 _ fun hmem => h <| by
      -- If `β / z` is physical for some `β ≤ z ≤ 1`, then so is `β`.
      obtain ⟨hβ, hξt⟩ := mem_diffractiveRegion_iff.1 hmem
      exact mem_diffractiveRegion_iff.2
        ⟨⟨(div_pos_iff_of_pos_right hz.1).1 hβ.1, hβz.trans hz.2⟩, hξt⟩) f
  exists_transform_eq ξ t := ⟨⟨D.slice ξ t, hZ ξ t⟩, rfl⟩

@[simp]
theorem scheme_ofFinalStates : (ofFinalStates D Z hZ).scheme = Z := (rfl)

/-- The scheme acts on the parton fraction `β` at fixed `(ξ, t)`. -/
theorem val_ofFinalStates (f : Flavor) (β μ2 ξ t : ℝ) :
    (ofFinalStates D Z hZ).val f β μ2 ξ t = Z.transform ⟨D.slice ξ t, hZ ξ t⟩ f β μ2 := (rfl)

/-- At fixed `(ξ, t)` the scheme acts on the diffractive distributions as on the inclusive ones, and
it does not depend on `(ξ, t)` or on the selection of final states. -/
theorem slice_ofFinalStates (ξ t : ℝ) :
    (ofFinalStates D Z hZ).slice ξ t = Z.transform ⟨D.slice ξ t, hZ ξ t⟩ := by
  ext f β μ2
  rw [slice_apply, val_ofFinalStates]

variable [DecidableEq Flavor]

/-- In the physical scheme the diffractive parton distributions are the densities of the squared
matrix elements. -/
@[simp]
theorem val_ofFinalStates_physical (f : Flavor) (β μ2 ξ t : ℝ) :
    (ofFinalStates D (.physical Flavor) D.slice_mem_domain_physical).val f β μ2 ξ t =
      D.val f μ2 (β, ξ, t) := by
  rw [val_ofFinalStates, FactorizationScheme.transform_physical]
  exact D.slice_apply ξ t f β μ2

/-- **Positivity in the physical scheme.** Where the version `D` of the densities is non-negative at
fixed `(ξ, t)`, the diffractive distributions in the physical scheme are parton densities in `β`.
The canonical version is non-negative everywhere (`diffractiveDensity_nonneg`), any other one only
almost everywhere, so that single slices may fail. No such statement is made in another scheme. -/
theorem isPartonDensity_slice_ofFinalStates_physical {ξ t : ℝ}
    (hD : ∀ f β μ2, 0 ≤ β → β ≤ 1 → 0 ≤ D.val f μ2 (β, ξ, t)) :
    IsPartonDensity
      ((ofFinalStates D (.physical Flavor) D.slice_mem_domain_physical).slice ξ t) :=
  isPartonDensity_slice _ fun f β μ2 h0 h1 => by
    rw [val_ofFinalStates_physical]
    exact hD f β μ2 h0 h1

end DiffractivePartonDistributions

end Scheme

/-! ### Support -/

variable {n a T}

/-- Almost every selected final state, weighted by the squared amplitude, contains the identified
target-like system. -/
private theorem ae_isTargetLike_restrict (a : Ω → E) (T : TargetSelection P maxSqMass μ p) :
    ∀ᵐ ω ∂(finalStateMeasure μ a).restrict T.states,
      IsTargetLike P maxSqMass (T.momentum ω) (p ω) := by
  filter_upwards [ae_restrict_of_ae
    ((finalStateMeasure_absolutelyContinuous μ a).ae_le T.isTargetLike),
    ae_restrict_mem T.measurableSet_states] with ω hω hωS using hω hωS

/-- **Support of the diffractive spectrum.** The part of the spectrum with a positive parton
fraction `x = ξ β` is concentrated on `0 < β ≤ 1`, `0 < ξ ≤ 1`, `t ≤ 0`. The restriction to this
region in `diffractiveDensity` therefore only removes the states with `x ≤ 0`. -/
theorem ae_mul_pos_imp_mem_diffractiveRegion_diffractiveSpectrum (hn : causallyFollows 0 n)
    (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states)) :
    ∀ᵐ q ∂diffractiveSpectrum n a T, 0 < q.2.1 * q.1 → q ∈ diffractiveRegion := by
  have hv' := hv.mono_ac (restrict_finalStateMeasure_absolutelyContinuous μ a T.states)
  rw [diffractiveSpectrum_def, ae_map_iff hv' (by
    simp only [imp_iff_not_or, not_lt]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).union measurableSet_diffractiveRegion)]
  filter_upwards [ae_isTargetLike_restrict a T] with ω hω hpos
  have hξ : lightConeFractionLost P n (T.momentum ω) ≠ 0 := fun h0 => by
    simp [diffractiveVariables_def, h0] at hpos
  rw [diffractiveVariables_snd_fst_mul_fst _ hξ] at hpos
  exact (diffractiveVariables_mem_diffractiveRegion_iff hn hP hω).2
    ⟨hpos, (lightConeFractionLost_le_of_causallyFollows hn hP hω.causallyFollows_total).trans
      (lightConeFractionLost_le_one hn hP hω.causallyFollows_zero)⟩

/-! ### Reduction to the inclusive distribution -/

/-- The part of the diffractive spectrum in the physical region, as a measure in `x = ξ β`, is the
spectrum in the missing fraction `x ∈ (0, 1]` of the final states selected by `T`. -/
theorem map_restrict_diffractiveSpectrum (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω))
      (μ.restrict T.states)) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) =
      (((finalStateMeasure μ a).restrict T.states).map
        fun ω => lightConeFractionLost P n (p ω)).restrict (Ioc 0 1) := by
  have hregion : (fun ω => diffractiveVariables P n (T.momentum ω) (p ω)) ⁻¹' diffractiveRegion
      =ᵐ[(finalStateMeasure μ a).restrict T.states]
        (fun ω => lightConeFractionLost P n (p ω)) ⁻¹' Ioc 0 1 := by
    filter_upwards [ae_isTargetLike_restrict a T] with ω hω
    exact diffractiveVariables_mem_diffractiveRegion_iff hn hP hω
  have hv' := hv.mono_ac (restrict_finalStateMeasure_absolutelyContinuous μ a T.states)
  have hx' := hx.mono_ac (restrict_finalStateMeasure_absolutelyContinuous μ a T.states)
  rw [diffractiveSpectrum_def, Measure.restrict_map_of_aemeasurable hv'
      measurableSet_diffractiveRegion, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      hv'.restrict, Measure.restrict_map_of_aemeasurable hx' measurableSet_Ioc,
    ← Measure.restrict_congr_set hregion]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem₀ (hv'.nullMeasurable measurableSet_diffractiveRegion)] with ω hω
  have hξ := (mem_diffractiveRegion_iff.1 hω).2.1.1
  rw [diffractiveVariables_snd_fst] at hξ
  exact diffractiveVariables_snd_fst_mul_fst _ hξ.ne'

/-- If the diffractive spectrum is σ-finite and absolutely continuous on the physical region, it has
there, as a measure in `x = ξ β`, the density `∫ dξ dt D(x / ξ, ξ, t) / ξ`, where `1 / ξ` converts
the density in `β` into a density in `x`. -/
theorem map_restrict_diffractiveSpectrum_eq_withDensity
    [SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) =
      volume.withDensity fun x => ∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) := by
  have hne : ∀ᵐ q : ℝ × ℝ, q.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  have h := map_mul_withDensity_prod measurable_fst hne
    (measurable_diffractiveDensity n a T).ennreal_ofReal
  rw [← Measure.volume_eq_prod] at h
  rw [← withDensity_diffractiveDensity _ _ _ hac, h]
  simp only [← ENNReal.ofReal_mul (abs_nonneg _), abs_inv_mul_diffractiveDensity]

variable {ι : Type*} {M : ι → ℝ} {T : (i : ι) → TargetSelection P (M i) μ p}

/-- **Reduction to the inclusive spectrum.** Let the target selections `T i` partition the final
states, each with its own identified target-like system. The partition may fail on states of zero
total weight in `finalStateMeasure μ a`, such as states with zero amplitude. Then the diffractive
spectra in the physical region, as measures in `x = ξ β`, add up to the inclusive spectrum on
`(0, 1]`. -/
theorem sum_map_restrict_diffractiveSpectrum [Countable ι] (hn : causallyFollows 0 n)
    (hP : 0 < ⟪P, n⟫ₘ)
    (hdisj : Pairwise (AEDisjoint (finalStateMeasure μ a) on fun i => (T i).states))
    (hcover : ∀ᵐ ω ∂finalStateMeasure μ a, ∃ i, ω ∈ (T i).states)
    (hv : ∀ i, AEMeasurable (fun ω => diffractiveVariables P n ((T i).momentum ω) (p ω))
      (μ.restrict (T i).states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ) :
    Measure.sum (fun i => ((diffractiveSpectrum n a (T i)).restrict
      diffractiveRegion).map fun q => q.2.1 * q.1) =
        (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
  have hac := finalStateMeasure_absolutelyContinuous μ a
  have hsum : Measure.sum (fun i => (finalStateMeasure μ a).restrict (T i).states) =
      finalStateMeasure μ a := by
    rw [← Measure.restrict_iUnion_ae hdisj
      fun i => (T i).measurableSet_states.nullMeasurableSet]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hcover] with ω hω using mem_iUnion.2 hω
  simp_rw [fun i => map_restrict_diffractiveSpectrum (a := a) hn hP (hv i) hx.restrict]
  rw [← Measure.restrict_sum _ measurableSet_Ioc,
    ← Measure.map_sum (hx.mono_ac (hsum.le.absolutelyContinuous.trans hac)), hsum,
    partonSpectrum_def]

/-- **Reduction to the inclusive parton density.** Let countably many target selections `T i`
partition the final states up to states of zero total weight in `finalStateMeasure μ a`, each with
its own identified target-like system. If the inclusive spectrum is σ-finite on `(0, 1]` and the
diffractive spectra are absolutely continuous in the physical region, then the inclusive quark
density is the sum of the diffractive ones at `β = x / ξ`, integrated over `ξ` and `t`:
`f(x) = ∑ᵢ ∫ dξ dt Dᵢ(x / ξ, ξ, t) / ξ` for almost every `x`. The factor `1 / ξ` converts the
density in `β` into a density in `x`. Both sides are densities of squared matrix elements, that is
parton densities in the physical scheme. -/
theorem ae_hasSum_integral_diffractiveDensity [Countable ι] (hn : causallyFollows 0 n)
    (hP : 0 < ⟪P, n⟫ₘ)
    (hdisj : Pairwise (AEDisjoint (finalStateMeasure μ a) on fun i => (T i).states))
    (hcover : ∀ᵐ ω ∂finalStateMeasure μ a, ∃ i, ω ∈ (T i).states)
    (hv : ∀ i, AEMeasurable (fun ω => diffractiveVariables P n ((T i).momentum ω) (p ω))
      (μ.restrict (T i).states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    [SigmaFinite ((partonSpectrum P n μ p a).restrict (Ioc 0 1))]
    (hac : ∀ i, (diffractiveSpectrum n a (T i)).restrict diffractiveRegion ≪ volume) :
    ∀ᵐ x, HasSum (fun i => ∫ q : ℝ × ℝ, q.1⁻¹ * diffractiveDensity n a (T i) (x / q.1, q))
      (quarkDensity P n μ p a x) := by
  let g : ι → ℝ → ℝ≥0∞ := fun i x => ∫⁻ q : ℝ × ℝ,
    ENNReal.ofReal (q.1⁻¹ * diffractiveDensity n a (T i) (x / q.1, q))
  have hg : ∀ i, Measurable (g i) := fun i =>
    Measurable.lintegral_prod_right' (f := fun r : ℝ × ℝ × ℝ => ENNReal.ofReal
      (r.2.1⁻¹ * diffractiveDensity n a (T i) (r.1 / r.2.1, r.2))) (by fun_prop)
  have hsum := sum_map_restrict_diffractiveSpectrum (a := a) hn hP hdisj hcover hv hx
  -- Each diffractive spectrum, as a measure in `x`, has the density `g i`.
  have hmap : ∀ i, ((diffractiveSpectrum n a (T i)).restrict diffractiveRegion).map
      (fun q => q.2.1 * q.1) = volume.withDensity (g i) := fun i => by
    have : SigmaFinite ((diffractiveSpectrum n a (T i)).restrict diffractiveRegion) := by
      refine SigmaFinite.of_map _ (f := fun q => q.2.1 * q.1) (by fun_prop) ?_
      exact Measure.sigmaFinite_of_le ((partonSpectrum P n μ p a).restrict (Ioc 0 1))
        (hsum ▸ Measure.le_sum (fun i => ((diffractiveSpectrum n a (T i)).restrict
          diffractiveRegion).map fun q => q.2.1 * q.1) i)
    exact map_restrict_diffractiveSpectrum_eq_withDensity (hac i)
  simp_rw [hmap] at hsum
  -- `withDensity_tsum` turns the measure into one with a sum `∑' i, g i` in the function space;
  -- rewrite that sum in its pointwise form, in which the densities are compared below.
  have htsum : ∑' i, g i = fun x => ∑' i, g i x := funext fun _ => ENNReal.tsum_apply
  rw [← withDensity_tsum hg, htsum] at hsum
  -- Compare the densities of the two sides.
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (measurable_quarkDensity P n μ p a).ennreal_ofReal.aemeasurable
    (Measurable.tsum hg).aemeasurable).1
    ((withDensity_quarkDensity P n μ p a
      (hsum ▸ withDensity_absolutelyContinuous _ _)).trans hsum.symm)
  filter_upwards [hae] with x hfx
  have hne : ∑' i, g i x ≠ ∞ := hfx ▸ ENNReal.ofReal_ne_top
  have hreal := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne), ← hfx,
    ENNReal.toReal_ofReal (quarkDensity_nonneg P n μ p a x)] at hreal
  refine hreal.congr_fun fun i => ?_
  exact integral_eq_lintegral_of_nonneg_ae
    (.of_forall (inv_mul_diffractiveDensity_nonneg n a (T i) x))
    (Measurable.aestronglyMeasurable (by fun_prop))

/-! ### The operator matrix element -/

/-- **The diffractive spectrum is the spectrum of a light-cone operator matrix element.** For every
measurable set `B` of values of `(ξ, t)`, the light-cone correlator restricted to the final states
selected by `T` with `(ξ, t) ∈ B` is the Fourier transform of the diffractive spectrum over `B`,
with the phase `exp(-i s P·n ξ β)`. The target is assumed to lose a non-zero momentum fraction in
the selected states of non-zero amplitude, since `β` is not defined otherwise. -/
theorem restrictedQuarkBilocal_inter_preimage_eq_setIntegral {C H : Type*} [Fintype C]
    [AddCommGroup H] [Module ℂ H] (ψ : C → Lorentz.Vector → Module.End ℂ H)
    {U : Representation ℂ (Multiplicative Lorentz.Vector) H} (hP : ⟪P, n⟫ₘ ≠ 0)
    (X : (ω : Ω) → MomentumEigenfunctional U (p ω)) (u : MomentumEigenstate U P)
    (hψ : ∀ c b w, ψ c b (U (Multiplicative.ofAdd b) w) = U (Multiplicative.ofAdd b) (ψ c 0 w))
    (T : TargetSelection P maxSqMass μ p)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states))
    (hA : AEMeasurable (fun ω => ‖quarkMatrixElement ψ (X ω).val u.val 0‖ₑ)
      (μ.restrict T.states))
    (hξ : ∀ᵐ ω ∂finalStateMeasure μ (fun ω => quarkMatrixElement ψ (X ω).val u.val 0),
      ω ∈ T.states → lightConeFractionLost P n (T.momentum ω) ≠ 0)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (s : ℝ) :
    restrictedQuarkBilocal ψ n μ (fun ω => (X ω).val) u.val
        (T.states ∩ (fun ω => (diffractiveVariables P n (T.momentum ω) (p ω)).2) ⁻¹' B) s =
      ∫ q in Prod.snd ⁻¹' B, Complex.exp (↑(-(s * ⟪P, n⟫ₘ * (q.2.1 * q.1))) * Complex.I)
        ∂diffractiveSpectrum n (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T := by
  have hB' : MeasurableSet (Prod.snd ⁻¹' B : Set (ℝ × ℝ × ℝ)) := measurable_snd hB
  have hv' := hv.mono_ac (restrict_finalStateMeasure_absolutelyContinuous μ
    (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T.states)
  have hS := T.measurableSet_states.nullMeasurableSet (μ := μ)
  have hpre : NullMeasurableSet
      (T.states ∩ (fun ω => (diffractiveVariables P n (T.momentum ω) (p ω)).2) ⁻¹' B) μ :=
    inter_comm _ T.states ▸ (nullMeasurableSet_restrict hS).1 (hv.nullMeasurable hB')
  rw [restrictedQuarkBilocal_eq_setIntegral ψ hP X u hψ hpre
      (hA.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)), diffractiveSpectrum_def,
    setIntegral_map hB' (by fun_prop) hv', Measure.restrict_restrict₀ (hv'.nullMeasurable hB'),
    inter_comm T.states]
  refine integral_congr_ae ?_
  rw [inter_comm] at hpre
  filter_upwards [ae_restrict_of_ae hξ,
    ae_restrict_mem₀ (hpre.mono_ac (finalStateMeasure_absolutelyContinuous μ _))] with ω hω hωS
  rw [diffractiveVariables_snd_fst_mul_fst _ (hω hωS.2)]

end EpsilonEridani.Particles.Parton.Diffractive
