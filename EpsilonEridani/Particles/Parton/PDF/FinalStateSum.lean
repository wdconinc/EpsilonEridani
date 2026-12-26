/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Measure.Decomposition.RadonNikodymExtensions
public import EpsilonEridani.Particles.FinalStateMeasure
public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightConeFraction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import EpsilonEridani.Mathematics.MeasureTheory.Integral.InnerSMul

/-!
# The quark density as a sum over final states

Inserting a complete set of hadronic final states `X` between the two fields of the light-cone
quark correlator of a target of momentum `P` gives

`⟨P| ψ†(0) ψ(s n) |P⟩ = ∑_X ⟨P| ψ†(0) |X⟩ ⟨X| ψ(s n) |P⟩`,

where `ψ` is the good component of the gauge-dressed quark field and `n` the light-cone direction.
By translation covariance the state `X` contributes the phase `exp(-i s x P·n)`, where `x` is the
fraction of the light-cone momentum of the target that is missing from `X`
(`lightConeFractionLost`). The quark density at `x` is therefore the sum of `|⟨X| ψ(0) |P⟩|²` over
the states with that missing fraction. It is non-negative, and it vanishes for `x > 1` because the
momentum of `X` is future causal.

The sum over final states is a measure space `(Ω, μ)`, which allows phase-space integrals and
discrete sums. A final state of definite momentum in a continuum is not a normalisable vector, so
the final states are generalised momentum eigenstates, that is linear functionals `⟨X|` on the space
of states with the translation law of their momentum (`MomentumEigenfunctional`). For normalisable
ones and a unitary translation group only countably many momenta would contribute, and the density
would vanish. The sum can be restricted to a set of final states (`restrictedQuarkBilocal`).
Restricting it to the states that contain an identified target-like system gives the diffractive
parton distributions of `EpsilonEridani.Particles.Parton.Diffractive.Correlator`.

The states with `x < 0` belong to the antiquark distribution and do not enter the quark density.
The squared matrix elements are taken in the normalisation in which they are a number density of
quarks, that is, constant spin and colour factors are absorbed into the field. The dressed field,
the completeness of the final states and the existence of a Lebesgue density are inputs. As a
density of squared matrix elements the quark density is that of the physical scheme. The densities
in other schemes, which need not be non-negative, are obtained from it by
`EpsilonEridani.Particles.Parton.PDF.FactorizationScheme`. The fragmentation counterpart, with the
matrix elements `⟨0| ψ |h X⟩`, is `EpsilonEridani.Particles.Fragmentation.Correlator`.

## Main definitions

* `quarkMatrixElement`, `restrictedQuarkBilocal`: the matrix element `⟨X| ψ(y) |P⟩`, and the
  light-cone correlator with the final-state sum restricted to a set.
* `partonSpectrum`, `quarkDensity`: the distribution of `x` and its Lebesgue density on `(0, 1]`.

## Main results

* `ae_le_one_partonSpectrum`: the support `x ≤ 1`, from the spectrum condition.
* `isPartonDensity_quarkDensity`, `withDensity_quarkDensity`: the quark density is a parton density,
  and it is the density of the spectrum on `(0, 1]` if that is σ-finite and absolutely continuous.
* `restrictedQuarkBilocal_univ_eq_sum_inner`: for a complete set of final states, the sum over all
  of them is the operator matrix element `⟨P| ψ†(0) ψ(s n) |P⟩`.
* `restrictedQuarkBilocal_univ_eq_integral`: the light-cone correlator is the Fourier transform of
  the spectrum.

## References

* R. L. Jaffe, *Parton distribution functions for twist four*, Nucl. Phys. B **229** (1983) 205.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 6.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open MeasureTheory Lorentz.Vector Set
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### The spectrum of the final-state sum -/

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

variable (P n : Lorentz.Vector) (μ : Measure Ω) (p : Ω → Lorentz.Vector) (a : Ω → E)

/-- The inclusive spectrum: the weight of the final states of momenta `p ω` in the fraction `x` of
the target's light-cone momentum missing from them. -/
def partonSpectrum : Measure ℝ :=
  (finalStateMeasure μ a).map fun ω => lightConeFractionLost P n (p ω)

theorem partonSpectrum_def : partonSpectrum P n μ p a =
    (finalStateMeasure μ a).map fun ω => lightConeFractionLost P n (p ω) := (rfl)

section Integration

variable {P n μ p a}

/-- The inclusive spectrum of a set is the weight of the final states with `x` in the set. -/
theorem partonSpectrum_apply (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    {s : Set ℝ} (hs : MeasurableSet s) : partonSpectrum P n μ p a s =
      ∫⁻ ω in (fun ω => lightConeFractionLost P n (p ω)) ⁻¹' s, ‖a ω‖ₑ ^ 2 ∂μ := by
  rw [partonSpectrum_def, map_finalStateMeasure_apply hx hs]

/-- The inclusive spectrum is finite exactly when the summed squared amplitude is. -/
theorem isFiniteMeasure_partonSpectrum_iff
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ) :
    IsFiniteMeasure (partonSpectrum P n μ p a) ↔ ∫⁻ ω, ‖a ω‖ₑ ^ 2 ∂μ < ∞ :=
  (Measure.isFiniteMeasure_map_iff
    (hx.mono_ac (finalStateMeasure_absolutelyContinuous μ a))).trans
    (isFiniteMeasure_finalStateMeasure_iff μ a)

/-- A lower integral over the inclusive spectrum as a weighted sum over the final states. -/
theorem lintegral_partonSpectrum (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) μ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (partonSpectrum P n μ p a)) :
    ∫⁻ x, f x ∂partonSpectrum P n μ p a =
      ∫⁻ ω, ‖a ω‖ₑ ^ 2 * f (lightConeFractionLost P n (p ω)) ∂μ := by
  rw [partonSpectrum_def] at hf ⊢
  exact lintegral_map_finalStateMeasure hx ha hf

/-- An integral over the inclusive spectrum as a weighted sum over the final states. -/
theorem integral_partonSpectrum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    (ha : AEMeasurable (fun ω => ‖a ω‖ₑ) μ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (partonSpectrum P n μ p a)) :
    ∫ x, f x ∂partonSpectrum P n μ p a =
      ∫ ω, ‖a ω‖ ^ 2 • f (lightConeFractionLost P n (p ω)) ∂μ := by
  rw [partonSpectrum_def] at hf ⊢
  exact integral_map_finalStateMeasure hx ha hf

end Integration

/-- The inclusive quark density: the Lebesgue density of the absolutely continuous part of the
inclusive spectrum on `(0, 1]`, extended by zero, with the value `0` where that density is infinite.
It is `0` if the restricted spectrum has no Lebesgue decomposition; a σ-finite one has. It is the
density of the whole spectrum on `(0, 1]` when that is σ-finite and absolutely continuous
(`withDensity_quarkDensity`). -/
def quarkDensity (x : ℝ) : ℝ := (partonSpectrum P n μ p a).realDensityOn volume (Ioc 0 1) x

theorem quarkDensity_def : quarkDensity P n μ p a =
    (partonSpectrum P n μ p a).realDensityOn volume (Ioc 0 1) := (rfl)

@[simp]
theorem quarkDensity_of_notMem {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) :
    quarkDensity P n μ p a x = 0 :=
  Measure.realDensityOn_of_notMem _ _ hx

/-- The inclusive quark density is non-negative, as a density of squared amplitudes. -/
theorem quarkDensity_nonneg (x : ℝ) : 0 ≤ quarkDensity P n μ p a x :=
  Measure.realDensityOn_nonneg _ _ _ x

@[fun_prop]
theorem measurable_quarkDensity : Measurable (quarkDensity P n μ p a) :=
  Measure.measurable_realDensityOn _ _ measurableSet_Ioc

/-- If the inclusive spectrum is σ-finite and absolutely continuous on `(0, 1]`, the inclusive quark
density is its density there. -/
theorem withDensity_quarkDensity [SigmaFinite ((partonSpectrum P n μ p a).restrict (Ioc 0 1))]
    (hac : (partonSpectrum P n μ p a).restrict (Ioc 0 1) ≪ volume) :
    volume.withDensity (fun x => ENNReal.ofReal (quarkDensity P n μ p a x)) =
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) :=
  Measure.withDensity_ofReal_realDensityOn measurableSet_Ioc hac

variable {P n μ p a} in
/-- A non-negative density of the inclusive spectrum on `(0, 1]` agrees almost everywhere there with
the inclusive quark density. -/
theorem quarkDensity_ae_eq_indicator {g : ℝ → ℝ} (hg : AEMeasurable g (volume.restrict (Ioc 0 1)))
    (hg0 : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ g x)
    (h : (partonSpectrum P n μ p a).restrict (Ioc 0 1) =
      (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (g x)) :
    quarkDensity P n μ p a =ᵐ[volume] (Ioc 0 1).indicator g :=
  Measure.realDensityOn_ae_eq_indicator measurableSet_Ioc hg hg0 h

/-- The inclusive quark densities of a family of amplitudes in the physical scheme, depending on the
flavour and the scale, are parton densities. -/
theorem isPartonDensity_quarkDensity {Flavor : Type} (A : Flavor → ℝ → Ω → E) :
    PDF.IsPartonDensity fun f x μ2 => quarkDensity P n μ p (A f μ2) x where
  support f x μ2 hx := quarkDensity_of_notMem _ _ _ _ _ (by grind)
  nonneg f x μ2 _ _ := quarkDensity_nonneg _ _ _ _ _ x

variable {P n μ p a} in
/-- **Support of the inclusive spectrum.** Final states of future causal momentum leave at most the
whole momentum of the target to the parton. -/
theorem ae_le_one_partonSpectrum (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    (hp : ∀ᵐ ω ∂finalStateMeasure μ a, causallyFollows 0 (p ω)) :
    ∀ᵐ x ∂partonSpectrum P n μ p a, x ≤ 1 := by
  rw [partonSpectrum_def, ae_map_iff
    (hx.mono_ac (finalStateMeasure_absolutelyContinuous μ a)) measurableSet_Iic]
  filter_upwards [hp] with ω hω
  exact lightConeFractionLost_le_one hn hP hω

/-! ### The operator matrix element -/

section Operator

variable {P n μ p} {C H : Type*} [AddCommGroup H] [Module ℂ H]
  (ψ : C → Lorentz.Vector → Module.End ℂ H)

/-- The matrix element `⟨X| ψ(y) |P⟩` of the dressed quark field between a final state `⟨X|`, a
linear functional on the states, and the target state `u`, as a vector in the space of the good spin
and colour components `C`. -/
def quarkMatrixElement (X : H →ₗ[ℂ] ℂ) (u : H) (y : Lorentz.Vector) : EuclideanSpace ℂ C :=
  WithLp.toLp 2 fun c => X (ψ c y u)

@[simp]
theorem quarkMatrixElement_apply (X : H →ₗ[ℂ] ℂ) (u : H) (y : Lorentz.Vector) (c : C) :
    quarkMatrixElement ψ X u y c = X (ψ c y u) := (rfl)

/-- Translation covariance fixes the dependence of the matrix element on the position of the field
along the light cone: the phase is `exp(-i s x P·n)`, with `x` the fraction of the momentum of the
target missing from the final state. -/
theorem quarkMatrixElement_smul_eq {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
    {k : Lorentz.Vector} (hP : ⟪P, n⟫ₘ ≠ 0) (X : MomentumEigenfunctional T k)
    (u : MomentumEigenstate T P)
    (hψ : ∀ c b w, ψ c b (T (Multiplicative.ofAdd b) w) = T (Multiplicative.ofAdd b) (ψ c 0 w))
    (s : ℝ) :
    quarkMatrixElement ψ X.val u.val (s • n) =
      Complex.exp (↑(-(s * ⟪P, n⟫ₘ * lightConeFractionLost P n k)) * Complex.I) •
        quarkMatrixElement ψ X.val u.val 0 := by
  ext c
  have h := X.apply_map_add_eq_exp_mul u (ψ c) 0 (s • n)
    fun w => by rw [zero_add]; exact hψ c _ w
  have he : ⟪k - P, s • n⟫ₘ = -(s * ⟪P, n⟫ₘ * lightConeFractionLost P n k) := by
    rw [lightConeFractionLost_def, mul_assoc, mul_div_cancel₀ _ hP]
    simp only [map_sub, map_smul, sub_apply, smul_eq_mul]
    ring
  rw [zero_add, he] at h
  simpa using h

variable [Fintype C]

/-- The light-cone correlator `∑_{X ∈ S} ⟨P| ψ†(0) |X⟩ ⟨X| ψ(s n) |P⟩` of the target state `u`, with
the sum over the final states `X` restricted to the set `S` and the good spin and colour components
of the fields contracted. -/
def restrictedQuarkBilocal (n : Lorentz.Vector) (μ : Measure Ω) (X : Ω → H →ₗ[ℂ] ℂ) (u : H)
    (S : Set Ω) (s : ℝ) : ℂ :=
  ∫ ω in S, ⟪quarkMatrixElement ψ (X ω) u 0, quarkMatrixElement ψ (X ω) u (s • n)⟫_ℂ ∂μ

theorem restrictedQuarkBilocal_def (n : Lorentz.Vector) (μ : Measure Ω) (X : Ω → H →ₗ[ℂ] ℂ)
    (u : H) (S : Set Ω) (s : ℝ) : restrictedQuarkBilocal ψ n μ X u S s =
      ∫ ω in S, ⟪quarkMatrixElement ψ (X ω) u 0, quarkMatrixElement ψ (X ω) u (s • n)⟫_ℂ ∂μ :=
  (rfl)

/-- The light-cone correlator with the final-state sum restricted to `S` is the sum of the phases
`exp(-i s x P·n)` over the states in `S`, weighted by the squared matrix elements. -/
theorem restrictedQuarkBilocal_eq_setIntegral
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H} (hP : ⟪P, n⟫ₘ ≠ 0)
    (X : (ω : Ω) → MomentumEigenfunctional T (p ω)) (u : MomentumEigenstate T P)
    (hψ : ∀ c b w, ψ c b (T (Multiplicative.ofAdd b) w) = T (Multiplicative.ofAdd b) (ψ c 0 w))
    {S : Set Ω} (hS : NullMeasurableSet S μ)
    (hA : AEMeasurable (fun ω => ‖quarkMatrixElement ψ (X ω).val u.val 0‖ₑ) (μ.restrict S))
    (s : ℝ) :
    restrictedQuarkBilocal ψ n μ (fun ω => (X ω).val) u.val S s =
      ∫ ω in S, Complex.exp (↑(-(s * ⟪P, n⟫ₘ * lightConeFractionLost P n (p ω))) * Complex.I)
        ∂finalStateMeasure μ fun ω => quarkMatrixElement ψ (X ω).val u.val 0 := by
  rw [restrictedQuarkBilocal_def, restrict_finalStateMeasure hS, finalStateMeasure_def]
  exact integral_inner_eq_integral_withDensity (hA.pow_const 2)
    (.of_forall fun ω => quarkMatrixElement_smul_eq ψ hP (X ω) u hψ s)

/-- **The inclusive spectrum is the spectrum of the light-cone correlator.** With all final states
included, the correlator is the Fourier transform of the distribution of the momentum fraction
`x`. -/
theorem restrictedQuarkBilocal_univ_eq_integral
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H} (hP : ⟪P, n⟫ₘ ≠ 0)
    (X : (ω : Ω) → MomentumEigenfunctional T (p ω)) (u : MomentumEigenstate T P)
    (hψ : ∀ c b w, ψ c b (T (Multiplicative.ofAdd b) w) = T (Multiplicative.ofAdd b) (ψ c 0 w))
    (hA : AEMeasurable (fun ω => ‖quarkMatrixElement ψ (X ω).val u.val 0‖ₑ) μ)
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ) (s : ℝ) :
    restrictedQuarkBilocal ψ n μ (fun ω => (X ω).val) u.val univ s =
      ∫ x, Complex.exp (↑(-(s * ⟪P, n⟫ₘ * x)) * Complex.I)
        ∂partonSpectrum P n μ p fun ω => quarkMatrixElement ψ (X ω).val u.val 0 := by
  rw [restrictedQuarkBilocal_eq_setIntegral ψ hP X u hψ MeasurableSet.univ.nullMeasurableSet
      hA.restrict, Measure.restrict_univ, partonSpectrum_def,
    integral_map (hx.mono_ac (finalStateMeasure_absolutelyContinuous μ _)) (by fun_prop)]

/-- **Completeness of the final states.** When the final states `X` resolve the inner products of
the states `ψ(0) |P⟩` and `ψ(s n) |P⟩`, the sum over all of them is the operator matrix element
`⟨P| ψ†(0) ψ(s n) |P⟩` of the inclusive quark density, with the spin and colour components
contracted. -/
theorem restrictedQuarkBilocal_univ_eq_sum_inner {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ : C → Lorentz.Vector → Module.End ℂ H) {X : Ω → H →ₗ[ℂ] ℂ} {u : H}
    {s : ℝ}
    (hint : ∀ c, Integrable (fun ω => conj (X ω (ψ c 0 u)) * X ω (ψ c (s • n) u)) μ)
    (hcomplete : ∀ c, ∫ ω, conj (X ω (ψ c 0 u)) * X ω (ψ c (s • n) u) ∂μ =
      ⟪ψ c 0 u, ψ c (s • n) u⟫_ℂ) :
    restrictedQuarkBilocal ψ n μ X u univ s = ∑ c, ⟪ψ c 0 u, ψ c (s • n) u⟫_ℂ := by
  rw [restrictedQuarkBilocal_def, Measure.restrict_univ, ← Finset.sum_congr rfl
    fun c _ => hcomplete c, ← integral_finsetSum _ fun c _ => hint c]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp [PiLp.inner_apply, mul_comm]

end Operator

end EpsilonEridani.Particles.Parton.PDF
