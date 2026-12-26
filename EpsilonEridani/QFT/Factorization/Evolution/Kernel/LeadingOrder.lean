/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Calculus.IntegralRpow
public import EpsilonEridani.Mathematics.HarmonicSum.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.NormalForm
public import EpsilonEridani.QFT.QCD.Basic
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# The leading-order splitting kernels

The four leading-order (Dokshitzer–Gribov–Lipatov–Altarelli–Parisi) splitting kernels of QCD,
written in the normal form `r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` of
`EpsilonEridani.QFT.Factorization.Evolution.KernelForm`. They are normalised to the coupling
`α_s / (2π)`, and `P_ab` is the kernel for finding parton `a` inside parton `b`:

* `P_qq(z) = C_F [2 [1/(1-z)]₊ - (1 + z) + (3/2) δ(1-z)]`;
* `P_gq(z) = C_F (1 + (1-z)²) / z`;
* `P_qg(z) = T_F (z² + (1-z)²)` per flavour, and `2 n_f` times this in the singlet sector;
* `P_gg(z) = 2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`.

The colour factors `C_F`, `C_A`, `T_F` and the number of active flavours `n_f` are the fields of
`EpsilonEridani.QFT.QCD.ColorFactors`, never numerals, so the kernels can be evaluated at any
gauge group, or at points such as `C_F = C_A = 2 n_f T_F` that are not QCD.

The familiar forms `C_F [(1 + z²)/(1 - z)]₊` of `P_qq` and `2 C_A z [1/(1-z)]₊ + …` of `P_gg`
are theorems about the pairing with test functions (`pairing_pqq`, `pairing_pgg`), not definitions.
The Mellin moments are computed in closed form: at every real index in the half-line of
convergence for the three kernels whose moments are rational functions of `N`, and at natural
indices `N ≥ 1` for `P_qq` and `N ≥ 2` for `P_gg`, whose moments involve the harmonic numbers.
At `N = 1` and `N = 2` they give the conservation identities: quark number, `M[P_qq](1) = 0`,
and momentum, `M[P_qq](2) + M[P_gq](2) = 0` and `M[P_gg](2) + M[2 n_f P_qg](2) = 0`. These are
derived from the kernels and not imposed on them: the `n_f`-dependent delta coefficient of `P_gg`,
which is half the one-loop beta-function coefficient `β₀` (`pgg_deltaCoeff_eq_beta0_div_two`), is
what makes the second momentum identity hold.

## Main definitions

* `pqq`, `pgq`, `pqg`, `pgg`: the four leading-order kernels, for given colour factors.
* `pqgSinglet`: the singlet-normalised quark-in-gluon kernel `2 n_f P_qg`.

## Main results

* `pairing_pqq`: `P_qq` is the plus distribution `C_F [(1 + z²)/(1 - z)]₊`.
* `forall_pairing_eq_pqq_iff`: up to the almost-everywhere class of its regular
  part, `P_qq` is the only kernel in normal form with a locally integrable regular part that acts
  as `C_F [(1 + z²)/(1 - z)]₊` on test functions.
* `pairing_pgg`: `P_gg` is `2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)]` plus its delta term.
* `intervalIntegrable_pqq_regular_mul`, `intervalIntegrable_pgq_regular_mul`,
  `intervalIntegrable_pqg_regular_mul`, `intervalIntegrable_pqgSinglet_regular_mul`,
  `intervalIntegrable_pgg_regular_mul`: the test functions against which the regular parts of
  `P_qq`, `P_gq`, `P_qg`, `2 n_f P_qg` and `P_gg` are integrable.
* `locallyIntegrable_pqq_regular`, `locallyIntegrableOn_pgq_regular`,
  `locallyIntegrableOn_pgg_regular`: the regular parts of `P_qq`, `P_gq` and `P_gg` are locally
  integrable, on the whole line for `P_qq` and on `(0, ∞)` for the other two.
* `mellinDisConvergent_pqq_regular`, `mellinDisConvergent_pgq_regular`,
  `mellinDisConvergent_pqg_regular`, `mellinDisConvergent_pgg_regular`: the Mellin transforms of
  the regular parts converge on the half-plane `0 < Re N` for `P_qq` and `P_qg` and `1 < Re N` for
  `P_gq` and `P_gg`.
* `moment_pgq`, `moment_pqg`, `moment_pqgSinglet`: the moments in closed form at every real
  index `N` for which the integral converges, as rational functions of `N`.
* `integral_pqq_regular_mul_rpow`, `integral_pgg_regular_mul_rpow`: the moments of the regular
  parts of `P_qq` and `P_gg` at every real index for which the integral converges, as sums of
  reciprocals.
* `integral_pqq_regular_mul_pow`, `integral_pgg_regular_mul_pow`: their natural-index cases.
* `moment_pqq`, `moment_pgg`: the moments in closed form at natural indices `N ≥ 1` for `P_qq`
  and `N ≥ 2` for `P_gg`, in terms of the harmonic numbers `S₁(N) = H_N`.
* `pgg_deltaCoeff_eq_beta0_div_two`: the delta coefficient of `P_gg` is `β₀ / 2`.
* `moment_pqq_one`: quark-number conservation.
* `moment_pqq_add_one_sub_moment_pqq`, `moment_pqq_add_one_le`, `moment_pqq_add_one_lt`,
  `moment_pqq_antitone`, `moment_pqq_strictAnti`: for `C_F > 0` the natural moments of `P_qq`
  decrease strictly with the index.
* `moment_pqq_neg`, `moment_pqq_eq_zero_iff`: for `C_F > 0` every natural moment beyond quark
  number is negative, and for `C_F ≠ 0` quark number is the only natural moment that vanishes.
* `moment_pqq_two_add_moment_pgq_two_eq_zero`,
  `moment_pgg_two_add_moment_pqgSinglet_two_eq_zero`: momentum conservation in the quark and the
  gluon column.

## References

* V. N. Gribov and L. N. Lipatov, *Deep inelastic e p scattering in perturbation theory*,
  Sov. J. Nucl. Phys. 15 (1972) 438.
* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* Yu. L. Dokshitzer, *Calculation of the structure functions for deep inelastic scattering and
  e⁺e⁻ annihilation by perturbation theory in quantum chromodynamics*, Sov. Phys. JETP 46 (1977)
  641.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory QCD TopologicalSpace
open scoped Distributions

variable (c : ColorFactors)

/-! ### The four kernels -/

/-- The leading-order quark-to-quark kernel
`P_qq(z) = C_F [2 [1/(1-z)]₊ - (1 + z) + (3/2) δ(1-z)]`. -/
noncomputable def pqq : KernelForm :=
  ⟨fun z => -c.cF * (1 + z), 2 * c.cF, 3 / 2 * c.cF⟩

/-- The leading-order gluon-in-quark kernel `P_gq(z) = C_F (1 + (1-z)²) / z`. It has no plus or
delta part. Its `1 / z` singularity makes the integral defining the moments converge only for
`N > 1`; at smaller `N` the moment takes the junk value of the Bochner integral. -/
noncomputable def pgq : KernelForm :=
  ⟨fun z => c.cF * (1 + (1 - z) ^ 2) / z, 0, 0⟩

/-- The leading-order quark-in-gluon kernel per flavour, `P_qg(z) = T_F (z² + (1-z)²)`. -/
noncomputable def pqg : KernelForm :=
  ⟨fun z => c.tF * (z ^ 2 + (1 - z) ^ 2), 0, 0⟩

/-- The singlet-normalised quark-in-gluon kernel `2 n_f P_qg`: a gluon splits into each of the
`n_f` active quark flavours and their antiquarks. -/
noncomputable def pqgSinglet : KernelForm :=
  (2 * c.nF) • pqg c

/-- The leading-order gluon-to-gluon kernel
`P_gg(z) = 2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`,
in normal form through `z [1/(1-z)]₊ = [1/(1-z)]₊ - 1` (`pairing_pgg`). The `(1-z)/z` term of its
regular part makes the integral defining the moments converge only for `N > 1`, as for `P_gq`;
at smaller `N` the moment takes the junk value of the Bochner integral. -/
noncomputable def pgg : KernelForm :=
  ⟨fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)), 2 * c.cA,
    11 / 6 * c.cA - 2 / 3 * c.nF * c.tF⟩

@[simp]
theorem pqq_regular : (pqq c).regular = fun z => -c.cF * (1 + z) :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `P_qq` is `2 C_F`: the soft singularity of gluon
emission off a quark is weighted by the colour charge of the quark. -/
@[simp]
theorem pqq_plusCoeff : (pqq c).plusCoeff = 2 * c.cF :=
  (rfl)

@[simp]
theorem pqq_deltaCoeff : (pqq c).deltaCoeff = 3 / 2 * c.cF :=
  (rfl)

@[simp]
theorem pgq_regular : (pgq c).regular = fun z => c.cF * (1 + (1 - z) ^ 2) / z :=
  (rfl)

@[simp]
theorem pgq_plusCoeff : (pgq c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem pgq_deltaCoeff : (pgq c).deltaCoeff = 0 :=
  (rfl)

@[simp]
theorem pqg_regular : (pqg c).regular = fun z => c.tF * (z ^ 2 + (1 - z) ^ 2) :=
  (rfl)

/-- The regular part of the quark-in-gluon kernel is continuous, including at the endpoints. -/
theorem continuous_pqg_regular : Continuous (pqg c).regular := by
  rw [pqg_regular]
  fun_prop

@[simp]
theorem pqg_plusCoeff : (pqg c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem pqg_deltaCoeff : (pqg c).deltaCoeff = 0 :=
  (rfl)

/-- The singlet-normalised quark-in-gluon kernel is `2 n_f` times the per-flavour one. Conflating
the two breaks the gluon-column momentum identity by exactly this factor. -/
theorem pqgSinglet_def : pqgSinglet c = (2 * c.nF) • pqg c :=
  (rfl)

/-- The regular part of the singlet-normalised `P_qg` is `2 n_f T_F (z² + (1-z)²)`. -/
@[simp]
theorem pqgSinglet_regular :
    (pqgSinglet c).regular = fun z => 2 * c.nF * c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  funext z
  simp only [pqgSinglet_def, KernelForm.smul_regular, pqg_regular]
  ring

/-- The singlet-normalised `P_qg` has no plus part: quark-pair emission has no soft `z → 1`
singularity. -/
@[simp]
theorem pqgSinglet_plusCoeff : (pqgSinglet c).plusCoeff = 0 := by
  simp [pqgSinglet_def]

/-- The singlet-normalised `P_qg` has no delta part. -/
@[simp]
theorem pqgSinglet_deltaCoeff : (pqgSinglet c).deltaCoeff = 0 := by
  simp [pqgSinglet_def]

@[simp]
theorem pgg_regular :
    (pgg c).regular = fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)) :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `P_gg` is `2 C_A`: the soft singularity of gluon
emission off a gluon is weighted by the colour charge of the gluon. -/
@[simp]
theorem pgg_plusCoeff : (pgg c).plusCoeff = 2 * c.cA :=
  (rfl)

@[simp]
theorem pgg_deltaCoeff : (pgg c).deltaCoeff = 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF :=
  (rfl)

/-- The coefficient of `δ(1-z)` in `P_gg` is half the one-loop beta-function coefficient,
`β₀ / 2 = (11/6) C_A - (2/3) n_f T_F`. This is what makes the gluon-column momentum identity
`moment_pgg_two_add_moment_pqgSinglet_two_eq_zero` hold: the virtual term of `P_gg` carries the same
gluon self-energy that drives the running of `α_s`. -/
theorem pgg_deltaCoeff_eq_beta0_div_two : (pgg c).deltaCoeff = beta0 c / 2 := by
  rw [pgg_deltaCoeff, beta0]
  ring

/-! ### The unregularised forms -/

/-- The regular part `-C_F (1 + z)` of `P_qq` is continuous, hence bounded on `[0, 1]`, so it is
integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqq_regular_mul {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqq c).regular z * φ z) volume 0 1 := by
  simpa only [pqq_regular] using hφ.continuousOn_mul (g := fun z => -c.cF * (1 + z)) (by fun_prop)

/-- The regular part `C_F (1 + (1 - z)²) / z` of `P_gq` is integrable against every `φ` for which
`φ z / z` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_pgq_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    IntervalIntegrable (fun z => (pgq c).regular z * φ z) volume 0 1 :=
  (hφ.continuousOn_mul (g := fun z => c.cF * (1 + (1 - z) ^ 2)) (by fun_prop)).congr
    fun z _ => by simp only [pgq_regular]; ring

/-- The regular part `T_F (z² + (1 - z)²)` of `P_qg` is continuous, hence bounded on `[0, 1]`, so
it is integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqg_regular_mul {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqg c).regular z * φ z) volume 0 1 :=
  hφ.continuousOn_mul (continuous_pqg_regular c).continuousOn

/-- The regular part `2 n_f T_F (z² + (1 - z)²)` of `2 n_f P_qg` is, like that of `P_qg`,
integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqgSinglet_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqgSinglet c).regular z * φ z) volume 0 1 := by
  simpa only [pqgSinglet_def, KernelForm.smul_regular, mul_assoc] using
    (intervalIntegrable_pqg_regular_mul c hφ).const_mul (2 * c.nF)

/-- The regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` is integrable against every
`φ` for which `φ z / z` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_pgg_regular_mul {φ : ℝ → ℝ}
    (hφz : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    IntervalIntegrable (fun z => (pgg c).regular z * φ z) volume 0 1 :=
  have hφ : IntervalIntegrable φ volume 0 1 := hφz.of_div_id
  ((hφ.continuousOn_mul (g := fun z => 2 * c.cA * (-1 + z * (1 - z))) (by fun_prop)).add
    (hφz.continuousOn_mul (g := fun z => 2 * c.cA * (1 - z)) (by fun_prop))).congr
    fun z _ => by simp only [pgg_regular]; ring

/-- The regular part `-C_F (1 + z)` of `P_qq` is continuous, hence locally integrable on the
whole real line. -/
theorem locallyIntegrable_pqq_regular : LocallyIntegrable (pqq c).regular := by
  rw [pqq_regular]
  exact (by fun_prop : Continuous fun z : ℝ => -c.cF * (1 + z)).locallyIntegrable

/-- The regular part `C_F (1 + (1 - z)²) / z` of `P_gq` is continuous away from `z = 0`, hence
locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_pgq_regular : LocallyIntegrableOn (pgq c).regular (Set.Ioi 0) := by
  have h : ∀ z ∈ Set.Ioi (0 : ℝ), z ≠ 0 := fun z hz => ne_of_gt hz
  rw [pgq_regular]
  exact (by fun_prop (disch := assumption) : ContinuousOn
    (fun z : ℝ => c.cF * (1 + (1 - z) ^ 2) / z) (Set.Ioi 0)).locallyIntegrableOn measurableSet_Ioi

/-- The regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` is continuous away from
`z = 0`, hence locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_pgg_regular : LocallyIntegrableOn (pgg c).regular (Set.Ioi 0) := by
  have h : ∀ z ∈ Set.Ioi (0 : ℝ), z ≠ 0 := fun z hz => ne_of_gt hz
  rw [pgg_regular]
  exact (by fun_prop (disch := assumption) : ContinuousOn
    (fun z : ℝ => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z))) (Set.Ioi 0)).locallyIntegrableOn
    measurableSet_Ioi

/-! ### Mellin convergence of the regular parts -/

/-- The Mellin transform of the regular part `-C_F (1 + z)` of `P_qq` converges on the half-plane
`0 < Re N`. -/
theorem mellinDisConvergent_pqq_regular {N : ℂ} (hN : 0 < N.re) :
    Convolution.MellinDisConvergent (pqq c).regular N := by
  have h0 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 0 by linarith)
  have h1 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 1 by linarith)
  refine (Convolution.mellinDisConvergent_congr_ae (Filter.Eventually.of_forall fun z => ?_)).1
    ((h0.add h1).const_mul (-c.cF))
  simp [pqq_regular]

/-- The Mellin transform of the regular part `C_F (1 + (1 - z)²) / z` of `P_gq` converges on the
half-plane `1 < Re N`, to the right of its `1 / z` singularity. -/
theorem mellinDisConvergent_pgq_regular {N : ℂ} (hN : 1 < N.re) :
    Convolution.MellinDisConvergent (pgq c).regular N := by
  have hm := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + -1 by linarith)
  have h0 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 0 by linarith)
  have h1 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 1 by linarith)
  refine (Convolution.mellinDisConvergent_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun z (hz : z ∈ Set.Ioc 0 1) => ?_))).1
    (((hm.const_mul (2 * c.cF)).add (h0.const_mul (-2 * c.cF))).add (h1.const_mul c.cF))
  have hz0 : z ≠ 0 := hz.1.ne'
  simp only [pgq_regular, Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one]
  field_simp
  ring

/-- The Mellin transform of the regular part `T_F (z² + (1 - z)²)` of the per-flavour kernel
`P_qg` converges on the half-plane `0 < Re N`. -/
theorem mellinDisConvergent_pqg_regular {N : ℂ} (hN : 0 < N.re) :
    Convolution.MellinDisConvergent (pqg c).regular N := by
  have h0 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 0 by linarith)
  have h1 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 1 by linarith)
  have h2 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 2 by linarith)
  refine (Convolution.mellinDisConvergent_congr_ae (Filter.Eventually.of_forall fun z => ?_)).1
    (((h0.const_mul c.tF).add (h1.const_mul (-2 * c.tF))).add (h2.const_mul (2 * c.tF)))
  simp only [pqg_regular, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  ring

/-- The Mellin transform of the regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg`
converges on the half-plane `1 < Re N`, to the right of its `1 / z` singularity. -/
theorem mellinDisConvergent_pgg_regular {N : ℂ} (hN : 1 < N.re) :
    Convolution.MellinDisConvergent (pgg c).regular N := by
  have hm := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + -1 by linarith)
  have h0 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 0 by linarith)
  have h1 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 1 by linarith)
  have h2 := Convolution.mellinDisConvergent_rpow_iff.2 (show 0 < N.re + 2 by linarith)
  refine (Convolution.mellinDisConvergent_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun z (hz : z ∈ Set.Ioc 0 1) => ?_))).1
    ((((hm.const_mul (2 * c.cA)).add (h0.const_mul (-4 * c.cA))).add
      (h1.const_mul (2 * c.cA))).add (h2.const_mul (-2 * c.cA)))
  have hz0 : z ≠ 0 := hz.1.ne'
  simp only [pgg_regular, Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  field_simp
  ring

/-- **`P_qq` is `C_F [(1 + z²)/(1 - z)]₊`.** The normal form of `P_qq` pairs with a test
function `φ` as the plus functional of `C_F (1 + z²)/(1 - z)`, for every `φ` whose pairing with
`[1/(1-z)]₊` converges; such a `φ` is integrable on `[0, 1]` by
`EpsilonEridani.intervalIntegrable_of_plusOneMinus_integrand`. -/
theorem pairing_pqq {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1) :
    (pqq c).pairing φ = c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand hφ₁
  have hrφ := intervalIntegrable_pqq_regular_mul c hφ
  have hr : IntervalIntegrable (pqq c).regular volume 0 1 :=
    (by fun_prop : Continuous fun z : ℝ => -c.cF * (1 + z)).intervalIntegrable 0 1
  -- Off `z = 1`, `2 C_F / (1 - z) - C_F (1 + z) = C_F (1 + z²)/(1 - z)`.
  have hK : (fun z => (pqq c).plusCoeff * (1 - z)⁻¹ + (pqq c).regular z) =ᵐ[volume.restrict
      (Set.Ioc 0 1)] fun z => c.cF * ((1 + z ^ 2) / (1 - z)) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
    have h1z : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    simp only [pqq_plusCoeff, pqq_regular]
    field_simp
    ring
  -- The delta coefficient `(3/2) C_F` cancels against `∫₀¹ -C_F (1 + z) dz = -(3/2) C_F`.
  have h32 : ∫ z in (0 : ℝ)..1, (1 + z) = 3 / 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
      intervalIntegral.intervalIntegrable_id]
    norm_num
  have hd : (pqq c).deltaCoeff + ∫ z in (0 : ℝ)..1, (pqq c).regular z = 0 := by
    simp only [pqq_deltaCoeff, pqq_regular, intervalIntegral.integral_const_mul, h32]
    ring
  rw [(pqq c).pairing_eq_plusFunctional_add hφ₁ hrφ hr, plusFunctional_congr_ae_left φ hK,
    plusFunctional_const_mul_left, hd, zero_mul, add_zero]

/-- **The normal form of `C_F [(1 + z²)/(1 - z)]₊` is `P_qq`.** A kernel in normal form whose
regular part is locally integrable on `(0, 1]` acts on the test functions on `(0, ∞)` as
`C_F [(1 + z²)/(1 - z)]₊` if and only if its regular part is `-C_F (1 + z)` almost everywhere on
`(0, 1]`, its coefficient of `[1/(1-z)]₊` is `2 C_F` and its coefficient of `δ(1 - z)` is
`(3/2) C_F`. The coefficients `2 C_F` and `(3/2) C_F` of `P_qq` are therefore determined by the
unregularised expression together with the plus prescription. -/
theorem forall_pairing_eq_pqq_iff {Q : KernelForm}
    (hQ : LocallyIntegrableOn Q.regular (Set.Ioc 0 1)) :
    (∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
        Q.pairing φ = c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ) ↔
      Q.regular =ᵐ[volume.restrict (Set.Ioc 0 1)] (fun z => -c.cF * (1 + z)) ∧
        Q.plusCoeff = 2 * c.cF ∧ Q.deltaCoeff = 3 / 2 * c.cF := by
  have hφ : ∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
      c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ = (pqq c).pairing φ := fun φ =>
    (pairing_pqq c (intervalIntegrable_plusOneMinus_integrand_of_contDiffOn
      φ.contDiff.contDiffOn (by simp))).symm
  simp only [hφ]
  rw [KernelForm.forall_pairing_eq_iff hQ ((locallyIntegrable_pqq_regular c).locallyIntegrableOn _),
    pqq_regular, pqq_plusCoeff, pqq_deltaCoeff]

/-- **`P_gg` in its familiar form.** The normal form of `P_gg` pairs with a test function `φ` as
`2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`, for every `φ`
whose pairing with `[1/(1-z)]₊` converges and against which the singular term `(1-z)/z` of the
regular part converges. -/
theorem pairing_pgg {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hsing : IntervalIntegrable (fun z => (1 - z) / z * φ z) volume 0 1) :
    (pgg c).pairing φ =
      2 * c.cA * (plusOneMinus (fun z => z * φ z) +
          ∫ z in (0 : ℝ)..1, ((1 - z) / z + z * (1 - z)) * φ z) +
        (11 / 6 * c.cA - 2 / 3 * c.nF * c.tF) * φ 1 := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand hφ₁
  -- The polynomial term `z (1 - z) φ z` is integrable because `φ` is.
  have hreg : IntervalIntegrable (fun z => ((1 - z) / z + z * (1 - z)) * φ z) volume 0 1 :=
    (hsing.add (hφ.continuousOn_mul (g := fun z => z * (1 - z)) (by fun_prop))).congr
      fun z _ => by ring
  have hsplit : (fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)) * φ z) =
      fun z => 2 * c.cA * (-φ z + ((1 - z) / z + z * (1 - z)) * φ z) := by
    funext z
    ring
  simp only [plusOneMinus_id_mul hφ₁, KernelForm.pairing_def, pgg_regular, pgg_plusCoeff,
    pgg_deltaCoeff, hsplit,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (f := fun z => -φ z) hφ.neg hreg, intervalIntegral.integral_neg]
  ring

/-! ### Moments in closed form -/

/-- The moments of the regular part `-C_F (1 + z)` of `P_qq` at every real `N > 0`:
`∫₀¹ -C_F (1 + z) z ^ (N - 1) dz = -C_F / N - C_F / (N + 1)`. -/
theorem integral_pqq_regular_mul_rpow {N : ℝ} (hN : 0 < N) :
    ∫ z in (0 : ℝ)..1, (pqq c).regular z * z ^ (N - 1) = -c.cF / N - c.cF / (N + 1) := by
  rw [(intervalIntegral.integral_congr fun z _ => by simp only [pqq_regular]; ring).trans
    (integral_cubic_mul_rpow (-c.cF) (-c.cF) 0 0 (by linarith : (-1 : ℝ) < N - 1))]
  ring

/-- The natural moments of the regular part `-C_F (1 + z)` of `P_qq`:
`∫₀¹ -C_F (1 + z) z ^ n dz = -C_F (1/(n + 1) + 1/(n + 2))`, the case `N = n + 1` of
`integral_pqq_regular_mul_rpow`. -/
theorem integral_pqq_regular_mul_pow (n : ℕ) :
    ∫ z in (0 : ℝ)..1, (pqq c).regular z * z ^ n =
      -c.cF * (((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 2)⁻¹) := by
  have h := integral_pqq_regular_mul_rpow c (N := n + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h]
  ring

/-- The quark-to-quark moment `γ_qq(N) = C_F [3/2 - 2 S₁(N) + 1/(N (N+1))]`, for `N ≥ 1`. -/
theorem moment_pqq {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment N = c.cF * (3 / 2 - 2 * harmonic N + 1 / (N * (N + 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Nat.succ_eq_add_one, Nat.cast_add_one, KernelForm.moment_natCast_add_one,
    KernelForm.pairing_pow, integral_pqq_regular_mul_pow]
  simp only [pqq_plusCoeff, pqq_deltaCoeff, harmonic_succ]
  push_cast
  field_simp
  ring

/-- The gluon-in-quark moment `γ_gq(N) = C_F (N² + N + 2) / ((N - 1) N (N + 1))`, at every real
`N > 1`. The closed form has a pole at `N = 1`, where the integral defining the moment does not
converge and `(pgq c).moment 1` is the junk value of the Bochner integral. -/
theorem moment_pgq {N : ℝ} (hN : 1 < N) :
    (pgq c).moment N = c.cF * (N ^ 2 + N + 2) / ((N - 1) * N * (N + 1)) := by
  have hint : ∫ z in (0 : ℝ)..1, c.cF * (1 + (1 - z) ^ 2) / z * z ^ (N - 1) =
      2 * c.cF / (N - 1) + -(2 * c.cF) / (N - 1 + 1) + c.cF / (N - 1 + 2) +
        0 / (N - 1 + 3) :=
    (intervalIntegral.integral_congr fun z _ => by ring).trans
      (integral_cubic_div_mul_rpow _ _ _ _ (by linarith : (0 : ℝ) < N - 1))
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h0 : N ≠ 0 := by intro h; linarith
  have h2 : N + 1 ≠ 0 := by intro h; linarith
  have h3 : N + 2 ≠ 0 := by intro h; linarith
  rw [KernelForm.moment_def, KernelForm.pairing_def]
  simp only [pgq_regular, hint, pgq_plusCoeff, pgq_deltaCoeff, zero_mul, add_zero]
  rw [show N - 1 + 1 = N by ring, show N - 1 + 2 = N + 1 by ring, show N - 1 + 3 = N + 2 by ring]
  field_simp
  ring

/-- The per-flavour quark-in-gluon moment `T_F (N² + N + 2) / (N (N + 1) (N + 2))`, at every
real `N > 0`. -/
theorem moment_pqg {N : ℝ} (hN : 0 < N) :
    (pqg c).moment N = c.tF * (N ^ 2 + N + 2) / (N * (N + 1) * (N + 2)) := by
  have hint : ∫ z in (0 : ℝ)..1, c.tF * (z ^ 2 + (1 - z) ^ 2) * z ^ (N - 1) =
      c.tF / (N - 1 + 1) + -(2 * c.tF) / (N - 1 + 2) + 2 * c.tF / (N - 1 + 3) +
        0 / (N - 1 + 4) :=
    (intervalIntegral.integral_congr fun z _ => by ring).trans
      (integral_cubic_mul_rpow _ _ _ _ (by linarith : (-1 : ℝ) < N - 1))
  have h0 : N ≠ 0 := hN.ne'
  have h1 : N + 1 ≠ 0 := by intro h; linarith
  have h2 : N + 2 ≠ 0 := by intro h; linarith
  have h3 : N + 3 ≠ 0 := by intro h; linarith
  rw [KernelForm.moment_def, KernelForm.pairing_def]
  simp only [pqg_regular, hint, pqg_plusCoeff, pqg_deltaCoeff, zero_mul, add_zero]
  rw [show N - 1 + 1 = N by ring, show N - 1 + 2 = N + 1 by ring, show N - 1 + 3 = N + 2 by ring,
    show N - 1 + 4 = N + 3 by ring]
  field_simp
  ring

/-- The singlet quark-in-gluon moment
`2 n_f γ_qg(N) = 2 n_f T_F (N² + N + 2) / (N (N + 1) (N + 2))`, at every real `N > 0`. -/
theorem moment_pqgSinglet {N : ℝ} (hN : 0 < N) :
    (pqgSinglet c).moment N = 2 * c.nF * c.tF * (N ^ 2 + N + 2) / (N * (N + 1) * (N + 2)) := by
  rw [pqgSinglet_def, KernelForm.moment_smul, moment_pqg c hN]
  ring

/-- The moments of the regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` at every
real `N > 1`: `2 C_A (1/(N - 1) - 2/N + 1/(N + 1) - 1/(N + 2))`. At `N ≤ 1` the `1 / z`
singularity makes the integral diverge. -/
theorem integral_pgg_regular_mul_rpow {N : ℝ} (hN : 1 < N) :
    ∫ z in (0 : ℝ)..1, (pgg c).regular z * z ^ (N - 1) =
      2 * c.cA * (1 / (N - 1) - 2 / N + 1 / (N + 1) - 1 / (N + 2)) := by
  rw [(intervalIntegral.integral_congr_ae ?_).trans (integral_cubic_div_mul_rpow (2 * c.cA)
    (-(4 * c.cA)) (2 * c.cA) (-(2 * c.cA)) (by linarith : (0 : ℝ) < N - 1))]
  · ring
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with z hz _
  rw [pgg_regular]
  field_simp
  ring

/-- The natural moments of the regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg`,
for `n ≥ 1`: `2 C_A (1/n - 2/(n + 1) + 1/(n + 2) - 1/(n + 3))`, the case `N = n + 1` of
`integral_pgg_regular_mul_rpow`. At `n = 0` the `1 / z` singularity makes the integral
diverge. -/
theorem integral_pgg_regular_mul_pow {n : ℕ} (hn : n ≠ 0) :
    ∫ z in (0 : ℝ)..1, (pgg c).regular z * z ^ n =
      2 * c.cA * ((n : ℝ)⁻¹ - 2 * ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 3)⁻¹) := by
  have h := integral_pgg_regular_mul_rpow c (N := n + 1)
    (by simpa using Nat.pos_of_ne_zero hn)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h]
  ring

/-- The gluon-to-gluon moment
`γ_gg(N) = 2 C_A [-S₁(N) + 1/(N-1) - 1/N + 1/(N+1) - 1/(N+2)] + (11/6) C_A - (2/3) n_f T_F`,
for `N ≥ 2`. -/
theorem moment_pgg {N : ℕ} (hN : 2 ≤ N) :
    (pgg c).moment N =
      2 * c.cA * (-harmonic N + 1 / (N - 1) - 1 / N + 1 / (N + 1) - 1 / (N + 2)) +
        11 / 6 * c.cA - 2 / 3 * c.nF * c.tF := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show ((2 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    KernelForm.moment_natCast_add_one, KernelForm.pairing_pow,
    integral_pgg_regular_mul_pow c n.succ_ne_zero, show 2 + n = n + 1 + 1 by omega]
  simp only [pgg_plusCoeff, pgg_deltaCoeff, harmonic_succ (n + 1)]
  push_cast
  field_simp
  ring

/-! ### Conservation -/

/-- **Quark-number conservation.** The quark-number moment of the non-singlet kernel vanishes,
`M[P_qq](1) = 0`, so evolution preserves the number of quarks minus antiquarks of each
flavour. -/
@[simp]
theorem moment_pqq_one : (pqq c).moment 1 = 0 := by
  rw [show (pqq c).moment 1 = (pqq c).moment ((1 : ℕ) : ℝ) by norm_num, moment_pqq c one_ne_zero,
    harmonic_one]
  norm_num

/-- The momentum moment of the quark-to-quark kernel, `M[P_qq](2) = -(4/3) C_F`. -/
@[simp]
theorem moment_pqq_two : (pqq c).moment 2 = -(4 / 3 * c.cF) := by
  rw [show (pqq c).moment 2 = (pqq c).moment ((2 : ℕ) : ℝ) by norm_num, moment_pqq c two_ne_zero,
    harmonic_two]
  push_cast
  ring

/-- The momentum moment of the gluon-in-quark kernel, `M[P_gq](2) = (4/3) C_F`. -/
@[simp]
theorem moment_pgq_two : (pgq c).moment 2 = 4 / 3 * c.cF := by
  rw [moment_pgq c one_lt_two]
  ring

/-- The momentum moment of the singlet quark-in-gluon kernel, `M[2 n_f P_qg](2) = (2/3) n_f T_F`.
-/
@[simp]
theorem moment_pqgSinglet_two : (pqgSinglet c).moment 2 = 2 / 3 * c.nF * c.tF := by
  rw [moment_pqgSinglet c two_pos]
  ring

/-- The momentum moment of the gluon-to-gluon kernel, `M[P_gg](2) = -(2/3) n_f T_F`: the
`C_A` terms cancel between the regular, plus and delta parts. -/
@[simp]
theorem moment_pgg_two : (pgg c).moment 2 = -(2 / 3 * c.nF * c.tF) := by
  rw [show (pgg c).moment 2 = (pgg c).moment ((2 : ℕ) : ℝ) by norm_num, moment_pgg c le_rfl,
    harmonic_two]
  push_cast
  ring

/-- **Momentum conservation in the quark column.** `M[P_qq](2) + M[P_gq](2) = 0`: the momentum
a quark loses to radiated gluons is the momentum they carry. -/
theorem moment_pqq_two_add_moment_pgq_two_eq_zero : (pqq c).moment 2 + (pgq c).moment 2 = 0 := by
  rw [moment_pqq_two, moment_pgq_two]
  ring

/-- **Momentum conservation in the gluon column.** `M[P_gg](2) + M[2 n_f P_qg](2) = 0`: the
momentum a gluon loses to quark-antiquark pairs is the momentum they carry. -/
theorem moment_pgg_two_add_moment_pqgSinglet_two_eq_zero :
    (pgg c).moment 2 + (pqgSinglet c).moment 2 = 0 := by
  rw [moment_pgg_two, moment_pqgSinglet_two]
  ring

/-! ### Ordering of the quark-to-quark moments

At natural indices the quark-to-quark moments decrease strictly: for `C_F > 0`,
`γ_qq(N + 1) < γ_qq(N)` for every `N ≥ 1`, since the step
`-2 C_F (1 / (N + 1) + 1 / (N (N + 1) (N + 2)))` is negative. With `γ_qq(1) = 0` this makes
quark number the only conserved natural moment, and every later moment negative. -/

/-- The step of the quark-to-quark moment between consecutive natural indices `N ≥ 1`:
`γ_qq(N + 1) - γ_qq(N) = -2 C_F (1 / (N + 1) + 1 / (N (N + 1) (N + 2)))`. -/
theorem moment_pqq_add_one_sub_moment_pqq {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) - (pqq c).moment N =
      -(2 * c.cF * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← Nat.cast_add_one, moment_pqq c hN, moment_pqq c N.succ_ne_zero, harmonic_succ]
  push_cast
  field_simp
  ring

/-- For `C_F ≥ 0`, the quark-to-quark moment does not increase between consecutive natural
indices `N ≥ 1`: `γ_qq(N + 1) ≤ γ_qq(N)`. -/
theorem moment_pqq_add_one_le (hc : 0 ≤ c.cF) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) ≤ (pqq c).moment N := by
  have h := moment_pqq_add_one_sub_moment_pqq c hN
  have hp : 0 ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by positivity
  linarith [mul_nonneg hc hp]

/-- For `C_F > 0`, the quark-to-quark moment decreases strictly between consecutive natural
indices `N ≥ 1`: `γ_qq(N + 1) < γ_qq(N)`. -/
theorem moment_pqq_add_one_lt (hc : 0 < c.cF) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) < (pqq c).moment N := by
  have h := moment_pqq_add_one_sub_moment_pqq c hN
  have hp : 0 < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    positivity
  linarith [mul_pos hc hp]

/-- For `C_F > 0`, the quark-to-quark moments `γ_qq(n + 1)` are strictly antitone in `n`. -/
theorem moment_pqq_strictAnti (hc : 0 < c.cF) :
    StrictAnti fun n : ℕ => (pqq c).moment ((n : ℝ) + 1) :=
  strictAnti_nat_of_succ_lt fun n => by
    simpa only [Nat.cast_add_one] using moment_pqq_add_one_lt c hc n.succ_ne_zero

/-- For `C_F ≥ 0`, the quark-to-quark moments `γ_qq(n + 1)` are antitone in `n`. -/
theorem moment_pqq_antitone (hc : 0 ≤ c.cF) :
    Antitone fun n : ℕ => (pqq c).moment ((n : ℝ) + 1) :=
  antitone_nat_of_succ_le fun n => by
    simpa only [Nat.cast_add_one] using moment_pqq_add_one_le c hc n.succ_ne_zero

/-- For `N ≥ 2` the bracket of the closed form `moment_pqq`, the quark-to-quark moment per unit
of `C_F`, is negative: `3/2 - 2 S₁(N) + 1/(N (N+1)) < 0`. -/
private theorem three_div_two_sub_two_mul_harmonic_add_neg {N : ℕ} (hN : 2 ≤ N) :
    3 / 2 - 2 * (harmonic N : ℝ) + 1 / ((N : ℝ) * (N + 1)) < 0 := by
  have hH : (3 / 2 : ℝ) ≤ harmonic N := by
    have h : ((harmonic 2 : ℚ) : ℝ) ≤ harmonic N := Rat.cast_le.2 (TauCeti.harmonic_monotone hN)
    rw [harmonic_two] at h
    push_cast at h
    exact h
  have hN' : (1 : ℝ) ≤ (N : ℝ) * (N + 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have : 1 / ((N : ℝ) * (N + 1)) ≤ 1 := (div_le_one (by linarith)).2 hN'
  linarith

/-- For `C_F > 0`, every quark-to-quark moment at a natural index `N ≥ 2` is negative. -/
theorem moment_pqq_neg (hc : 0 < c.cF) {N : ℕ} (hN : 2 ≤ N) : (pqq c).moment N < 0 := by
  rw [moment_pqq c (by omega)]
  exact mul_neg_of_pos_of_neg hc (three_div_two_sub_two_mul_harmonic_add_neg hN)

/-- For `C_F ≠ 0`, quark number is the only conserved natural moment of `P_qq`: at a natural
index `N ≥ 1`, `γ_qq(N) = 0` if and only if `N = 1`. -/
theorem moment_pqq_eq_zero_iff (hc : c.cF ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment N = 0 ↔ N = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra h1
  rw [moment_pqq c hN] at h
  exact (three_div_two_sub_two_mul_harmonic_add_neg (by omega)).ne
    ((mul_eq_zero.1 h).resolve_left hc)

end Evolution
end Factorization
end QFT
end EpsilonEridani
