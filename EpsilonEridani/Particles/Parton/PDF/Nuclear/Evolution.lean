/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.MulExtensions

/-!
# The difference theorem for the evolution of nuclear parton densities

If the densities of a nucleus and of the free nucleon evolve with the same collinear kernels and
coupling, then the nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same evolution
equation. That the two targets share their kernels is a hypothesis, not a result of this file (see
*Scope of the statements*).

The per-nucleon densities `f_i^A` are those of `NuclearPdf`. The kernels are a matrix `C` of
coefficient functionals, and the equation is `IsDGLAPGeneratorLogScaleEquation C αs`, imposed on
momentum fractions in `(0, 1]`. For a nucleus it is imposed in the per-nucleus variable
`x_A = x / A`, through `NuclearPdf.perNucleus`.

* **The equation in the per-nucleon variable.** In the per-nucleon momentum fraction `x ∈ (0, A]` it
  reads `∂f_i^A(x, Q²) / ∂ log Q² = (αs / 2π) ∑_j ⟨C_ij, z ↦ f_j^A(x / z, Q²) / z⟩`
  (`isDGLAPGeneratorLogScaleEquation_perNucleus_iff`). The mass number enters only through the
  support of the density. The reason is that a kernel only sees the ratio `z` of momentum
  fractions, so it does not see the rescaling `x ↦ x / A`. Accordingly the free-nucleon densities,
  extended by zero to `(0, A]` (`ofFreeNucleon`), solve the equation of the nucleus exactly when
  they solve their own (`isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff`).
* **The difference theorem.** The nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same
  equation (`isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon`, and for the
  leading-order kernels
  `isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon`). This is the
  sense in which nuclear effects evolve: the kernels act on densities, and the ratio
  `f_i^A / f_i^N` is a quotient of solutions rather than a solution.

## Scope of the statements

That the nucleus and the free nucleon evolve with one matrix `C` and one coupling is assumed in the
difference theorem. It is the content of leading-twist collinear factorisation, in which the
kernels come from the splitting of partons without reference to the target. This file does not
prove it, so it does not establish that the kernels are independent of the target. Corrections
suppressed by powers of `1 / Q²` do depend on the target; they are the remainder neglected by the
assumption, and the equation does not describe them.

The difference theorem needs the kernels to act linearly on the densities, which for kernels with
plus distributions holds where the defining integrals converge; this is an explicit hypothesis. For
the leading-order kernels it reduces to convergence of the integral of `[1 / (1 - z)]₊` in the
convolution, for both families, at the per-nucleon momentum fractions `x ≤ 1`.

The theorem is about the equation alone. That a modification absent at one scale is absent at every
scale needs in addition the uniqueness of the solutions of the evolution equation with given initial
densities, which is not proved here.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413, §2.
* R. Abdul Khalek, R. Gauld, T. Giani, E. R. Nocera, T. R. Rabemananjara and J. Rojo,
  *nNNPDF3.0: evidence for a modified partonic structure in heavy nuclei*, Eur. Phys. J. C
  **82** (2022) 507.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set
open QFT.Factorization QFT.Factorization.Evolution QFT.Factorization.Convolution

variable {Flavor : Type} {nuc : Nucleus}

/-! ### The evolution equation in the per-nucleon momentum fraction -/

/-- The collinear test function of the per-nucleus densities at `x_A`, in terms of the per-nucleon
densities at `x = A x_A`: it is `z ↦ A ^ 2 * (f_i^A(x / z, Q²) / z)`. -/
theorem mellinTestFunction_perNucleus (f : NuclearPdf nuc Flavor) (i : Flavor) (Q2 : ℝ) {xA : ℝ}
    (hxA : 0 < xA) :
    mellinTestFunction (fun w => f.perNucleus i w Q2) xA =
      (nuc.massNumber : ℝ) ^ 2 • fun z => f.perNucleon i (nuc.massNumber * xA / z) Q2 / z := by
  simp only [perNucleus_apply]
  exact mellinTestFunction_const_mul_comp_mul nuc.cast_massNumber_pos
    (fun y hy => f.perNucleon_eq_zero_of_notMem i y Q2 hy) _ hxA

/-- The collinear test function of the free-nucleon densities in the variables of the nucleus `nuc`,
at `x_A`, is `A ^ 2` times that of the free-nucleon densities themselves at `x = A x_A`. -/
theorem mellinTestFunction_perNucleus_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (i : Flavor) (Q2 : ℝ) {xA : ℝ}
    (hxA : 0 < xA) :
    mellinTestFunction (fun w => (ofFreeNucleon nuc fN hfN).perNucleus i w Q2) xA =
      (nuc.massNumber : ℝ) ^ 2 • mellinTestFunction (fun w => fN i w Q2) (nuc.massNumber * xA) := by
  have h := mellinTestFunction_const_mul_comp_mul one_pos (fun y hy => hfN i y Q2 hy) 1
    (mul_pos nuc.cast_massNumber_pos hxA)
  simp only [one_mul, one_smul] at h
  rw [mellinTestFunction_perNucleus _ _ _ hxA, ofFreeNucleon_perNucleon, h]

section Equation

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}

/-- The momentum fractions `A x_A` with `x_A ∈ (0, 1]` are the `x ∈ (0, A]`. -/
private lemma forall_mem_Ioc_mul_massNumber_iff (nuc : Nucleus) {p : ℝ → Prop} :
    (∀ xA ∈ Ioc (0 : ℝ) 1, p (nuc.massNumber * xA)) ↔ ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, p x := by
  simpa only [image_mul_left_Ioc (nuc.cast_massNumber_pos (α := ℝ)), mul_zero, mul_one] using
    (forall_mem_image (f := ((nuc.massNumber : ℝ) * ·)) (s := Ioc 0 1) (p := p)).symm

/-- **The evolution equation in the per-nucleon momentum fraction.** For positively homogeneous
kernels, as all kernels in normal form are, the per-nucleus densities solve the evolution equation
on `x_A ∈ (0, 1]` exactly when the per-nucleon densities satisfy, at every `x ∈ (0, A]`,

`∂f_i^A(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) ∑_j ⟨C_ij, z ↦ f_j^A(x / z, Q²) / z⟩`.

The right-hand side does not mention the nucleus: the mass number is only the end of the support
of `f^A`. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_iff (f : NuclearPdf nuc Flavor)
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) :
    IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus ↔
      ∀ i, ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, ∀ τ,
        HasDerivAt (fun s => f.perNucleon i x (Real.exp s))
          (αs (Real.exp τ) / (2 * Real.pi) *
            ∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) τ := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hA2 : (0 : ℝ) < (nuc.massNumber : ℝ) ^ 2 := by positivity
  -- The convolution at `x_A` in the per-nucleus variable, written in the per-nucleon one.
  have hconv (i j : Flavor) {xA : ℝ} (hxA : 0 < xA) (Q2 : ℝ) :
      CoefficientFunctional.convolve (C i j) (fun w => f.perNucleus j w Q2) xA =
        (nuc.massNumber : ℝ) ^ 2 *
          C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) Q2 / z := by
    rw [CoefficientFunctional.convolve_def, f.mellinTestFunction_perNucleus j Q2 hxA,
      hsmul i j _ hA2]
  have hrhs (i : Flavor) {xA : ℝ} (hxA : 0 < xA) (τ : ℝ) :
      dglapGeneratorRhsLogScale C αs f.perNucleus i xA τ =
        (nuc.massNumber : ℝ) ^ 2 * (αs (Real.exp τ) / (2 * Real.pi) *
          ∑ j, C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) (Real.exp τ) / z) := by
    simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply, hconv i _ hxA,
      ← Finset.mul_sum]
    ring
  simp only [isDGLAPGeneratorLogScaleEquation_iff, ← forall_mem_Ioc_mul_massNumber_iff nuc]
  refine forall_congr' fun i => forall₃_congr fun xA hxA τ => ?_
  simp only [hrhs i hxA.1, perNucleus_apply, hasDerivAt_const_mul_const_mul_iff hA2.ne']

/-- **The free nucleon evolves in the variables of a nucleus as it does in its own.** For kernels
that depend only on the values of the test function on `(-∞, 1]` and are positively homogeneous,
the free-nucleon densities, read as densities of the nucleus `nuc`, solve the evolution equation
exactly when the free-nucleon densities themselves do. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) :
    IsDGLAPGeneratorLogScaleEquation C αs (ofFreeNucleon nuc fN hfN).perNucleus ↔
      IsDGLAPGeneratorLogScaleEquation C αs fN := by
  -- The free nucleon is a nucleus with `A = 1`, so both sides are the per-nucleon equation of
  -- `fN`, on `(0, A]` and on `(0, 1]`.
  have hp := isDGLAPGeneratorLogScaleEquation_perNucleus_iff (αs := αs)
    (ofFreeNucleon Nucleus.proton fN hfN) hsmul
  simp only [perNucleus_ofFreeNucleon_proton, ofFreeNucleon_perNucleon, Nucleus.proton_massNumber,
    Nat.cast_one] at hp
  rw [isDGLAPGeneratorLogScaleEquation_perNucleus_iff _ hsmul, hp]
  simp only [ofFreeNucleon_perNucleon]
  refine forall_congr' fun i => ⟨fun h x hx => h x ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩,
    fun h x hx τ => ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · exact h x ⟨hx.1, h1⟩ τ
  · -- Beyond `x = 1` both sides of the equation vanish: for `z ≤ 1` the parent momentum fraction
    -- `x / z` is outside the support `(0, 1]`.
    have h0 (j : Flavor) : C i j (fun z => fN j (x / z) (Real.exp τ) / z) = 0 := by
      refine (hC i j fun z hz => ?_).trans (CoefficientFunctional.apply_zero_of_smul (hsmul i j))
      have hzx : 1 * z < x := (one_mul z).trans_lt (lt_of_le_of_lt hz h1)
      rw [hfN j _ _ (div_notMem_Ioc_of_mul_lt hx.1 hzx), zero_div, Pi.zero_apply]
    simp only [h0, Finset.sum_const_zero, mul_zero, hfN i x _ fun h => h1.not_ge h.2]
    exact hasDerivAt_const τ 0

/-- **The difference theorem.** If the densities of a nucleus and of the free nucleon evolve with
the same kernels `C` and coupling, then so does the nuclear modification `δf_i^A = f_i^A - f_i^N`,
with `f_i^N` extended by zero above `x = 1`. The kernels depend only on the values of the test
function on `(-∞, 1]`, are positively homogeneous, and are subtractive on the test functions of
the two families at the momentum fractions `x = A x_A ≤ 1`, where the free nucleon has partons. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs fN)
    (hsub : ∀ i j, ∀ xA ∈ Ioc (0 : ℝ) 1, nuc.massNumber * xA ≤ 1 → ∀ τ,
      C i j (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA - mellinTestFunction
          (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA) =
        C i j (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA) -
          C i j (mellinTestFunction
            (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA)) :
    IsDGLAPGeneratorLogScaleEquation C αs (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  rw [perNucleus_sub]
  refine hf.sub ((isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff hfN hC hsmul).mpr
    hN) fun i j xA hxA τ => ?_
  rcases le_or_gt (nuc.massNumber * xA) 1 with h1 | h1
  · exact hsub i j xA hxA h1 τ
  · -- For `A x_A > 1` the test function of the free nucleon vanishes on `(-∞, 1]`.
    have h0 : ∀ z ∈ Iic (1 : ℝ), mellinTestFunction
        (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA z = 0 := fun z hz => by
      rw [mellinTestFunction_perNucleus_ofFreeNucleon hfN j _ hxA.1, Pi.smul_apply,
        mellinTestFunction_of_lt _ (lt_of_le_of_lt hz h1), smul_zero]
    rw [(hC i j h0).trans (CoefficientFunctional.apply_zero_of_smul (hsmul i j)), sub_zero]
    exact hC i j fun z hz => by rw [Pi.sub_apply, h0 z hz, sub_zero]

end Equation

/-! ### The difference theorem for the leading-order kernels -/

/-- **The difference theorem at leading order.** If the densities of a nucleus and of the free
nucleon evolve with the leading-order kernels and the same coupling, then so does the nuclear
modification `δf_i^A = f_i^A - f_i^N`. The hypotheses are that the integral of the plus distribution
`[1 / (1 - z)]₊` in the convolution converges for both families, at every per-nucleon momentum
fraction `0 < x ≤ 1`, that is `A x_A ≤ 1` for the nucleus, and every scale; the remaining integrals
then converge as well. Convergence is not required at the momentum fractions `1 < x ≤ A`. The
integrals at `x ≤ 1` still involve the nuclear densities there, and `hf` contains the evolution
equation there. -/
theorem isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon
    [Fintype Flavor] [DecidableEq Flavor] (c : QFT.QCD.ColorFactors) {αs : RunningCoupling}
    {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN)
    (hfi : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, nuc.massNumber * xA ≤ 1 → ∀ τ,
      IntervalIntegrable (fun z => (1 - z)⁻¹ *
        (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA z -
          f.perNucleus j xA (Real.exp τ))) volume 0 1)
    (hNi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => fN j w (Real.exp τ)) x z - fN j x (Real.exp τ))) volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs
      (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  refine isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon hfN
    (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
    (fun i j a _ => loKernelMatrix_apply_smul c i j a) hf hN fun i j xA hxA h1 τ =>
      loKernelMatrix_apply_mellinTestFunction_sub c i j hxA (hfi j xA hxA h1 τ) ?_
  rw [mellinTestFunction_perNucleus_ofFreeNucleon hfN j _ hxA.1, perNucleus_apply,
    ofFreeNucleon_perNucleon]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ((hNi j _ ⟨mul_pos nuc.cast_massNumber_pos hxA.1, h1⟩ τ).const_mul
    ((nuc.massNumber : ℝ) ^ 2)).congr fun z _ => ?_
  ring

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
