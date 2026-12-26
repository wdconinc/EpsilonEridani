/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# Factorisation schemes of parton densities

In a physical scheme a parton density is a density of squared matrix elements and is non-negative.
In any other scheme, such as `MS-bar`, it is obtained from the physical one by a finite
renormalisation, `f'ᵢ(x, μ²) = ∑ⱼ (Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²))(x)`, and need not be non-negative
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`). A `RenormalizationKernel` is a matrix `Z`
of coefficient functionals, and `RenormalizationKernel.transform` is its action on a family of
densities.

A `CoefficientFunctional` is an arbitrary function on test functions, and integrals and plus
distributions are additive only on test functions for which they converge. Additivity and
invertibility of the action of `Z` are therefore stated on a class of densities, as the predicate
`RenormalizationKernel.IsRenormalizationOn`. The class also vanishes above `x = 1` and is stable
under the dilations `f(x) ↦ f(x / r)`, `0 < r ≤ 1`. The action then commutes with these dilations,
as a convolution does (`FactorizationScheme.transform_comp_div`). Additivity alone would admit other
operators, such as `f(x) ↦ x f(x)`, since a functional can tell apart the test functions of
different `x`. Dilations exclude it (`FactorizationScheme.eq_zero_of_transform_eq_mul`).

A `FactorizationScheme` is a class of functions, its `domain`, with an additive map on it that is
the action of a finite renormalisation. Its elements represent the physical densities on which the
scheme is defined, but membership in a `domain` does not by itself make a function a physical
density (`IsPartonDensity`): the domain of the physical scheme, for one, imposes only the upper
support bound `x ≤ 1`. The kernel is not part of the data, since different kernels can act in the
same way on the domain.

The physical scheme itself is `FactorizationScheme.physical`, with `Zᵢⱼ = δᵢⱼ δ(1 - z)` and as its
domain the functions that vanish above `x = 1`.

The kernels act on the momentum fractions `0 < z ≤ 1`, so a change of scheme preserves an upper
bound on the support of the densities, such as `x ≤ 1` (`FactorizationScheme.transform_eq_zero`).
The perturbative expansion of such a change, and the inverse change of the coefficient functions,
are in
`EpsilonEridani.QFT.Factorization.Theorems.Framework.SchemeChange`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Set MeasureTheory
open QFT.Factorization QFT.Factorization.CoefficientFunctional QFT.Factorization.Convolution

/-- A matrix `Zᵢⱼ(μ²)` of coefficient functionals that acts on families of parton densities. That
its action is additive and invertible on the densities at hand is the separate predicate
`RenormalizationKernel.IsRenormalizationOn`. -/
@[ext]
structure RenormalizationKernel (Flavor : Type) where
  /-- The kernel `Zᵢⱼ(μ²)` of the parton `i` in the parton `j`, in the order `i j μ²`. -/
  kernel : Flavor → Flavor → ℝ → CoefficientFunctional
  /-- The kernels only involve the momentum fractions `0 < z ≤ 1`. -/
  dependsOn_kernel : ∀ i j μ2, DependsOn (kernel i j μ2) (Ioc 0 1)
  /-- The kernels are positively homogeneous. -/
  kernel_smul : ∀ i j μ2 (c : ℝ), 0 < c → ∀ φ, kernel i j μ2 (c • φ) = c * kernel i j μ2 φ

namespace RenormalizationKernel

variable {Flavor : Type}

/-- The trivial renormalisation `Zᵢⱼ = δᵢⱼ δ(1 - z)`. -/
protected def id (Flavor : Type) [DecidableEq Flavor] : RenormalizationKernel Flavor where
  kernel i j _ := deltaAtOne (if i = j then 1 else 0)
  dependsOn_kernel _ _ _ _ _ h := dependsOn_deltaAtOne _ fun z hz =>
    h z (by rw [mem_singleton_iff.1 hz]; exact right_mem_Ioc.2 one_pos)
  kernel_smul _ _ _ c _ φ := deltaAtOne_apply_smul _ c φ

@[simp]
theorem kernel_id [DecidableEq Flavor] (i j : Flavor) (μ2 : ℝ) :
    (RenormalizationKernel.id Flavor).kernel i j μ2 = deltaAtOne (if i = j then 1 else 0) :=
  (rfl)

variable [Fintype Flavor] (Z : RenormalizationKernel Flavor)

/-- The action `∑ⱼ Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²)` of `Z` on the family of densities `f`. At each scale it is
the action `Evolution.dglapGenerator` of the matrix of coefficient functionals `Z(μ²)`. -/
def transform (f : Pdf Flavor) : Pdf Flavor := fun i x μ2 =>
  Evolution.dglapGenerator (fun i j => Z.kernel i j μ2) (fun j y => f j y μ2) i x

theorem transform_apply (f : Pdf Flavor) (i : Flavor) (x μ2 : ℝ) :
    Z.transform f i x μ2 = ∑ j, convolve (Z.kernel i j μ2) (fun y => f j y μ2) x :=
  Evolution.dglapGenerator_apply _ _ _ _

/-- **A renormalisation does not extend the support to larger `x`.** The transformed density
vanishes at `x` if the original ones vanish at all fractions `x / z` with `0 < z ≤ 1` and
`x ≤ z`. -/
theorem transform_eq_zero {f : Pdf Flavor} {x μ2 : ℝ}
    (h : ∀ j, ∀ z ∈ Ioc (0 : ℝ) 1, x ≤ z → f j (x / z) μ2 = 0) (i : Flavor) :
    Z.transform f i x μ2 = 0 := by
  rw [transform_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [convolve_def, ← apply_zero_of_smul (Z.kernel_smul i j μ2)]
  refine Z.dependsOn_kernel i j μ2 fun z hz => ?_
  rw [mellinTestFunction_eq_ite]
  split_ifs with hxz
  · rw [h j z hz hxz, zero_div, Pi.zero_apply]
  · rfl

/-- The action of `Z` commutes with positive factors. -/
theorem transform_smul {c : ℝ} (hc : 0 < c) (f : Pdf Flavor) :
    Z.transform (c • f) = c • Z.transform f := by
  ext i x μ2
  simp only [transform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => convolve_const_mul_right (Z.kernel_smul i j μ2 c hc) _ x

@[simp]
theorem transform_zero : Z.transform 0 = 0 := by
  ext i x μ2
  exact Z.transform_eq_zero (fun _ _ _ _ => rfl) i

/-- The trivial renormalisation leaves a family of densities unchanged that vanishes above
`x = 1`. -/
theorem transform_id [DecidableEq Flavor] {f : Pdf Flavor}
    (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) : (RenormalizationKernel.id Flavor).transform f = f := by
  ext i x μ2
  rw [transform_apply]
  rcases le_or_gt x 1 with hx | hx
  · simp [hx]
  · simp [hx, hf i x μ2 hx]

/-- On densities that vanish above `x = 1` the action of `Z` commutes with the dilations
`f(x) ↦ f(x / r)`, `0 < r ≤ 1`, because the kernels only involve the fractions `0 < z ≤ 1`. -/
theorem transform_comp_div {f : Pdf Flavor} (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    Z.transform (fun i x μ2 => f i (x / r) μ2) = fun i x μ2 => Z.transform f i (x / r) μ2 := by
  ext i x μ2
  simp only [transform_apply, convolve_def]
  refine Finset.sum_congr rfl fun j _ => Z.dependsOn_kernel i j μ2 fun z hz => ?_
  rw [mellinTestFunction_eq_ite, mellinTestFunction_eq_ite, div_right_comm x z r]
  split_ifs with h h' h'
  · rfl
  · rw [hf j _ μ2 ((one_lt_div hz.1).2 (not_le.1 h')), zero_div]
  · have hx : x ≤ x / r := le_div_self (hz.1.trans (not_le.1 h)).le hr.1 hr.2
    exact absurd (hx.trans h') h
  · rfl

/-- The kernel `Z` is a finite renormalisation of the class `S` of densities: its action on `S` is
additive and is undone by that of another kernel. The class vanishes above `x = 1` and is stable
under dilations, with which the action therefore commutes. -/
structure IsRenormalizationOn (S : AddSubmonoid (Pdf Flavor)) : Prop where
  /-- The densities in `S` vanish above `x = 1`. -/
  eq_zero_of_one_lt : ∀ f ∈ S, ∀ i x μ2, 1 < x → f i x μ2 = 0
  /-- The class `S` is stable under the dilations `f(x) ↦ f(x / r)` with `0 < r ≤ 1`. -/
  comp_div_mem : ∀ f ∈ S, ∀ r ∈ Ioc (0 : ℝ) 1, (fun i x μ2 => f i (x / r) μ2) ∈ S
  /-- The action on `S` is additive. -/
  transform_add : ∀ f ∈ S, ∀ g ∈ S, Z.transform (f + g) = Z.transform f + Z.transform g
  /-- The action on `S` is undone by that of another kernel. -/
  exists_transform_transform : ∃ Z' : RenormalizationKernel Flavor,
    ∀ f ∈ S, Z'.transform (Z.transform f) = f

variable {Z} in
/-- The renormalised densities determine the original ones. -/
theorem IsRenormalizationOn.transform_injOn {S : AddSubmonoid (Pdf Flavor)}
    (h : Z.IsRenormalizationOn S) : InjOn Z.transform S := by
  obtain ⟨Z', hZ'⟩ := h.exists_transform_transform
  exact LeftInvOn.injOn (f₁' := Z'.transform) hZ'

/-- The trivial renormalisation is a finite renormalisation of every class of functions that vanish
above `x = 1` and is stable under dilations. -/
theorem isRenormalizationOn_id [DecidableEq Flavor] {S : AddSubmonoid (Pdf Flavor)}
    (hS : ∀ f ∈ S, ∀ i x μ2, 1 < x → f i x μ2 = 0)
    (hdiv : ∀ f ∈ S, ∀ r ∈ Ioc (0 : ℝ) 1, (fun i x μ2 => f i (x / r) μ2) ∈ S) :
    (RenormalizationKernel.id Flavor).IsRenormalizationOn S where
  eq_zero_of_one_lt := hS
  comp_div_mem := hdiv
  transform_add f hf g hg := by
    rw [transform_id (hS _ (S.add_mem hf hg)), transform_id (hS f hf), transform_id (hS g hg)]
  exists_transform_transform := ⟨.id Flavor, fun f hf => by simp only [transform_id (hS f hf)]⟩

end RenormalizationKernel

/-- A factorisation scheme: the finite renormalisation that leads to it from the physical scheme, in
which parton densities are densities of squared matrix elements. The scheme is defined for the
functions in `domain`, the representatives of the physical densities on which the change of scheme
is additive and invertible; membership in `domain` alone does not make a function a physical
density (`IsPartonDensity`). -/
structure FactorizationScheme (Flavor : Type) [Fintype Flavor] where
  /-- The functions for which the scheme is defined: representatives of the physical densities.
  Membership alone does not imply the support or non-negativity of a physical density. -/
  domain : AddSubmonoid (Pdf Flavor)
  /-- The densities in the scheme that the change of scheme assigns to the functions in `domain`. -/
  transform : domain →+ Pdf Flavor
  /-- The change of scheme is the action of a finite renormalisation. -/
  exists_kernel : ∃ Z : RenormalizationKernel Flavor, Z.IsRenormalizationOn domain ∧
    ∀ f : domain, transform f = Z.transform f

namespace FactorizationScheme

variable {Flavor : Type} [Fintype Flavor]

/-- Factorisation schemes are equal if they are defined for the same functions and agree on
them. -/
@[ext]
theorem ext {Z Z' : FactorizationScheme Flavor} (hdomain : Z.domain = Z'.domain)
    (htransform : ∀ f (hf : f ∈ Z.domain) (hf' : f ∈ Z'.domain),
      Z.transform ⟨f, hf⟩ = Z'.transform ⟨f, hf'⟩) : Z = Z' := by
  obtain ⟨S, F, _⟩ := Z
  obtain ⟨S', F', _⟩ := Z'
  obtain rfl : S = S' := hdomain
  obtain rfl : F = F' := AddMonoidHom.ext fun f => htransform f f.property f.property
  rfl

section

variable (Z : FactorizationScheme Flavor)

/-- **The densities in any scheme determine the elements of `domain` they come from.** -/
theorem transform_injective : Function.Injective Z.transform := by
  obtain ⟨K, hK, h⟩ := Z.exists_kernel
  intro f g hfg
  rw [h, h] at hfg
  exact Subtype.ext (hK.transform_injOn f.property g.property hfg)

/-- **A change of scheme does not extend the support to larger `x`.** The transformed density
vanishes at `x` if the original ones vanish at all fractions `x / z` with `0 < z ≤ 1` and
`x ≤ z`. -/
theorem transform_eq_zero {f : Z.domain} {x μ2 : ℝ}
    (h : ∀ j, ∀ z ∈ Ioc (0 : ℝ) 1, x ≤ z → f.val j (x / z) μ2 = 0) (i : Flavor) :
    Z.transform f i x μ2 = 0 := by
  obtain ⟨K, -, hK⟩ := Z.exists_kernel
  rw [hK, K.transform_eq_zero h]

/-- A change of scheme commutes with positive factors. -/
theorem transform_smul {c : ℝ} (hc : 0 < c) (f : Z.domain) (hf : c • f.val ∈ Z.domain) :
    Z.transform ⟨c • f.val, hf⟩ = c • Z.transform f := by
  obtain ⟨K, -, hK⟩ := Z.exists_kernel
  rw [hK, hK, K.transform_smul hc]

theorem comp_div_mem_domain (f : Z.domain) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (fun i x μ2 => f.val i (x / r) μ2) ∈ Z.domain := by
  obtain ⟨K, h, -⟩ := Z.exists_kernel
  exact h.comp_div_mem f f.property r hr

/-- **A change of scheme commutes with dilations**, as a convolution in the momentum fraction
does. -/
theorem transform_comp_div (f : Z.domain) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Z.transform ⟨_, Z.comp_div_mem_domain f hr⟩ = fun i x μ2 => Z.transform f i (x / r) μ2 := by
  obtain ⟨K, h, hK⟩ := Z.exists_kernel
  rw [hK, hK, K.transform_comp_div (h.eq_zero_of_one_lt f f.property) hr]

/-- The multiplication `f(x) ↦ x f(x)`, which is not a convolution, is not a change of scheme: it
is one only on functions that vanish at every `x ≠ 0`. -/
theorem eq_zero_of_transform_eq_mul
    (h : ∀ (f : Z.domain) i x μ2, Z.transform f i x μ2 = x * f.val i x μ2) (f : Z.domain)
    (i : Flavor) {x : ℝ} (hx : x ≠ 0) (μ2 : ℝ) : f.val i x μ2 = 0 := by
  have h2 := congr_fun₃ (Z.transform_comp_div f (r := 1 / 2) (by norm_num)) i (x / 2) μ2
  have hx2 : x / 2 / (1 / 2) = x := by ring
  simp only [h, hx2] at h2
  exact (mul_eq_zero.1 (by linarith : x * f.val i x μ2 = 0)).resolve_left hx

end

/-- The factorisation scheme of a finite renormalisation of the densities in `S`. -/
def ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) : FactorizationScheme Flavor where
  domain := S
  transform :=
    { toFun f := K.transform f
      map_zero' := K.transform_zero
      map_add' f g := h.transform_add f f.property g g.property }
  exists_kernel := ⟨K, h, fun _ => rfl⟩

@[simp]
theorem domain_ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) : (ofKernel K S h).domain = S := (rfl)

@[simp]
theorem transform_ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) (f : (ofKernel K S h).domain) :
    (ofKernel K S h).transform f = K.transform f := (rfl)

variable [DecidableEq Flavor]

variable (Flavor) in
/-- The physical scheme: the trivial renormalisation of the functions that vanish above `x = 1`.
Its domain imposes only that upper support bound: in particular it does not require the
non-negativity of a physical density. -/
def physical : FactorizationScheme Flavor :=
  ofKernel (.id Flavor)
    { carrier := {f | ∀ i x μ2, 1 < x → f i x μ2 = 0}
      add_mem' := fun hf hg i x μ2 hx => by simp [hf i x μ2 hx, hg i x μ2 hx]
      zero_mem' := fun _ _ _ _ => rfl }
    (RenormalizationKernel.isRenormalizationOn_id (fun _ hf => hf) fun _ hf r hr i x μ2 hx =>
      hf i _ μ2 (hx.trans_le (le_div_self (one_pos.trans hx).le hr.1 hr.2)))

@[simp]
theorem mem_domain_physical_iff {f : Pdf Flavor} :
    f ∈ (physical Flavor).domain ↔ ∀ i x μ2, 1 < x → f i x μ2 = 0 := Iff.rfl

/-- The physical scheme leaves the functions in its domain unchanged. -/
@[simp]
theorem transform_physical (f : (physical Flavor).domain) : (physical Flavor).transform f = f :=
  RenormalizationKernel.transform_id (mem_domain_physical_iff.1 f.property)

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
