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
invertibility of the action of `Z` are therefore stated on a given class of densities, as the
predicate `RenormalizationKernel.IsRenormalizationOn`. A kernel alone does not imply them. The
additivity is that of the functionals `Zᵢⱼ(μ²)`, on one space of test functions for all momentum
fractions `x` (`RenormalizationKernel.IsAdditiveOn`). Additivity at each `x` separately would admit
operators that are not convolutions, since a functional that is not additive can read off `x` from
the support of the test function. A `FactorizationScheme` is a class of functions, its `domain`,
with an additive map on it that is the action of a finite renormalisation. Its elements represent
the physical densities on which the scheme is defined, but membership in a `domain` does not by
itself make a function a physical density (`IsPartonDensity`): the domain of the physical scheme,
for one, imposes only the upper support bound `x ≤ 1`. The kernel is not part of the data, since
different kernels can act in the same way on the domain.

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

/-- The kernel `Z` is additive on the densities in `S`: each functional `Zᵢⱼ(μ²)` is additive on a
space of test functions that contains those of the densities in `S` at all momentum fractions `x`.
The space does not depend on `x`, so that the action of `Z` is the convolution with one additive
functional. -/
def IsAdditiveOn (S : Set (Pdf Flavor)) : Prop :=
  ∀ i j μ2, ∃ V : AddSubmonoid (ℝ → ℝ),
    (∀ φ ∈ V, ∀ ψ ∈ V, Z.kernel i j μ2 (φ + ψ) = Z.kernel i j μ2 φ + Z.kernel i j μ2 ψ) ∧
      ∀ f ∈ S, ∀ x, mellinTestFunction (fun y => f j y μ2) x ∈ V

omit [Fintype Flavor] in
theorem isAdditiveOn_iff {S : Set (Pdf Flavor)} : Z.IsAdditiveOn S ↔
    ∀ i j μ2, ∃ V : AddSubmonoid (ℝ → ℝ),
      (∀ φ ∈ V, ∀ ψ ∈ V, Z.kernel i j μ2 (φ + ψ) = Z.kernel i j μ2 φ + Z.kernel i j μ2 ψ) ∧
        ∀ f ∈ S, ∀ x, mellinTestFunction (fun y => f j y μ2) x ∈ V := Iff.rfl

variable {Z} in
omit [Fintype Flavor] in
theorem IsAdditiveOn.mono {S S' : Set (Pdf Flavor)} (h : Z.IsAdditiveOn S') (hS : S ⊆ S') :
    Z.IsAdditiveOn S := fun i j μ2 =>
  (h i j μ2).imp fun _ hV => ⟨hV.1, fun f hf => hV.2 f (hS hf)⟩

variable {Z} in
/-- The action of a kernel that is additive on `S` is additive on `S`. -/
theorem IsAdditiveOn.transform_add {S : Set (Pdf Flavor)} (h : Z.IsAdditiveOn S) {f g : Pdf Flavor}
    (hf : f ∈ S) (hg : g ∈ S) : Z.transform (f + g) = Z.transform f + Z.transform g := by
  ext i x μ2
  simp only [Pi.add_apply, transform_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨V, hV, hmem⟩ := h i j μ2
  exact convolve_add_right hV (hmem f hf x) (hmem g hg x)

/-- The kernel `Z` is a finite renormalisation of the class `S` of densities: it is additive on
`S`, and the action of another kernel, additive on the renormalised densities, undoes it. -/
structure IsRenormalizationOn (S : AddSubmonoid (Pdf Flavor)) : Prop where
  /-- The kernel is additive on `S`. -/
  isAdditiveOn : Z.IsAdditiveOn S
  /-- The action on `S` is undone by that of another kernel. -/
  exists_transform_transform : ∃ Z' : RenormalizationKernel Flavor,
    Z'.IsAdditiveOn (Z.transform '' S) ∧ ∀ f ∈ S, Z'.transform (Z.transform f) = f

variable {Z} in
/-- The renormalised densities determine the original ones. -/
theorem IsRenormalizationOn.transform_injOn {S : AddSubmonoid (Pdf Flavor)}
    (h : Z.IsRenormalizationOn S) : InjOn Z.transform S := by
  obtain ⟨Z', -, hZ'⟩ := h.exists_transform_transform
  exact LeftInvOn.injOn (f₁' := Z'.transform) hZ'

omit [Fintype Flavor] in
/-- The trivial renormalisation is additive on all densities. -/
theorem isAdditiveOn_id [DecidableEq Flavor] (S : Set (Pdf Flavor)) :
    (RenormalizationKernel.id Flavor).IsAdditiveOn S := fun i j μ2 =>
  ⟨⊤, fun φ _ ψ _ => by simp [mul_add], fun _ _ _ => AddSubmonoid.mem_top _⟩

/-- The trivial renormalisation is a finite renormalisation of the functions that vanish above
`x = 1`. -/
theorem isRenormalizationOn_id [DecidableEq Flavor] {S : AddSubmonoid (Pdf Flavor)}
    (hS : ∀ f ∈ S, ∀ i x μ2, 1 < x → f i x μ2 = 0) :
    (RenormalizationKernel.id Flavor).IsRenormalizationOn S where
  isAdditiveOn := isAdditiveOn_id _
  exists_transform_transform :=
    ⟨.id Flavor, isAdditiveOn_id _, fun f hf => by simp only [transform_id (hS f hf)]⟩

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

end

/-- The factorisation scheme of a finite renormalisation of the densities in `S`. -/
def ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) : FactorizationScheme Flavor where
  domain := S
  transform :=
    { toFun f := K.transform f
      map_zero' := K.transform_zero
      map_add' f g := h.isAdditiveOn.transform_add f.property g.property }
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
    (RenormalizationKernel.isRenormalizationOn_id fun _ hf => hf)

@[simp]
theorem mem_domain_physical_iff {f : Pdf Flavor} :
    f ∈ (physical Flavor).domain ↔ ∀ i x μ2, 1 < x → f i x μ2 = 0 := Iff.rfl

/-- The physical scheme leaves the functions in its domain unchanged. -/
@[simp]
theorem transform_physical (f : (physical Flavor).domain) : (physical Flavor).transform f = f :=
  RenormalizationKernel.transform_id (mem_domain_physical_iff.1 f.property)

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
