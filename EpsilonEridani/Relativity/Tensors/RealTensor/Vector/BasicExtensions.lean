/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.Basic

/-!
# Extensions of the basic API of Lorentz vectors

* Component lemmas for `Physlib`'s constructor `Lorentz.Vector.ofTemporalComponent`: the time
  component and spatial part of a purely temporal vector `t e₀`, and the spatial part of a
  difference (`spatialPart_sub`). They describe the equal-time projection
  `v - ofTemporalComponent v.timeComponent` of a vector `v`, which has vanishing time component
  (`timeComponent_sub_ofTemporalComponent_timeComponent`) and the spatial part of `v`
  (`spatialPart_sub_ofTemporalComponent`).

* The additivity of the time component and of the spatial part, `(u + v)⁰ = u⁰ + v⁰` and
  `(u + v).spatialPart = u.spatialPart + v.spatialPart` (`timeComponent_add`, `spatialPart_add`),
  and their behaviour under negation (`timeComponent_neg`, `spatialPart_neg`);
  the closure of collinearity under sums, `(u + v).spatialPart = (a + b) • n` when
  `u.spatialPart = a • n` and `v.spatialPart = b • n`
  (`spatialPart_add_eq_smul_of_spatialPart_eq_smul`); and the component `⟪v.spatialPart, n⟫ = a`
  along a unit vector `n` of the spatial part `a • n` of a four-vector
  (`inner_spatialPart_eq_of_spatialPart_eq_smul`).

* Component lemmas for `Physlib`'s constructor `Lorentz.Vector.ofSpatialComponent`: a purely
  spatial vector has vanishing time component (`timeComponent_ofSpatialComponent`) and spatial
  part `s` (`spatialPart_ofSpatialComponent`). Physlib's continuous linear map `spatialCLM`
  evaluates to `spatialPart` (`spatialCLM_apply`).

* The spatial part is `ℝ`-linear: with `spatialPart_add` and `spatialPart_sub`, also
  `spatialPart_smul`, so the spatial part of a combination such as `(p + p') / 2` is the same
  combination of those of `p` and `p'`.

* The vector `ofTimeAndSpatial x s` has time component `x` and spatial part `s`
  (`timeComponent_ofTimeAndSpatial_eq`, `spatialPart_ofTimeAndSpatial_eq`). It is assembled from
  Physlib's `ofTemporalComponent` and `ofSpatialComponent`, and every vector arises this way from
  its own time component and spatial part (`ofTimeAndSpatial_timeComponent_spatialPart_eq`);
  with no spatial part it is `x e₀` (`ofTimeAndSpatial_zero_right`).
  Its Minkowski product is `minkowskiProduct_ofTimeAndSpatial_eq` in
  `EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions`. It gives
  explicit configurations, such as light-cone frames, in any spacetime with at least two spatial
  dimensions. The constructor is jointly continuous
  (`EpsilonEridani.continuous_uncurry_ofTimeAndSpatial`).

* The standard basis of four-dimensional Minkowski space indexed by `Fin 4`,
  `Lorentz.Vector.basisFin4 = basis.reindex finSumFinEquiv`, with `e₀` the time direction, and its
  vectors `basisFin4_apply_zero`, …, `basisFin4_apply_three`. The volume form of
  `EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm` is minus the
  determinant in this basis. The definition and its `_apply_*` lemmas mirror, for real Lorentz
  vectors, Physlib's `Lorentz.ComplexVector.basisFin4` and its `_apply_*` lemmas in
  `Physlib.Relativity.Tensors.ComplexTensor.Vector.Basic`.

* The dimension of the space of Lorentz vectors, `finrank ℝ (Vector d) = 1 + d`
  (`finrank_eq`), the size of the index type of `Lorentz.Vector.basis`.
-/

public section

noncomputable section

namespace Lorentz
namespace Vector

open scoped InnerProductSpace

/-- The purely temporal vector `ofTemporalComponent t = t e₀` has time component `t`. -/
@[simp]
lemma timeComponent_ofTemporalComponent {d : ℕ} (t : ℝ) :
    (ofTemporalComponent t : Vector d).timeComponent = t := by
  simp [ofTemporalComponent, basis_apply]

/-- The purely temporal vector `ofTemporalComponent t = t e₀` has vanishing spatial part. -/
@[simp]
lemma spatialPart_ofTemporalComponent {d : ℕ} (t : ℝ) :
    (ofTemporalComponent t : Vector d).spatialPart = 0 := by
  ext i
  simp [ofTemporalComponent, basis_apply]

/-- The purely spatial vector `ofSpatialComponent s` has vanishing time component. -/
@[simp]
lemma timeComponent_ofSpatialComponent {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    (ofSpatialComponent s : Vector d).timeComponent = 0 := by
  simp [ofSpatialComponent, apply_sum, basis_apply]

/-- The purely spatial vector `ofSpatialComponent s` has spatial part `s`. -/
@[simp]
lemma spatialPart_ofSpatialComponent {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    (ofSpatialComponent s : Vector d).spatialPart = s := by
  ext i
  simp [ofSpatialComponent, apply_sum, basis_apply]

/-- Physlib's continuous linear map `spatialCLM` is the spatial part. -/
@[simp]
lemma spatialCLM_apply {d : ℕ} (v : Vector d) : spatialCLM d v = v.spatialPart := by
  ext i
  exact spatialCLM_apply_eq_spatialPart v i

/-- The spatial part of a difference is the difference of the spatial parts.

This is not a `@[simp]` lemma: the reducible `spatialPart` head unfolds to a componentwise
expression, which `apply_sub` already rewrites, so the simp-normal-form linter rejects it. -/
lemma spatialPart_sub {d : ℕ} (v w : Vector d) :
    (v - w).spatialPart = v.spatialPart - w.spatialPart := by
  ext i
  simp

/-- The spatial part of a scalar multiple is the multiple of the spatial part.

This is not a `@[simp]` lemma, for the same reason as `spatialPart_sub`. -/
lemma spatialPart_smul {d : ℕ} (c : ℝ) (v : Vector d) :
    (c • v).spatialPart = c • v.spatialPart := by
  ext i
  simp

/-- The equal-time projection `v - v⁰ e₀` has vanishing time component.

This is not a `@[simp]` lemma: `simp` proves it from `apply_sub` and
`timeComponent_ofTemporalComponent`. -/
lemma timeComponent_sub_ofTemporalComponent_timeComponent {d : ℕ} (v : Vector d) :
    (v - ofTemporalComponent v.timeComponent).timeComponent = 0 := by
  simp

/-- Subtracting a purely temporal vector `t e₀` does not change the spatial part. -/
@[simp]
lemma spatialPart_sub_ofTemporalComponent {d : ℕ} (v : Vector d) (t : ℝ) :
    (v - ofTemporalComponent t).spatialPart = v.spatialPart := by
  simp [spatialPart_sub]

/-- The time component of a sum is the sum of the time components.

This is not a `@[simp]` lemma: the reducible `timeComponent` head unfolds to a component, which
`apply_add` already rewrites. -/
lemma timeComponent_add {d : ℕ} (u v : Vector d) :
    (u + v).timeComponent = u.timeComponent + v.timeComponent :=
  apply_add u v (Sum.inl 0)

/-- The spatial part of a sum is the sum of the spatial parts.

This is not a `@[simp]` lemma, for the reason given at `spatialPart_sub`. -/
lemma spatialPart_add {d : ℕ} (u v : Vector d) :
    (u + v).spatialPart = u.spatialPart + v.spatialPart := by
  ext i
  simp

/-- The time component of a negated vector is the negated time component.

This is not a `@[simp]` lemma: the reducible `timeComponent` head unfolds to a component, which
`neg_apply` already rewrites. -/
lemma timeComponent_neg {d : ℕ} (v : Vector d) : (-v).timeComponent = -v.timeComponent :=
  neg_apply v (Sum.inl 0)

/-- The spatial part of a negated vector is the negated spatial part.

This is not a `@[simp]` lemma, for the reason given at `spatialPart_sub`. -/
lemma spatialPart_neg {d : ℕ} (v : Vector d) : (-v).spatialPart = -v.spatialPart := by
  ext i
  simp

/-- Negating a past timelike vector makes it future timelike. -/
theorem _root_.EpsilonEridani.norm_spatialPart_neg_lt_timeComponent
    {d : ℕ} {p : Vector d} (hp : ‖p.spatialPart‖ < -p.timeComponent) :
    ‖(-p).spatialPart‖ < (-p).timeComponent := by
  simpa only [spatialPart_neg, norm_neg, timeComponent_neg] using hp

/-- A timelike vector or its negation lies in the future time cone. -/
theorem _root_.EpsilonEridani.norm_spatialPart_lt_timeComponent_or_neg
    {d : ℕ} {p : Vector d} (hp : ‖p.spatialPart‖ < |p.timeComponent|) :
    ‖p.spatialPart‖ < p.timeComponent ∨ ‖(-p).spatialPart‖ < (-p).timeComponent := by
  rcases le_or_gt 0 p.timeComponent with h | h
  · exact Or.inl (by simpa only [abs_of_nonneg h] using hp)
  · exact Or.inr (EpsilonEridani.norm_spatialPart_neg_lt_timeComponent
      (by simpa only [abs_of_neg h] using hp))

/-- The spatial part of a sum of four-vectors whose spatial parts lie along `n` lies along `n`
too: if `u.spatialPart = a • n` and `v.spatialPart = b • n`, then
`(u + v).spatialPart = (a + b) • n`. -/
theorem spatialPart_add_eq_smul_of_spatialPart_eq_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hu : u.spatialPart = a • n)
    (hv : v.spatialPart = b • n) : (u + v).spatialPart = (a + b) • n := by
  rw [spatialPart_add, hu, hv, add_smul]

/-- The component along a unit vector `n` of a spatial part `a • n` is `a`. -/
theorem inner_spatialPart_eq_of_spatialPart_eq_smul {d : ℕ} {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ} (hv : v.spatialPart = a • n) :
    ⟪v.spatialPart, n⟫_ℝ = a := by
  rw [hv, real_inner_smul_self_left, hn, mul_one, mul_one]

/-- The vector with time component `x` and spatial part `s`, assembled from Physlib's
`ofTemporalComponent` and `ofSpatialComponent`. -/
def ofTimeAndSpatial {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) : Vector d :=
  ofTemporalComponent x + ofSpatialComponent s

lemma ofTimeAndSpatial_def {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    ofTimeAndSpatial x s = ofTemporalComponent x + ofSpatialComponent s := (rfl)

/-- The Lorentz vector constructor is jointly continuous in its time and spatial components. -/
@[fun_prop]
theorem _root_.EpsilonEridani.continuous_uncurry_ofTimeAndSpatial {d : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ofTimeAndSpatial p.1 p.2) := by
  simp only [ofTimeAndSpatial_def]
  fun_prop

@[simp]
lemma timeComponent_ofTimeAndSpatial_eq {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    (ofTimeAndSpatial x s).timeComponent = x := by
  simp [ofTimeAndSpatial_def, ofTemporalComponent, ofSpatialComponent, apply_sum, basis_apply]

@[simp]
lemma spatialPart_ofTimeAndSpatial_eq {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    (ofTimeAndSpatial x s).spatialPart = s := by
  ext i
  simp [ofTimeAndSpatial_def, ofTemporalComponent, ofSpatialComponent, apply_sum, basis_apply]

/-- The temporal coordinate of a vector assembled from its time and spatial components. -/
@[simp low]
lemma ofTimeAndSpatial_apply_inl {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) (i : Fin 1) :
    ofTimeAndSpatial x s (Sum.inl i) = x := by
  fin_cases i
  exact timeComponent_ofTimeAndSpatial_eq x s

/-- The spatial coordinates of a vector assembled from its time and spatial components. -/
@[simp]
lemma ofTimeAndSpatial_apply_inr {d : ℕ} (x : ℝ) (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ofTimeAndSpatial x s (Sum.inr i) = s i := by
  rw [← spatialPart_apply_eq_toCoord, spatialPart_ofTimeAndSpatial_eq]

/-- The vector `(x, 0)` is `x e₀`. -/
lemma ofTimeAndSpatial_zero_right {d : ℕ} (x : ℝ) :
    (ofTimeAndSpatial x 0 : Vector d) = x • basis (Sum.inl 0) := by
  rw [ofTimeAndSpatial_def, map_zero, add_zero]
  simp [ofTemporalComponent]

/-- Assembling time and spatial components commutes with addition. -/
lemma ofTimeAndSpatial_add {d : ℕ} (x y : ℝ) (s t : EuclideanSpace ℝ (Fin d)) :
    ofTimeAndSpatial (x + y) (s + t) = ofTimeAndSpatial x s + ofTimeAndSpatial y t := by
  simp only [ofTimeAndSpatial_def, map_add]
  abel

/-- Assembling time and spatial components commutes with subtraction. -/
lemma ofTimeAndSpatial_sub {d : ℕ} (x y : ℝ) (s t : EuclideanSpace ℝ (Fin d)) :
    ofTimeAndSpatial (x - y) (s - t) = ofTimeAndSpatial x s - ofTimeAndSpatial y t := by
  simp only [ofTimeAndSpatial_def, map_sub]
  abel

/-- Adding two vectors with spatial momentum along the same coordinate axis adds their time
components and longitudinal momenta. -/
lemma ofTimeAndSpatial_single_add {d : ℕ} (i : Fin d) (x y z w : ℝ) :
    ofTimeAndSpatial (x + y) (EuclideanSpace.single i (z + w)) =
      ofTimeAndSpatial x (EuclideanSpace.single i z) +
        ofTimeAndSpatial y (EuclideanSpace.single i w) := by
  rw [← ofTimeAndSpatial_add, ← PiLp.single_add]

/-- Subtracting two vectors with spatial momentum along the same coordinate axis subtracts their
time components and longitudinal momenta. -/
lemma ofTimeAndSpatial_single_sub {d : ℕ} (i : Fin d) (x y z w : ℝ) :
    ofTimeAndSpatial (x - y) (EuclideanSpace.single i (z - w)) =
      ofTimeAndSpatial x (EuclideanSpace.single i z) -
        ofTimeAndSpatial y (EuclideanSpace.single i w) := by
  rw [← ofTimeAndSpatial_sub, ← PiLp.single_sub]

/-- Every vector is assembled from its time component and its spatial part. -/
@[simp]
lemma ofTimeAndSpatial_timeComponent_spatialPart_eq {d : ℕ} (v : Vector d) :
    ofTimeAndSpatial v.timeComponent v.spatialPart = v := by
  refine ext_of_apply fun μ => ?_
  rcases μ with μ | i
  · fin_cases μ
    -- `timeComponent` is an `abbrev` for evaluation at `Sum.inl 0`
    exact timeComponent_ofTimeAndSpatial_eq ..
  · rw [← spatialPart_apply_eq_toCoord (ofTimeAndSpatial _ _), ← spatialPart_apply_eq_toCoord v,
      spatialPart_ofTimeAndSpatial_eq]

/-- The standard basis of four-dimensional Minkowski space indexed by `Fin 4`, with `e₀` the
time direction and `e₁, e₂, e₃` the spatial directions. -/
noncomputable def basisFin4 : Module.Basis (Fin 4) ℝ (Vector 3) :=
  basis.reindex finSumFinEquiv

/-- `basisFin4` is the standard basis reindexed along `finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4`. -/
theorem basisFin4_eq_reindex : basisFin4 = (basis (d := 3)).reindex finSumFinEquiv := (rfl)

/-- The `i`-th vector of `basisFin4` is the standard basis vector with the Minkowski index
`finSumFinEquiv.symm i : Fin 1 ⊕ Fin 3`. -/
theorem basisFin4_apply (i : Fin 4) :
    basisFin4 i = basis (finSumFinEquiv.symm i) := by
  rw [basisFin4_eq_reindex, Module.Basis.reindex_apply]

/-- The coordinates of `v` in `basisFin4` are its components, `v^{finSumFinEquiv.symm i}`. -/
@[simp]
theorem basisFin4_repr_apply (v : Vector 3) (i : Fin 4) :
    basisFin4.repr v i = v (finSumFinEquiv.symm i) := by
  rw [basisFin4_eq_reindex, Module.Basis.repr_reindex_apply, basis_repr_apply]

/-- `e₀` is the time basis vector. -/
@[simp]
theorem basisFin4_apply_zero : basisFin4 0 = basis (Sum.inl 0) := by
  rw [basisFin4_apply, finSumFinEquiv_symm_fin_one_fin_three_eq_cons]
  rfl

/-- `e₁` is the first spatial basis vector. -/
@[simp]
theorem basisFin4_apply_one : basisFin4 1 = basis (Sum.inr 0) := by
  rw [basisFin4_apply, finSumFinEquiv_symm_fin_one_fin_three_eq_cons]
  rfl

/-- `e₂` is the second spatial basis vector. -/
@[simp]
theorem basisFin4_apply_two : basisFin4 2 = basis (Sum.inr 1) := by
  rw [basisFin4_apply, finSumFinEquiv_symm_fin_one_fin_three_eq_cons]
  rfl

/-- `e₃` is the third spatial basis vector. -/
@[simp]
theorem basisFin4_apply_three : basisFin4 3 = basis (Sum.inr 2) := by
  rw [basisFin4_apply, finSumFinEquiv_symm_fin_one_fin_three_eq_cons]
  rfl

/-- `e_{i+1}` is the `i`-th spatial basis vector. -/
@[simp]
theorem basisFin4_apply_succ (i : Fin 3) :
    basisFin4 i.succ = basis (Sum.inr i) := by
  rw [basisFin4_apply]
  -- `Fin.succ` is `Fin.natAdd 1`, the index form of `finSumFinEquiv_symm_apply_natAdd`.
  have hsucc : i.succ = i.natAdd 1 :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)
  rw [hsucc, finSumFinEquiv_symm_apply_natAdd]

/-- Lorentz vectors in `d` spatial dimensions form a space of dimension `1 + d`, the size of the
index type `Fin 1 ⊕ Fin d` of `Lorentz.Vector.basis`. -/
theorem finrank_eq {d : ℕ} : Module.finrank ℝ (Vector d) = 1 + d := by
  simp [Module.finrank_eq_card_basis basis]

end Vector
end Lorentz
