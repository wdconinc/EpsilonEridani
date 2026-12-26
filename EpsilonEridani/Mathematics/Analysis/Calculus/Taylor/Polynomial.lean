/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Calculus.Jet.Realization
public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# The Taylor operator: composition, multiplication and differentiation

For a real normed space `E`, a function `u : E → F` and a centre `y`, TauCeti's
`TauCeti.taylorPolynomial m u y` is the Taylor polynomial of `u` of degree `m` at `y`. This file
studies `t^m : u ↦ taylorPolynomial m u y` as an operator on functions that are sufficiently
differentiable at `y`.

With `y = 0` and `u` the dependence of a Feynman integrand on the external momenta of a divergent
subgraph, `t^m` is the subtraction operator of Bogoliubov, Parasiuk, Hepp and Zimmermann, with `m`
the superficial degree of divergence. The integrand also depends on other momenta `k`, which are
held fixed: it is a family `I k : E → F`, and the operator acts on each member. Unlike the pole part
of a Laurent series, `t^m` is in general not a Rota–Baxter operator, since a product of two
polynomials of degree at most `m` can have degree `2 m`. The rules below are what is used in place
of the Rota–Baxter identity:

* `t^m` depends only on the `m`-jet of `u` at `y`, and `t^m u` has the same `m`-jet as `u`;
* **composition**: `t^m ∘ t^n = t^(min m n)`. In particular `t^m` is idempotent, and
  `t^m ∘ (1 - t^n) = 0` for `m ≤ n`;
* **linearity and multiplication**: `t^m` is additive and commutes with every continuous linear map
  applied to the values of `u`. In particular it commutes with multiplication, on either side, by a
  factor `g k` that does not depend on the variable of `u`, such as a propagator carrying none of
  the external momenta of the subgraph;
* **substitution**: `t^m` commutes with a continuous affine change of variables, such as a
  rerouting of the external momenta;
* **differentiation**: `D ∘ t^(m + 1) = t^m ∘ D`, and likewise for every directional derivative:
  the Taylor operator commutes with differentiation, with the degree lowered by one;
* **range**: a function of class `C^(m + 1)` is fixed by `t^m` if and only if its derivative of
  order `m + 1` vanishes identically.

## Main statements

* `EpsilonEridani.taylorPolynomial_eq_finiteJetPolynomial`: `t^m u` is the finite jet polynomial of
  the derivatives of `u` at the centre.
* `EpsilonEridani.sameJetAt_taylorPolynomial`: `t^m u` and `u` have the same `m`-jet at the centre.
* `EpsilonEridani.taylorPolynomial_add`, `EpsilonEridani.taylorPolynomial_sum`: additivity.
* `ContinuousLinearMap.taylorPolynomial_comp_left`, `EpsilonEridani.taylorPolynomial_const_mul`,
  `EpsilonEridani.taylorPolynomial_mul_const`: the multiplication rules.
* `ContinuousAffineMap.taylorPolynomial_comp_right`: the substitution rule.
* `EpsilonEridani.taylorPolynomial_eq_self_iff`: the functions fixed by `t^m`.
* `EpsilonEridani.taylorPolynomial_taylorPolynomial`: the composition rule, for an arbitrary
  function.
* `EpsilonEridani.taylorPolynomial_sub_taylorPolynomial_eq_zero`: `t^m` annihilates the remainder
  `u - t^n u` for `m ≤ n`.
* `EpsilonEridani.fderiv_taylorPolynomial_succ`,
  `EpsilonEridani.fderiv_taylorPolynomial_succ_apply`: the differentiation rule.

## References

* N. N. Bogoliubov and O. S. Parasiuk, "Über die Multiplikation der Kausalfunktionen in der
  Quantentheorie der Felder", *Acta Math.* **97** (1957) 227.
* W. Zimmermann, "Convergence of Bogoliubov's method of renormalization in momentum space",
  *Commun. Math. Phys.* **15** (1969) 208, §§2–3.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), ch. 5.
-/

public section

open TauCeti
open scoped Nat Topology

variable {E E' F G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NonUnitalNormedRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  {m n k : ℕ} {u v : E → F} {y : E}

namespace EpsilonEridani

/-! ### Jets of Taylor polynomials -/

/-- The Taylor polynomial of `u` is the polynomial that TauCeti attaches to the tuple of
derivatives of `u` at the centre. -/
theorem taylorPolynomial_eq_finiteJetPolynomial (m : ℕ) (u : E → F) (y : E) :
    taylorPolynomial m u y =
      finiteJetPolynomial m (fun i : Fin (m + 1) ↦ iteratedFDeriv ℝ i.val u y) y := by
  ext x
  rw [taylorPolynomial_apply, finiteJetPolynomial_apply, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y fun _ ↦ x - y)]

/-- A Taylor polynomial is smooth, whatever the function. -/
@[fun_prop]
theorem contDiff_taylorPolynomial (m : ℕ) (u : E → F) (y : E) {N : WithTop ℕ∞} :
    ContDiff ℝ N (taylorPolynomial m u y) := by
  rw [taylorPolynomial_eq_finiteJetPolynomial]
  exact contDiff_finiteJetPolynomial ..

/-- At the centre, the Taylor polynomial of degree `m` has the derivatives of the function up to
order `m`. -/
@[simp]
theorem iteratedFDeriv_taylorPolynomial_self (hu : ContDiffAt ℝ k u y) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (taylorPolynomial m u y) y = iteratedFDeriv ℝ k u y := by
  rw [taylorPolynomial_eq_finiteJetPolynomial]
  exact iteratedFDeriv_finiteJetPolynomial_self m _ y ⟨k, Nat.lt_succ_of_le hk⟩
    fun w σ ↦ hu.iteratedFDeriv_comp_perm_of_minSmoothness_le (by simp) w σ

/-- The derivatives of order greater than `m` of a Taylor polynomial of degree `m` vanish
identically. -/
@[simp]
theorem iteratedFDeriv_taylorPolynomial_eq_zero_of_lt (u : E → F) (y : E) (hk : m < k) :
    iteratedFDeriv ℝ k (taylorPolynomial m u y) = 0 := by
  rw [taylorPolynomial_eq_finiteJetPolynomial]
  exact iteratedFDeriv_finiteJetPolynomial_eq_zero_of_le m _ y k hk

/-- A function that is `C^m` at `y` and its Taylor polynomial of degree `m` at `y` have the same
`m`-jet at `y`. -/
theorem sameJetAt_taylorPolynomial (hu : ContDiffAt ℝ m u y) :
    SameJetAt ℝ m y (taylorPolynomial m u y) u :=
  sameJetAt_iff.mpr fun _ hk ↦
    iteratedFDeriv_taylorPolynomial_self (hu.of_le (by exact_mod_cast hk)) hk

/-- The Taylor polynomial of degree `m` depends only on the `m`-jet of the function at the
centre. -/
theorem _root_.TauCeti.SameJetAt.taylorPolynomial_eq (h : SameJetAt ℝ m y u v) :
    taylorPolynomial m u y = taylorPolynomial m v y := by
  ext x
  simp only [taylorPolynomial_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h.iteratedFDeriv_eq (Finset.mem_range_succ_iff.mp hk)]

/-- Two functions that are `C^m` at `y` have the same Taylor polynomial of degree `m` at `y` if and
only if they have the same `m`-jet there. -/
@[simp]
theorem taylorPolynomial_eq_iff_sameJetAt (hu : ContDiffAt ℝ m u y) (hv : ContDiffAt ℝ m v y) :
    taylorPolynomial m u y = taylorPolynomial m v y ↔ SameJetAt ℝ m y u v :=
  ⟨fun h ↦ (sameJetAt_taylorPolynomial hu).symm.trans (h ▸ sameJetAt_taylorPolynomial hv),
    SameJetAt.taylorPolynomial_eq⟩

/-! ### Linearity and multiplication by factors independent of the variable -/

/-- A constant function is its own Taylor polynomial, in every degree and at every centre. -/
@[simp]
theorem taylorPolynomial_const (m : ℕ) (c : F) (y : E) :
    taylorPolynomial m (fun _ ↦ c) y = fun _ ↦ c := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext x
    simp [taylorPolynomial_succ, ih, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

/-- The Taylor polynomials of the zero function vanish. -/
@[simp]
theorem taylorPolynomial_zero_fun (m : ℕ) (y : E) : taylorPolynomial m (0 : E → F) y = 0 :=
  taylorPolynomial_const m 0 y

/-- The Taylor operator is additive on functions that are `C^m` at the centre. -/
@[simp]
theorem taylorPolynomial_add (hu : ContDiffAt ℝ m u y) (hv : ContDiffAt ℝ m v y) :
    taylorPolynomial m (u + v) y = taylorPolynomial m u y + taylorPolynomial m v y := by
  ext x
  simp only [taylorPolynomial_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : (k : WithTop ℕ∞) ≤ m := by exact_mod_cast Finset.mem_range_succ_iff.mp hk
  rw [iteratedFDeriv_add_apply (hu.of_le hk') (hv.of_le hk'), add_apply]

/-- The Taylor operator commutes with finite sums of functions that are `C^m` at the centre. -/
theorem taylorPolynomial_sum {ι : Type*} {s : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) y) :
    taylorPolynomial m (∑ i ∈ s, f i) y = ∑ i ∈ s, taylorPolynomial m (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih hf.2]
    exact taylorPolynomial_add hf.1 (by simpa only [Finset.sum_fn] using ContDiffAt.sum hf.2)

/-- The Taylor operator commutes with negation. No differentiability of `u` is needed. -/
@[simp]
theorem taylorPolynomial_neg (m : ℕ) (u : E → F) (y : E) :
    taylorPolynomial m (-u) y = -taylorPolynomial m u y := by
  ext x
  simp [taylorPolynomial_apply, iteratedFDeriv_neg_apply]

/-- The Taylor operator commutes with subtraction of functions that are `C^m` at the centre. -/
@[simp]
theorem taylorPolynomial_sub (hu : ContDiffAt ℝ m u y) (hv : ContDiffAt ℝ m v y) :
    taylorPolynomial m (u - v) y = taylorPolynomial m u y - taylorPolynomial m v y := by
  rw [sub_eq_add_neg, taylorPolynomial_add (v := -v) hu hv.neg, taylorPolynomial_neg,
    sub_eq_add_neg]

/-- The Taylor operator commutes with every continuous linear map applied to the values of the
function. -/
@[simp]
theorem _root_.ContinuousLinearMap.taylorPolynomial_comp_left (L : F →L[ℝ] G)
    (hu : ContDiffAt ℝ m u y) :
    taylorPolynomial m (L ∘ u) y = L ∘ taylorPolynomial m u y := by
  ext x
  simp only [taylorPolynomial_apply, Function.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [L.iteratedFDeriv_comp_left hu (by exact_mod_cast Finset.mem_range_succ_iff.mp hk),
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- The Taylor operator commutes with multiplication by a scalar independent of the variable. -/
@[simp]
theorem taylorPolynomial_const_smul {R : Type*} [DistribSMul R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (hu : ContDiffAt ℝ m u y) :
    taylorPolynomial m (c • u) y = c • taylorPolynomial m u y := by
  simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply,
    ← Pi.smul_def] using (c • ContinuousLinearMap.id ℝ F).taylorPolynomial_comp_left hu

/-- The Taylor operator commutes with left multiplication by a factor independent of the
variable. The algebra need not be commutative, so the factor can be a matrix in spin space. -/
@[simp]
theorem taylorPolynomial_const_mul (a : A) {f : E → A} (hf : ContDiffAt ℝ m f y) :
    taylorPolynomial m (fun x ↦ a * f x) y = fun x ↦ a * taylorPolynomial m f y x := by
  simpa only [Function.comp_def, ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ A a).taylorPolynomial_comp_left hf

/-- The Taylor operator commutes with right multiplication by a factor independent of the
variable. -/
@[simp]
theorem taylorPolynomial_mul_const (a : A) {f : E → A} (hf : ContDiffAt ℝ m f y) :
    taylorPolynomial m (fun x ↦ f x * a) y = fun x ↦ taylorPolynomial m f y x * a := by
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] using
    ((ContinuousLinearMap.mul ℝ A).flip a).taylorPolynomial_comp_left hf

/-- The Taylor operator commutes with a continuous affine change of variables: the Taylor
polynomial of `u ∘ g` at `z` is that of `u` at `g z`, composed with `g`. -/
@[simp]
theorem _root_.ContinuousAffineMap.taylorPolynomial_comp_right (g : E' →ᴬ[ℝ] E) {z : E'}
    (hu : ContDiffAt ℝ m u (g z)) :
    taylorPolynomial m (u ∘ g) z = taylorPolynomial m u (g z) ∘ g := by
  ext x
  simp only [taylorPolynomial_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [g.iteratedFDeriv_comp_right hu (by exact_mod_cast Finset.mem_range_succ_iff.mp hk)]
  simp [← vsub_eq_sub]

/-! ### The functions fixed by the Taylor operator -/

/-- A function of class `C^(m + 1)` is its own Taylor polynomial of degree `m` if and only if its
derivative of order `m + 1` vanishes identically. The centre is arbitrary. -/
@[simp]
theorem taylorPolynomial_eq_self_iff (hu : ContDiff ℝ (m + 1) u) (y : E) :
    taylorPolynomial m u y = u ↔ iteratedFDeriv ℝ (m + 1) u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact iteratedFDeriv_taylorPolynomial_eq_zero_of_lt u y (Nat.lt_succ_self m)
  · ext x
    have hx := norm_map_add_sub_sum_iteratedFDeriv_le (f := u) (x := y) (y := x - y) (n := m)
      (M := 0) (fun _ _ ↦ hu.contDiffAt) (by simp [h])
    rw [add_sub_cancel, ← taylorPolynomial_apply, zero_mul, zero_div, norm_le_zero_iff,
      sub_eq_zero] at hx
    exact hx.symm

/-! ### Composition -/

/-- **Composition of Taylor operators** at the same centre: `t^m ∘ t^n = t^(min m n)`. No
differentiability of `u` is needed. -/
@[simp]
theorem taylorPolynomial_taylorPolynomial (m n : ℕ) (u : E → F) (y : E) :
    taylorPolynomial m (taylorPolynomial n u y) y = taylorPolynomial (min m n) u y := by
  -- A polynomial of degree at most `n ≤ m` is fixed by `t^m`.
  have fixed {m n : ℕ} (hnm : n ≤ m) :
      taylorPolynomial m (taylorPolynomial n u y) y = taylorPolynomial n u y :=
    (taylorPolynomial_eq_self_iff (contDiff_taylorPolynomial n u y) y).mpr
      (iteratedFDeriv_taylorPolynomial_eq_zero_of_lt u y (Nat.lt_succ_of_le hnm))
  rcases le_total n m with hnm | hmn
  · rw [min_eq_right hnm, fixed hnm]
  · -- `t^n u` and `t^m u` have the same `m`-jet at the centre.
    have hjet : SameJetAt ℝ m y (taylorPolynomial n u y) (taylorPolynomial m u y) := by
      rw [taylorPolynomial_eq_finiteJetPolynomial, taylorPolynomial_eq_finiteJetPolynomial]
      exact sameJetAt_finiteJetPolynomial_castLE hmn _ y
    rw [min_eq_left hmn, hjet.taylorPolynomial_eq, fixed le_rfl]

/-- The Taylor operator of degree `m` annihilates the Taylor remainder of any degree `n ≥ m`. For
`m = n` this is `t^m ∘ (1 - t^m) = 0`. -/
@[simp]
theorem taylorPolynomial_sub_taylorPolynomial_eq_zero (hu : ContDiffAt ℝ m u y) (hmn : m ≤ n) :
    taylorPolynomial m (u - taylorPolynomial n u y) y = 0 := by
  rw [taylorPolynomial_sub hu (contDiff_taylorPolynomial n u y).contDiffAt,
    taylorPolynomial_taylorPolynomial, min_eq_left hmn, sub_self]

/-! ### Differentiation -/

/-- **The Taylor operator commutes with differentiation, with the degree lowered by one**:
`D (t^(m + 1) u) = t^m (D u)`. In degree zero, `t^0 u` is constant and its derivative vanishes. -/
@[simp]
theorem fderiv_taylorPolynomial_succ (hu : ContDiffAt ℝ (m + 1) u y) :
    fderiv ℝ (taylorPolynomial (m + 1) u y) = taylorPolynomial m (fderiv ℝ u) y := by
  -- `D (t^(m + 1) u)` is a polynomial of degree at most `m`, hence equal to its own Taylor
  -- polynomial, and it has the same `m`-jet at `y` as `D u`.
  have hP : ContDiff ℝ (m + 1) (fderiv ℝ (taylorPolynomial (m + 1) u y)) :=
    (contDiff_taylorPolynomial (m + 1) u y).fderiv_right le_rfl
  have h0 : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (taylorPolynomial (m + 1) u y)) = 0 := by
    ext1 x
    rw [Pi.zero_apply, ← norm_eq_zero, norm_iteratedFDeriv_fderiv,
      iteratedFDeriv_taylorPolynomial_eq_zero_of_lt u y (Nat.lt_succ_self _), Pi.zero_apply,
      norm_zero]
  rw [← (taylorPolynomial_eq_self_iff hP y).mpr h0]
  exact (sameJetAt_taylorPolynomial hu).fderiv.taylorPolynomial_eq

-- Not `@[simp]`: `fderiv_taylorPolynomial_succ` already rewrites the left-hand side.
/-- The Taylor operator commutes with the derivative in a fixed direction `w`, with the degree
lowered by one: `∂_w (t^(m + 1) u) = t^m (∂_w u)`. -/
theorem fderiv_taylorPolynomial_succ_apply (hu : ContDiffAt ℝ (m + 1) u y) (x w : E) :
    fderiv ℝ (taylorPolynomial (m + 1) u y) x w =
      taylorPolynomial m (fun z ↦ fderiv ℝ u z w) y x := by
  rw [fderiv_taylorPolynomial_succ hu]
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    (congrFun ((ContinuousLinearMap.apply ℝ F w).taylorPolynomial_comp_left
      (hu.fderiv_right (by exact_mod_cast le_rfl))) x).symm

end EpsilonEridani
