/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Basic
public import EpsilonEridani.Particles.Parton.PDF.Basic

/-!
# Nuclear parton densities, per nucleon and per nucleus

The collinear parton densities of a nucleus with mass number `A` are written in two conventions.

* **Per nucleon** (the default): `f_i^A(x, Q²)` is the number density of partons of flavour `i`
  per nucleon, in the momentum fraction `x` of a parton relative to the per-nucleon momentum
  `p_N = P_A / A`. Since one parton may carry the momentum of the whole nucleus, the support in
  `x` is `(0, A]` rather than `(0, 1]`, and a free nucleon (`A = 1`) is the case in which the
  two conventions coincide.
* **Per nucleus**: `F_i^A(x_A, Q²)` is the number density of partons of flavour `i` in the whole
  nucleus, in the momentum fraction `x_A = x / A` relative to the nuclear momentum `P_A`, with
  support `(0, 1]`.

The per-nucleus density is `A` times the per-nucleon one, pushed forward along `x ↦ x / A`. As a
density in `x_A` this picks up the Jacobian `dx / dx_A = A` as well, so
`F_i^A(x_A, Q²) = A² f_i^A(A x_A, Q²)`: one factor of `A` counts the nucleons, the other changes
the variable. The rescaling lemma `integral_comp_mul_mul_perNucleus` states the resulting moment
identity for an arbitrary weight `w` and an arbitrary interval; on the full support it reads
`∫_0^1 w(A x_A) F_i^A(x_A, Q²) dx_A = A ∫_0^A w(x) f_i^A(x, Q²) dx`,
so that each sum rule is proved once and transported. Its two consequences used by the sum rules
are that the parton number in the nucleus is `A` times the parton number per nucleon
(`mellinMoment_zero_perNucleus`), and that the momentum fraction carried by a flavour is the same
in both conventions (`mellinMoment_one_perNucleus`): the per-nucleon momentum sum rule, with
right-hand side one, transports to the per-nucleus momentum sum rule with right-hand side one,
not `A` and not `1 / A`.

The nucleus is explicit data (`EpsilonEridani.Particles.Nuclei.Nucleus`), and the two families
determine each other: `ofPerNucleus` rebuilds the per-nucleon density from any family supported
in `(0, 1]`, and the two round trips are the identity.

## Main definitions

* `EpsilonEridani.Particles.Parton.PDF.NuclearPdf nuc Flavor`: per-nucleon parton densities of
  the nucleus `nuc`, vanishing outside `(0, A]` in the momentum fraction.
* `NuclearPdf.perNucleus`: the per-nucleus densities `A² f_i^A(A x_A, Q²)`.
* `NuclearPdf.ofPerNucleus`: the per-nucleon densities determined by per-nucleus densities
  supported in `(0, 1]`.
* `NuclearPdf.ofFreeNucleon`: the free-nucleon densities, extended by zero to `(0, A]`, as
  per-nucleon densities of a nucleus.
* `Sub (NuclearPdf nuc Flavor)`: the difference of two families of densities of the same nucleus,
  with `NuclearPdf.sub_perNucleon` and `NuclearPdf.perNucleus_sub` for its two conventions.

## Main statements

* `NuclearPdf.perNucleus_eq_zero_of_notMem`: the per-nucleus densities vanish outside `(0, 1]`.
* `NuclearPdf.perNucleus_ofPerNucleus`, `NuclearPdf.ofPerNucleus_perNucleus`,
  `NuclearPdf.perNucleus_injective`: the two conventions determine each other.
* `NuclearPdf.integral_comp_mul_mul_perNucleus`: the rescaling lemma for an arbitrary weight.
* `NuclearPdf.pow_mul_mellinMoment_perNucleus`: the Mellin moments of the per-nucleus densities
  in terms of the per-nucleon moment integrals over `(0, A]`.
* `NuclearPdf.mellinMoment_zero_perNucleus`, `NuclearPdf.mellinMoment_one_perNucleus`: the
  number and momentum moments in the two conventions.
* `NuclearPdf.perNucleus_ofFreeNucleon_of_massNumber_eq_one`,
  `NuclearPdf.perNucleus_ofFreeNucleon_proton`: for `A = 1` the per-nucleus densities of
  `ofFreeNucleon` are the free-nucleon densities.
* `NuclearPdf.perNucleus_eq_perNucleon_of_massNumber_eq_one`: for a free nucleon the two
  conventions coincide.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Nuclei Set

/-- The collinear parton densities of the nucleus `nuc`, in the per-nucleon convention: for each
flavour `i`, momentum fraction `x` relative to the per-nucleon momentum `P_A / A`, and hard scale
`Q²`, the number density `f_i^A(x, Q²)` of partons per nucleon. The momentum fraction runs to the
mass number `A`, and the density vanishes outside `(0, A]`. -/
@[ext]
structure NuclearPdf (nuc : Nucleus) (Flavor : Type) where
  /-- The per-nucleon density `f_i^A(x, Q²)`. -/
  perNucleon : Pdf Flavor
  /-- The per-nucleon density vanishes outside the momentum-fraction interval `(0, A]`. -/
  perNucleon_eq_zero_of_notMem :
    ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → perNucleon i x Q2 = 0

namespace NuclearPdf

variable {Flavor : Type} {nuc : Nucleus} (f : NuclearPdf nuc Flavor)

/-- The per-nucleus densities `F_i^A(x_A, Q²) = A² f_i^A(A x_A, Q²)` of a nucleus with mass number
`A`: the number density of partons in the whole nucleus, in the momentum fraction `x_A = x / A`
relative to the nuclear momentum. One factor of `A` counts the nucleons and the other is the
Jacobian `dx / dx_A`. -/
def perNucleus : Pdf Flavor := fun i xA Q2 =>
  (nuc.massNumber : ℝ) ^ 2 * f.perNucleon i (nuc.massNumber * xA) Q2

@[simp]
lemma perNucleus_apply (i : Flavor) (xA Q2 : ℝ) :
    f.perNucleus i xA Q2 = (nuc.massNumber : ℝ) ^ 2 * f.perNucleon i (nuc.massNumber * xA) Q2 :=
  (rfl)

/-- The per-nucleon density is recovered from the per-nucleus one:
`f_i^A(x, Q²) = F_i^A(x / A, Q²) / A²`. -/
lemma perNucleon_eq_perNucleus_div (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon i x Q2 = f.perNucleus i (x / nuc.massNumber) Q2 / (nuc.massNumber : ℝ) ^ 2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [perNucleus_apply, mul_div_cancel₀ x hA, mul_div_cancel_left₀ _ (pow_ne_zero 2 hA)]

/-- The per-nucleus densities vanish outside the momentum-fraction interval `(0, 1]`. -/
theorem perNucleus_eq_zero_of_notMem (i : Flavor) (xA Q2 : ℝ)
    (hxA : xA ∉ Ioc (0 : ℝ) 1) : f.perNucleus i xA Q2 = 0 := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  rw [perNucleus_apply, f.perNucleon_eq_zero_of_notMem _ _ _ (by
    simpa only [mem_Ioc, mul_pos_iff_of_pos_left hA, mul_le_iff_le_one_right hA] using hxA),
    mul_zero]

/-- For a free nucleon, `A = 1`, the per-nucleus and per-nucleon densities coincide. -/
theorem perNucleus_eq_perNucleon_of_massNumber_eq_one (h : nuc.massNumber = 1) :
    f.perNucleus = f.perNucleon := by
  funext i xA Q2
  simp [h]

/-! ### The two conventions determine each other -/

/-- The per-nucleon densities `f_i^A(x, Q²) = F_i^A(x / A, Q²) / A²` of the nucleus `nuc`
determined by a family `F` of per-nucleus densities vanishing outside `(0, 1]`. -/
def ofPerNucleus (nuc : Nucleus) (F : Pdf Flavor)
    (hF : ∀ i xA Q2, xA ∉ Ioc (0 : ℝ) 1 → F i xA Q2 = 0) : NuclearPdf nuc Flavor where
  perNucleon i x Q2 := F i (x / nuc.massNumber) Q2 / (nuc.massNumber : ℝ) ^ 2
  perNucleon_eq_zero_of_notMem i x Q2 hx := by
    have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
    rw [hF _ _ _ (by simpa only [mem_Ioc, div_pos_iff_of_pos_right hA, div_le_one hA] using hx),
      zero_div]

@[simp]
lemma ofPerNucleus_perNucleon_apply (F : Pdf Flavor)
    (hF : ∀ i xA Q2, xA ∉ Ioc (0 : ℝ) 1 → F i xA Q2 = 0) (i : Flavor) (x Q2 : ℝ) :
    (ofPerNucleus nuc F hF).perNucleon i x Q2 = F i (x / nuc.massNumber) Q2 /
      (nuc.massNumber : ℝ) ^ 2 :=
  (rfl)

/-- The per-nucleus densities of the per-nucleon densities built from `F` are `F` again. -/
@[simp]
theorem perNucleus_ofPerNucleus (F : Pdf Flavor)
    (hF : ∀ i xA Q2, xA ∉ Ioc (0 : ℝ) 1 → F i xA Q2 = 0) :
    (ofPerNucleus nuc F hF).perNucleus = F := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  funext i xA Q2
  rw [perNucleus_apply, ofPerNucleus_perNucleon_apply, mul_div_cancel_left₀ xA hA,
    mul_div_cancel₀ _ (pow_ne_zero 2 hA)]

/-- Rebuilding the per-nucleon densities from their own per-nucleus densities returns them. -/
@[simp]
theorem ofPerNucleus_perNucleus :
    ofPerNucleus nuc f.perNucleus f.perNucleus_eq_zero_of_notMem = f := by
  ext i x Q2
  rw [ofPerNucleus_perNucleon_apply, ← perNucleon_eq_perNucleus_div]

/-- Per-nucleon densities are determined by their per-nucleus densities. -/
theorem perNucleus_injective :
    Function.Injective (perNucleus : NuclearPdf nuc Flavor → Pdf Flavor) := fun f g h => by
  rw [← f.ofPerNucleus_perNucleus, ← g.ofPerNucleus_perNucleus]
  congr

@[simp]
theorem perNucleus_inj {g : NuclearPdf nuc Flavor} : f.perNucleus = g.perNucleus ↔ f = g :=
  perNucleus_injective.eq_iff

/-! ### The free nucleon in the variables of a nucleus, and differences of densities -/

/-- The free-nucleon densities `fN`, vanishing outside `(0, 1]`, read as per-nucleon densities of
the nucleus `nuc`, zero for `1 < x ≤ A`. This is the reference against which the modification of
the densities of `nuc` is measured. -/
def ofFreeNucleon (nuc : Nucleus) (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) : NuclearPdf nuc Flavor where
  perNucleon := fN
  perNucleon_eq_zero_of_notMem i x Q2 hx :=
    hfN i x Q2 fun h => hx ⟨h.1, h.2.trans nuc.one_le_cast_massNumber⟩

@[simp]
lemma ofFreeNucleon_perNucleon (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) :
    (ofFreeNucleon nuc fN hfN).perNucleon = fN :=
  (rfl)

/-- For a nucleus with `A = 1` the free-nucleon densities are also the per-nucleus ones. A
free nucleon is thereby an instance of every statement about nuclei. -/
theorem perNucleus_ofFreeNucleon_of_massNumber_eq_one (h : nuc.massNumber = 1) (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) :
    (ofFreeNucleon nuc fN hfN).perNucleus = fN := by
  rw [perNucleus_eq_perNucleon_of_massNumber_eq_one _ h, ofFreeNucleon_perNucleon]

/-- The per-nucleus densities of the proton, taken as the free nucleon, are the free-nucleon
ones. -/
@[simp]
theorem perNucleus_ofFreeNucleon_proton (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) :
    (ofFreeNucleon Nucleus.proton fN hfN).perNucleus = fN :=
  perNucleus_ofFreeNucleon_of_massNumber_eq_one Nucleus.proton_massNumber fN hfN

/-- The difference of two families of densities of the same nucleus. With the free nucleon as
subtrahend, `f - ofFreeNucleon nuc fN hfN` is the nuclear modification `δf_i^A = f_i^A - f_i^N`. -/
instance : Sub (NuclearPdf nuc Flavor) where
  sub f g :=
    { perNucleon := f.perNucleon - g.perNucleon
      perNucleon_eq_zero_of_notMem := fun i x Q2 hx => by
        simp [f.perNucleon_eq_zero_of_notMem i x Q2 hx, g.perNucleon_eq_zero_of_notMem i x Q2 hx] }

@[simp]
lemma sub_perNucleon (f g : NuclearPdf nuc Flavor) :
    (f - g).perNucleon = f.perNucleon - g.perNucleon :=
  (rfl)

@[simp]
lemma perNucleus_sub (f g : NuclearPdf nuc Flavor) :
    (f - g).perNucleus = f.perNucleus - g.perNucleus := by
  funext i xA Q2
  simp [mul_sub]

/-! ### The rescaling lemma -/

/-- **The rescaling lemma.** For every weight `w`, integrating the per-nucleus density against
`w(A x_A)` over an interval of nuclear momentum fractions gives `A` times the integral of the
per-nucleon density against `w(x)` over the corresponding interval of per-nucleon momentum
fractions:
`∫_a^b w(A x_A) F_i^A(x_A, Q²) dx_A = A ∫_{A a}^{A b} w(x) f_i^A(x, Q²) dx`.
On the full support, `a = 0` and `b = 1`, the right-hand side is `A ∫_0^A w(x) f_i^A(x, Q²) dx`.
No integrability is needed: both sides are the same change of variables. -/
theorem integral_comp_mul_mul_perNucleus (w : ℝ → ℝ) (i : Flavor) (Q2 a b : ℝ) :
    ∫ xA in a..b, w (nuc.massNumber * xA) * f.perNucleus i xA Q2 =
      nuc.massNumber *
        ∫ x in nuc.massNumber * a..nuc.massNumber * b, w x * f.perNucleon i x Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  -- The change of variables `x = A x_A`, with the integrand written as a composition.
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x => w x * f.perNucleon i x Q2) hA (a := a) (b := b)
  simp only [smul_eq_mul] at hcomp
  simp only [perNucleus_apply, mul_left_comm _ ((nuc.massNumber : ℝ) ^ 2),
    intervalIntegral.integral_const_mul, hcomp]
  field_simp

/-- Integrability of a flavour density on an interval of nuclear momentum fractions corresponds
to integrability on the rescaled interval of per-nucleon momentum fractions. -/
theorem intervalIntegrable_perNucleus_iff (i : Flavor) (Q2 a b : ℝ) :
    IntervalIntegrable (fun xA => f.perNucleus i xA Q2) MeasureTheory.volume a b ↔
      IntervalIntegrable (fun x => f.perNucleon i x Q2) MeasureTheory.volume
        (nuc.massNumber * a) (nuc.massNumber * b) := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  have hcomp := IntervalIntegrable.comp_mul_left_iff
    (f := fun x => f.perNucleon i x Q2)
    (a := nuc.massNumber * a) (b := nuc.massNumber * b) hA
  simp only [mul_div_cancel_left₀ _ hA] at hcomp
  rw [← hcomp]
  simp only [perNucleus_apply, intervalIntegrable_iff, MeasureTheory.IntegrableOn,
    MeasureTheory.integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hA))]

/-- The Mellin moments of the per-nucleus densities, in terms of the per-nucleon moment
integrals over `(0, A]`: `Aⁿ ∫_0^1 x_Aⁿ F_i^A(x_A, Q²) dx_A = A ∫_0^A xⁿ f_i^A(x, Q²) dx`. -/
theorem pow_mul_mellinMoment_perNucleus (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    (nuc.massNumber : ℝ) ^ n * mellinMoment f.perNucleus n i Q2 =
      nuc.massNumber * ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 := by
  have h := f.integral_comp_mul_mul_perNucleus (· ^ n) i Q2 0 1
  rw [mul_zero, mul_one] at h
  rw [← h, mellinMoment_eq_intervalIntegral,
    ← intervalIntegral.integral_const_mul]
  simp only [mul_pow, mul_assoc]

/-- The parton number of a flavour in the whole nucleus is `A` times the parton number per
nucleon: `∫_0^1 F_i^A(x_A, Q²) dx_A = A ∫_0^A f_i^A(x, Q²) dx`. -/
theorem mellinMoment_zero_perNucleus (i : Flavor) (Q2 : ℝ) :
    mellinMoment f.perNucleus 0 i Q2 =
      nuc.massNumber * ∫ x in (0 : ℝ)..nuc.massNumber, f.perNucleon i x Q2 := by
  simpa only [pow_zero, one_mul] using f.pow_mul_mellinMoment_perNucleus 0 i Q2

/-- The momentum fraction carried by a flavour is the same in the two conventions:
`∫_0^1 x_A F_i^A(x_A, Q²) dx_A = ∫_0^A x f_i^A(x, Q²) dx`. Summed over flavours, the
per-nucleon momentum sum rule with right-hand side one is the per-nucleus one with right-hand
side one. -/
theorem mellinMoment_one_perNucleus (i : Flavor) (Q2 : ℝ) :
    mellinMoment f.perNucleus 1 i Q2 =
      ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  have h := f.pow_mul_mellinMoment_perNucleus 1 i Q2
  simp only [pow_one] at h
  exact mul_left_cancel₀ hA h

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
