/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Spanning
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearMap
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PropertiesExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Rescaling
/-!

# DIS Tensors

This module introduces tensor objects for inclusive DIS:

- A leptonic tensor model built from incoming and outgoing lepton momenta, and its extension
  to a vector/axial-vector exchange, whose parity-odd part is the contraction
  `ε(·, ·, k, k')` of a supplied alternating four-form `ε`.
- Uses the reflections `LinearMap.BilinForm.reflection` of
  `EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection` as concrete
  elements of the stabilizer of the kinematics inside the `g`-isometry group
  (`LinearMap.BilinForm.isPairStabilizer_reflection`).
- The kinematic stabilizer `Hadronic.IsKinematicStabilizer`, the instance at `(p, q)` of the
  pair stabilizer `LinearMap.BilinForm.IsPairStabilizer`, and `Hadronic.SpectatorAssumptions`,
  which extends the spanning condition `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl`: every
  vector is a combination of `p_T` and `q` plus a spectator `g`-orthogonal to both.
- The transverse hadron momentum `Hadronic.pTransverse`, the multiples of which are the vectors
  of the `p`-`q` plane orthogonal to `q` (`Hadronic.exists_eq_smul_pTransverse_of_mem_span_pair`),
  and its `g`-norm `((p·q)² / Q²) (1 + 4 M² x² / Q²)` (`Hadronic.pTransverse_self_eq`).
- An abstract hadronic tensor with explicit Lorentz-covariance, symmetry and
  current-conservation assumptions.
- The *transverse* basis `{-g + q ⊗ q / q², p_T ⊗ p_T}` and the decomposition interface in
  terms of structure functions `F1` and `F2` written against it.
- A uniqueness theorem for decomposition coefficients under linear independence of the two
  transverse structures, with probe vectors built from one non-null spectator
  (`uniquenessAssumptionsOfSpectator`).

## Conventions

Tensors are real bilinear forms `Kinematics.Bilin V := LinearMap.BilinForm ℝ V` on an abstract
real vector space `V`; `g` plays the role of the metric and carries no built-in signature. The
kinematic invariants follow `DIS.Kinematics`: `K.Q2 g = - g K.q K.q`, i.e. the metric
convention is `+---`, spacelike momentum transfer has `g K.q K.q < 0` and `Q² > 0`. All
transverse constructions divide by `g K.q K.q`, so they carry `g K.q K.q ≠ 0` as an explicit
hypothesis rather than assuming `Q² > 0`; the photoproduction limit `Q² = 0` is a legitimate
boundary case elsewhere in the repository.

The structure-function basis is the one of Callan-Gross (Phys. Rev. Lett. 22 (1969) 156) and
Collins, *Foundations of Perturbative QCD* (2011):

  `W^{μν} = F₁ (-g^{μν} + q^μ q^ν / q²) + (F₂ / (p·q)) p_T^μ p_T^ν`,
  `p_T^μ = p^μ - (p·q / q²) q^μ`.

Both basis tensors are individually transverse to `q` — that is the point of writing them
this way and it is what makes `F1` and `F2` well defined (`transverseMetric_conserved_left`,
`transverseMetric_conserved_right`, `pTransverse_orthogonal_q`). **The second coefficient
here is the literature's `F₂ / (p·q)`, not `F₂`**: the `1/(p·q)` normalization is not folded
into the basis, so that no statement in this module needs `g K.p K.q ≠ 0`.

## Status

`IsF1F2Decomposition` is a consequence of covariance, conservation and symmetry: under the
linear-algebra hypotheses `SpectatorAssumptions` on the kinematics, every tensor satisfying
`Assumptions` decomposes in the transverse basis (`exists_isF1F2Decomposition`). Conversely
the transverse basis satisfies all of `Assumptions` (`assumptions_fromF1F2`), covariance in
the sense of `IsLorentzCovariant` has teeth (`covariant_spectator_offDiagonal_zero`), and the
coefficients are unique (`decomposition_unique`).

The `Hadronic.Witness` section audits `IsLorentzCovariant` itself, since
`Assumptions.covariant` is the field that the critique of placeholder assumption bundles
named. Verdict: the predicate is **not vacuous** — `not_isLorentzCovariant_wWit` exhibits a
tensor that fails it — but it is **not a predicate of `W` alone**: on the one-dimensional
kinematics of `isLorentzCovariant_line` it holds for every bilinear form, because the
kinematic stabilizer is trivial there. Its strength is the size of that stabilizer, a
property of `(V, g, p, q)`. The same section supplies `uniquenessWit` and
`spectatorAssumptions_kWit`, instantiating `UniquenessAssumptions` and `SpectatorAssumptions`
on one set of kinematics.

The parity-violating hadronic term `F₃ ε^{μναβ} p_α q_β / (2 p·q)` is *not* included. On an
abstract `V` with only a bilinear form there is no orientation or volume form, so a parity-odd
structure needs an alternating four-form supplied as data; the leptonic side does this in
`Leptonic.lMuNuOdd`. The hadronic decomposition does not use such a form yet, and
`IsLorentzCovariant` is not the covariance notion it needs: for a volume form `ε` on a
four-dimensional space, a reflection in the kinematic stabilizer reverses the sign of
`ε(·, ·, p, q)`, so that term satisfies `IsLorentzCovariant` only if it vanishes. The
parity-odd hadronic sector is treated in `Tensors.ParityOdd`, under `IsProperLorentzCovariant`.

-/

@[expose] public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Tensors

variable (V : Type) [AddCommGroup V] [Module ℝ V]

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open LinearMap.BilinForm (apply_smul_sqrt_div_self flip_add_smul_of_isSymm_of_isAlt
  inv_two_smul_add_flip_of_isSymm_of_isAlt inv_two_smul_sub_flip_of_isSymm_of_isAlt linMulLin
  linMulLin_apply)

namespace Leptonic

variable {V}

open Kinematics

/-- A symmetric model leptonic tensor used in the inclusive DIS derivation. -/
def lMuNu (g : Bilin V) (K : Kinematics.DisKinematics V) : Bilin V :=
  linMulLin (g K.k) (g K.kPrime) + linMulLin (g K.kPrime) (g K.k) - (g K.k K.kPrime) • g

@[simp] lemma lMuNu_apply (g : Bilin V) (K : Kinematics.DisKinematics V) (v w : V) :
    lMuNu g K v w = g K.k v * g K.kPrime w + g K.kPrime v * g K.k w
      - g K.k K.kPrime * g v w := by
  simp [lMuNu, sub_eq_add_neg, add_assoc]

lemma lMuNu_isSymm (g : Bilin V) (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) :
    (lMuNu g K).IsSymm := by
  refine { eq := ?_ }
  intro v w
  have hg : ∀ x y : V, g x y = g y x := hSymm.eq
  simp [lMuNu_apply, hg, mul_comm, add_comm]

/-- Contracting `lMuNu` with `q = k - k'` in the first slot leaves only lepton-mass terms:
`q^μ L_{μν} = k² k'_ν - k'² k_ν`. -/
lemma lMuNu_apply_q_left (g : Bilin V) (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm)
    (w : V) :
    lMuNu g K K.q w = g K.k K.k * g K.kPrime w - g K.kPrime K.kPrime * g K.k w := by
  simp only [lMuNu_apply, K.q_eq_sub, map_sub, LinearMap.sub_apply, hSymm.eq K.kPrime K.k]
  ring

/-- Contracting `lMuNu` with `q = k - k'` in the second slot leaves only lepton-mass terms:
`L_{μν} q^ν = k² k'_μ - k'² k_μ`. -/
lemma lMuNu_apply_q_right (g : Bilin V) (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm)
    (v : V) :
    lMuNu g K v K.q = g K.k K.k * g K.kPrime v - g K.kPrime K.kPrime * g K.k v := by
  rw [(lMuNu_isSymm g K hSymm).eq v K.q, lMuNu_apply_q_left g K hSymm]

/-!

### The vector/axial-vector leptonic tensor

For a lepton-side vertex `γ^μ (c_V - c_A γ₅)` the spin trace over massless leptons is

  `(c_V² + c_A²) (k^μ k'^ν + k'^μ k^ν - (k·k') g^{μν}) ± 2 i c_V c_A ε^{μναβ} k_α k'_β`,

up to the overall factor `4` of the trace. The symmetric part is the vector-exchange tensor
`lMuNu` rescaled by `c_V² + c_A²`; the antisymmetric part is proportional to the parity-odd
structure `ε(·, ·, k, k')`. As for the hadronic tensor, the tensor is represented by a real
bilinear form. Its antisymmetric part models `i ε^{μναβ} k_α k'_β` with the factor `i`
*dropped*, not absorbed: the alternating four-form `ε`, supplied as data, is real-valued, and
only the real sign conventions for `ε^{0123}` and for `γ₅` sit in the choice of `ε`.
Contracting this parity-odd part with another real parity-odd structure modelled the same way
must therefore restore the compensating factor `i² = -1`. Lepton-mass terms of the trace are
not included.
The formula follows from the four-slash trace identities
`spaceTime.γ.Trace.slash_mul_slash_mul_slash_mul_slash_trace` and
`spaceTime.γ.Trace.gamma5_slash_mul_slash_mul_slash_mul_slash_trace` on `Lorentz.Vector 3`;
`lMuNuVA` is defined by the formula on an abstract `V` and is not derived from them here.
See Halzen & Martin, *Quarks and Leptons* (1984), and Devenish & Cooper-Sarkar, *Deep Inelastic
Scattering* (2004), ch. 3.

-/

/-- The parity-odd leptonic structure `(v, w) ↦ ε(v, w, k, k')`, the contraction of an
alternating four-form `ε` with the incoming and outgoing lepton momenta. -/
def lMuNuOdd (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V) : Bilin V :=
  ε.bilinMap ![K.k, K.kPrime]

/-- Pointwise value of the parity-odd leptonic structure. -/
lemma lMuNuOdd_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V) (v w : V) :
    lMuNuOdd ε K v w = ε ![v, w, K.k, K.kPrime] :=
  ε.bilinMap_apply _ v w

/-- Expressing the outgoing momentum as `k - q`, alternation gives the odd leptonic
tensor with the transfer and incoming momentum as the fixed arguments. -/
lemma lMuNuOdd_eq_bilinMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V) :
    lMuNuOdd ε K = ε.bilinMap ![K.q, K.k] := by
  rw [lMuNuOdd, K.kPrime_eq, AlternatingMap.bilinMap_pair_sub_snd,
    AlternatingMap.bilinMap_pair_self]
  have h : ![K.q, K.k] = ![K.k, K.q] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [h, AlternatingMap.bilinMap_comp_swap _ _ (by decide : (0 : Fin 2) ≠ 1)]
  ext v w
  simp

/-- The parity-odd leptonic structure is alternating. -/
lemma isAlt_lMuNuOdd (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V) :
    (lMuNuOdd ε K).IsAlt :=
  ε.isAlt_bilinMap _

/-- The parity-odd leptonic structure vanishes on the diagonal. -/
@[simp] lemma lMuNuOdd_apply_self (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V)
    (v : V) : lMuNuOdd ε K v v = 0 :=
  ε.bilinMap_apply_self _ v

/-- The parity-odd leptonic structure annihilates `k` in its first slot. -/
@[simp] lemma lMuNuOdd_apply_k_left_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (w : V) : lMuNuOdd ε K K.k w = 0 :=
  ε.bilinMap_apply_left_eq_zero ![K.k, K.kPrime] 0 w

/-- The parity-odd leptonic structure annihilates `k'` in its first slot. -/
@[simp] lemma lMuNuOdd_apply_kPrime_left_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (w : V) : lMuNuOdd ε K K.kPrime w = 0 :=
  ε.bilinMap_apply_left_eq_zero ![K.k, K.kPrime] 1 w

/-- The parity-odd leptonic structure annihilates `k` in its second slot. -/
@[simp] lemma lMuNuOdd_apply_k_right_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (v : V) : lMuNuOdd ε K v K.k = 0 :=
  ε.bilinMap_apply_right_eq_zero ![K.k, K.kPrime] 0 v

/-- The parity-odd leptonic structure annihilates `k'` in its second slot. -/
@[simp] lemma lMuNuOdd_apply_kPrime_right_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (v : V) : lMuNuOdd ε K v K.kPrime = 0 :=
  ε.bilinMap_apply_right_eq_zero ![K.k, K.kPrime] 1 v

/-- The parity-odd leptonic structure is conserved in its first slot, for any lepton masses. -/
@[simp] lemma lMuNuOdd_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (w : V) : lMuNuOdd ε K K.q w = 0 := by
  simp [K.q_eq_sub]

/-- The parity-odd leptonic structure is conserved in its second slot, for any lepton
masses. -/
@[simp] lemma lMuNuOdd_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (v : V) : lMuNuOdd ε K v K.q = 0 := by
  simp [K.q_eq_sub]

/-- The parity-odd leptonic structure is not identically zero: some alternating four-form on
`ℝ⁴` gives a nonzero one. -/
lemma exists_lMuNuOdd_ne_zero :
    ∃ (ε : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics (Fin 4 → ℝ)),
      lMuNuOdd ε K ≠ 0 := by
  let e := Pi.basisFun ℝ (Fin 4)
  refine ⟨e.det, ⟨0, 0, e 2, e 3, e 2 - e 3, rfl⟩, fun h => ?_⟩
  have h0 := LinearMap.congr_fun₂ h (e 0) (e 1)
  have he : ⇑e = ![e 0, e 1, e 2, e 3] := (FinVec.etaExpand_eq _).symm
  rw [lMuNuOdd_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h0
  simp only [← he, Module.Basis.det_self] at h0
  exact one_ne_zero h0

/-- A model of the spin-summed leptonic tensor of a massless lepton coupling through the vertex
`γ^μ (c_V - c_A γ₅)`, up to the trace's overall factor `4` and with the parity-odd part given
by the supplied alternating form `ε` (see the section docstring for the normalization and the
dropped factor `i`). For symmetric `g` its symmetric part is `(c_V² + c_A²) lMuNu` and its
antisymmetric part is `2 c_V c_A` times the parity-odd structure `lMuNuOdd ε K`
(`inv_two_smul_lMuNuVA_add_flip`, `inv_two_smul_lMuNuVA_sub_flip`). -/
def lMuNuVA (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V)
    (cV cA : ℝ) : Bilin V :=
  (cV ^ 2 + cA ^ 2) • lMuNu g K + (2 * cV * cA) • lMuNuOdd ε K

/-- The vector/axial-vector leptonic tensor as a combination of bilinear forms. -/
lemma lMuNuVA_def (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V)
    (cV cA : ℝ) :
    lMuNuVA g ε K cV cA = (cV ^ 2 + cA ^ 2) • lMuNu g K + (2 * cV * cA) • lMuNuOdd ε K :=
  (rfl)

/-- Pointwise value of the vector/axial-vector leptonic tensor. -/
@[simp] lemma lMuNuVA_apply (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (cV cA : ℝ) (v w : V) :
    lMuNuVA g ε K cV cA v w
      = (cV ^ 2 + cA ^ 2) * lMuNu g K v w + 2 * cV * cA * lMuNuOdd ε K v w := by
  simp [lMuNuVA_def]

/-- A pure vector coupling of unit strength gives back the vector-exchange tensor `lMuNu`. -/
@[simp] lemma lMuNuVA_one_zero (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) : lMuNuVA g ε K 1 0 = lMuNu g K := by
  simp [lMuNuVA_def]

/-- Exchanging the arguments of the vector/axial-vector leptonic tensor reverses the sign of its
parity-odd part. -/
lemma lMuNuVA_flip (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : Kinematics.DisKinematics V)
    (hSymm : g.IsSymm) (cV cA : ℝ) :
    (lMuNuVA g ε K cV cA).flip
      = (cV ^ 2 + cA ^ 2) • lMuNu g K - (2 * cV * cA) • lMuNuOdd ε K := by
  rw [lMuNuVA_def]
  exact flip_add_smul_of_isSymm_of_isAlt ((lMuNu_isSymm g K hSymm).smul _)
    (isAlt_lMuNuOdd ε K) _

/-- The symmetric part of the vector/axial-vector leptonic tensor is `(c_V² + c_A²) lMuNu`. -/
theorem inv_two_smul_lMuNuVA_add_flip (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (cV cA : ℝ) :
    (2 : ℝ)⁻¹ • (lMuNuVA g ε K cV cA + (lMuNuVA g ε K cV cA).flip)
      = (cV ^ 2 + cA ^ 2) • lMuNu g K := by
  rw [lMuNuVA_def]
  exact inv_two_smul_add_flip_of_isSymm_of_isAlt ((lMuNu_isSymm g K hSymm).smul _)
    (isAlt_lMuNuOdd ε K) _

/-- The antisymmetric part of the vector/axial-vector leptonic tensor is `2 c_V c_A` times the
parity-odd structure `ε(·, ·, k, k')`. -/
theorem inv_two_smul_lMuNuVA_sub_flip (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (cV cA : ℝ) :
    (2 : ℝ)⁻¹ • (lMuNuVA g ε K cV cA - (lMuNuVA g ε K cV cA).flip)
      = (2 * cV * cA) • lMuNuOdd ε K := by
  rw [lMuNuVA_def]
  exact inv_two_smul_sub_flip_of_isSymm_of_isAlt ((lMuNu_isSymm g K hSymm).smul _)
    (isAlt_lMuNuOdd ε K) _

/-- Contracting the vector/axial-vector leptonic tensor with `q = k - k'` in the first slot
leaves only the lepton-mass terms of its symmetric part. -/
theorem lMuNuVA_apply_q_left (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (cV cA : ℝ) (w : V) :
    lMuNuVA g ε K cV cA K.q w
      = (cV ^ 2 + cA ^ 2) * (g K.k K.k * g K.kPrime w - g K.kPrime K.kPrime * g K.k w) := by
  rw [lMuNuVA_apply, lMuNu_apply_q_left g K hSymm, lMuNuOdd_conserved_left, mul_zero,
    add_zero]

/-- Contracting the vector/axial-vector leptonic tensor with `q = k - k'` in the second slot
leaves only the lepton-mass terms of its symmetric part. -/
theorem lMuNuVA_apply_q_right (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (cV cA : ℝ) (v : V) :
    lMuNuVA g ε K cV cA v K.q
      = (cV ^ 2 + cA ^ 2) * (g K.k K.k * g K.kPrime v - g K.kPrime K.kPrime * g K.k v) := by
  rw [lMuNuVA_apply, lMuNu_apply_q_right g K hSymm, lMuNuOdd_conserved_right, mul_zero,
    add_zero]

/-- For massless leptons the vector/axial-vector leptonic tensor is conserved in its first
slot: `q^μ L_{μν} = 0`. -/
theorem lMuNuVA_conserved_left (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (cV cA : ℝ) (w : V) :
    lMuNuVA g ε K cV cA K.q w = 0 := by
  simp [lMuNuVA_apply_q_left g ε K hSymm, hk, hk']

/-- For massless leptons the vector/axial-vector leptonic tensor is conserved in its second
slot: `L_{μν} q^ν = 0`. -/
theorem lMuNuVA_conserved_right (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : Kinematics.DisKinematics V) (hSymm : g.IsSymm) (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (cV cA : ℝ) (v : V) :
    lMuNuVA g ε K cV cA v K.q = 0 := by
  simp [lMuNuVA_apply_q_right g ε K hSymm, hk, hk']

end Leptonic

namespace Hadronic

variable {V}

open Kinematics

/-!

## The `Q²` sign convention

`Kinematics.DisKinematics.Q2` is defined as `- g K.q K.q`. Every lemma below is stated in
terms of `g K.q K.q` directly, with `q_sq_eq_neg_Q2` available to translate.

-/

/-- The repository's hard-scale convention: `g q q = - Q²`. -/
lemma q_sq_eq_neg_Q2 (g : Bilin V) (K : DisKinematics V) :
    g K.q K.q = - K.Q2 g := by
  unfold Kinematics.DisKinematics.Q2
  ring

/-- `Q² ≠ 0` is the same hypothesis as `g q q ≠ 0`. -/
lemma q_sq_ne_zero_iff (g : Bilin V) (K : DisKinematics V) :
    g K.q K.q ≠ 0 ↔ K.Q2 g ≠ 0 := by
  rw [q_sq_eq_neg_Q2, neg_ne_zero]

/-!

## The transverse basis

-/

/-- The transverse metric projector `-g^{μν} + q^μ q^ν / q²`, written in the `+---`
convention of `Kinematics` (so the `q ⊗ q` coefficient is `(g q q)⁻¹ = -(Q²)⁻¹`). It is
transverse to `q` in both slots whenever `g q q ≠ 0`. -/
noncomputable def transverseMetric (g : Bilin V) (K : DisKinematics V) : Bilin V :=
  (-1 : ℝ) • g + (g K.q K.q)⁻¹ • linMulLin (g K.q) (g K.q)

/-- Pointwise value of the transverse metric projector. -/
lemma transverseMetric_apply (g : Bilin V) (K : DisKinematics V) (v w : V) :
    transverseMetric g K v w = -g v w + (g K.q K.q)⁻¹ * (g K.q v * g K.q w) := by
  simp only [transverseMetric, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    linMulLin_apply]
  ring

/-- The transverse metric projector written with `Q² = - q²`, for comparison with the
literature form `-g^{μν} + q^μ q^ν / q²`. -/
lemma transverseMetric_apply_Q2 (g : Bilin V) (K : DisKinematics V) (v w : V) :
    transverseMetric g K v w = -g v w - (K.Q2 g)⁻¹ * (g K.q v * g K.q w) := by
  rw [transverseMetric_apply, q_sq_eq_neg_Q2, inv_neg]
  ring

/-- The transverse metric projector is transverse in the first slot. -/
lemma transverseMetric_conserved_left (g : Bilin V) (K : DisKinematics V)
    (hQ2 : g K.q K.q ≠ 0) (v : V) :
    transverseMetric g K K.q v = 0 := by
  rw [transverseMetric_apply, inv_mul_cancel_left₀ hQ2]
  ring

/-- The transverse metric projector is transverse in the second slot. This needs symmetry of
`g`: `transverseMetric` is symmetric only because `g` is. -/
lemma transverseMetric_conserved_right (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (v : V) :
    transverseMetric g K v K.q = 0 := by
  rw [transverseMetric_apply, hSymm.eq v K.q, mul_comm (g K.q v) (g K.q K.q),
    inv_mul_cancel_left₀ hQ2]
  ring

/-- The transverse metric projector is symmetric when `g` is. -/
lemma transverseMetric_isSymm (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm) :
    (transverseMetric g K).IsSymm := by
  refine { eq := ?_ }
  intro v w
  have hg : ∀ x y : V, g x y = g y x := hSymm.eq
  simp [transverseMetric_apply, hg, mul_comm]

/-- The transverse part of the hadron momentum: the projection `g.orthogonalProjectionCompl K.q`
of `p` onto the `g`-orthogonal complement of `q`, `p^μ - (p·q / q²) q^μ`. -/
noncomputable def pTransverse (g : Bilin V) (K : DisKinematics V) : V :=
  g.orthogonalProjectionCompl K.q K.p

/-- The transverse hadron momentum is the projection of `p` onto the `g`-orthogonal complement
of `q`. -/
lemma pTransverse_def (g : Bilin V) (K : DisKinematics V) :
    pTransverse g K = g.orthogonalProjectionCompl K.q K.p :=
  (rfl)

/-- The explicit formula `p_T = p - (p·q / q²) q` for the transverse hadron momentum. -/
lemma pTransverse_eq_sub_smul (g : Bilin V) (K : DisKinematics V) :
    pTransverse g K = K.p - (g K.p K.q / g K.q K.q) • K.q :=
  g.orthogonalProjectionCompl_apply _ _

/-- Pointwise pairing of the transverse hadron momentum against a vector. -/
lemma pTransverse_pairing (g : Bilin V) (K : DisKinematics V) (v : V) :
    g (pTransverse g K) v = g K.p v - (g K.p K.q / g K.q K.q) * g K.q v := by
  simp only [pTransverse_eq_sub_smul, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The transverse hadron momentum is `g`-orthogonal to `q`. -/
lemma pTransverse_orthogonal_q (g : Bilin V) (K : DisKinematics V) (hQ2 : g K.q K.q ≠ 0) :
    g (pTransverse g K) K.q = 0 := by
  rw [pTransverse_def]
  exact g.apply_orthogonalProjectionCompl_eq_zero hQ2 K.p

/-- A form conserved in its first slot does not distinguish `p` from `p_T` there. -/
lemma apply_p_eq_apply_pTransverse {g : Bilin V} {K : DisKinematics V} {W : Bilin V}
    {v : V} (hleft : W K.q v = 0) : W K.p v = W (pTransverse g K) v := by
  have hp : K.p = pTransverse g K + (g K.p K.q / g K.q K.q) • K.q := by
    rw [pTransverse_eq_sub_smul, sub_add_cancel]
  rw [hp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hleft, smul_zero,
    add_zero]

/-- A form conserved in both slots takes the same value on the pair `(p_T, p_T)` as on `(p, p)`. -/
lemma apply_pTransverse_pTransverse_eq_apply_p_p {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hleft : ∀ v, W K.q v = 0) (hright : ∀ v, W v K.q = 0) :
    W (pTransverse g K) (pTransverse g K) = W K.p K.p := by
  simp [pTransverse_eq_sub_smul, hleft, hright]

/-- The transverse hadron momentum lies in the plane of `p` and `q`. -/
lemma pTransverse_mem_span_pair (g : Bilin V) (K : DisKinematics V) :
    pTransverse g K ∈ Submodule.span ℝ {K.p, K.q} :=
  g.orthogonalProjectionCompl_mem_span_pair K.q K.p

/-- Within the plane of `p` and `q`, the vectors orthogonal to `q` are the multiples of `p_T`.
This is the converse of `pTransverse_mem_span_pair` together with `pTransverse_orthogonal_q`. -/
lemma exists_eq_smul_pTransverse_of_mem_span_pair {g : Bilin V} {K : DisKinematics V}
    (hQ2 : g K.q K.q ≠ 0) {v : V} (hv : g v K.q = 0)
    (hspan : v ∈ Submodule.span ℝ {K.p, K.q}) : ∃ a : ℝ, v = a • pTransverse g K :=
  g.exists_eq_smul_orthogonalProjectionCompl_of_mem_span_pair hQ2 hv hspan

/-- The `g`-norm of the transverse hadron momentum, in division-free form:
`q² (p_T · p_T) = q² M² - (p·q)²`. -/
lemma q_sq_mul_pTransverse_self (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) :
    g K.q K.q * g (pTransverse g K) (pTransverse g K)
      = g K.q K.q * g K.p K.p - g K.p K.q ^ 2 := by
  rw [pTransverse_def, g.orthogonalProjectionCompl_pairing K.q K.p K.p,
    hSymm.eq K.q K.p]
  field_simp

/-- The same statement written with the hard scale: `Q² (p_T · p_T) = Q² M² + (p·q)²`. For a
spacelike probe its sign is that of `p_T · p_T` (`pTransverse_self_pos_iff`). -/
lemma Q2_mul_pTransverse_self (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) :
    K.Q2 g * g (pTransverse g K) (pTransverse g K)
      = K.Q2 g * g K.p K.p + g K.p K.q ^ 2 := by
  have h := q_sq_mul_pTransverse_self g K hSymm hQ2
  rw [q_sq_eq_neg_Q2 g K] at h
  linear_combination -h

/-- **The `g`-norm of the transverse hadron momentum.** The `g`-norm of `p_T` is its massless
value `(p·q)² / Q²` times the target-mass factor `1 + 4 M² x² / Q²`, with `M² = g p p`. The same
factor is the one by which `Longitudinal.FLExact` weights `F₂` relative to `Longitudinal.FL`. -/
theorem pTransverse_self_eq (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) :
    g (pTransverse g K) (pTransverse g K)
      = g K.p K.q ^ 2 / K.Q2 g * (1 + 4 * g K.p K.p * K.xBj g ^ 2 / K.Q2 g) := by
  have hQne : K.Q2 g ≠ 0 := (q_sq_ne_zero_iff g K).mp hQ2
  have h1 := Q2_mul_pTransverse_self g K hSymm hQ2
  have h2 := K.two_xBj_mul_pq g hpq
  field_simp
  linear_combination K.Q2 g * h1 - g K.p K.p * (2 * K.xBj g * g K.p K.q + K.Q2 g) * h2

/-- For a spacelike probe the transverse hadron momentum `p_T` is timelike exactly when
`0 < Q² M² + (p·q)²`, with `M² = g p p`. -/
lemma pTransverse_self_pos_iff (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm)
    (hQ2 : 0 < K.Q2 g) :
    0 < g (pTransverse g K) (pTransverse g K) ↔ 0 < K.Q2 g * g K.p K.p + g K.p K.q ^ 2 := by
  rw [← Q2_mul_pTransverse_self g K hSymm ((q_sq_ne_zero_iff g K).mpr hQ2.ne'),
    mul_pos_iff_of_pos_left hQ2]

/-- For a spacelike probe that is not orthogonal to the target momentum (`p·q ≠ 0`) and a
target of non-negative mass squared the transverse hadron momentum `p_T` has positive `g`-norm. -/
lemma pTransverse_self_pos (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm)
    (hQ2 : 0 < K.Q2 g) (hpq : g K.p K.q ≠ 0) (hM : 0 ≤ g K.p K.p) :
    0 < g (pTransverse g K) (pTransverse g K) :=
  (pTransverse_self_pos_iff g K hSymm hQ2).mpr (by positivity)

/-!

## Lorentz covariance

Covariance of the hadronic tensor is the statement that `W` is built only out of `g`, `p` and
`q`: it is invariant under every `g`-isometry that fixes `p` and `q`. This replaces the
`lorentzCovariant : Prop` placeholder that previously stood in `Assumptions` and carried no
information (any such field is satisfiable by `True`). `IsProperLorentzCovariant` asks only
for invariance under the stabilizer elements of determinant one; it is the covariance of the
parity-odd sector, treated in `Tensors.ParityOdd`.

-/

/-- A `g`-isometry fixing both hadron and probe momenta, i.e. an element of the stabilizer of
the kinematics inside the isometry group of `g`: the stabilizer
`LinearMap.BilinForm.IsPairStabilizer` of the pair `(p, q)`. -/
abbrev IsKinematicStabilizer (g : Bilin V) (K : DisKinematics V) (f : V →ₗ[ℝ] V) : Prop :=
  g.IsPairStabilizer K.p K.q f

/-- Lorentz covariance of a hadronic tensor, stated concretely: `W` is invariant under every
`g`-isometry fixing `p` and `q`. -/
def IsLorentzCovariant (g : Bilin V) (K : DisKinematics V) (W : Bilin V) : Prop :=
  ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f → ∀ v w : V, W (f v) (f w) = W v w

/-- Proper Lorentz covariance of a hadronic tensor: `W` is invariant under every `g`-isometry
of determinant one fixing `p` and `q`. This is the covariance of a parity-violating
interaction, which need not respect the reflections allowed by `IsLorentzCovariant`. Outside
finite dimension Mathlib's `LinearMap.det` is `1` for every map, so there the condition
coincides with `IsLorentzCovariant`. -/
def IsProperLorentzCovariant (g : Bilin V) (K : DisKinematics V) (W : Bilin V) : Prop :=
  ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f → LinearMap.det f = 1 →
    ∀ v w : V, W (f v) (f w) = W v w

/-- Full covariance implies proper covariance. -/
lemma IsLorentzCovariant.isProperLorentzCovariant {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hW : IsLorentzCovariant g K W) : IsProperLorentzCovariant g K W :=
  fun f hf _ => hW f hf

/-- Proper covariance is preserved by scalar multiples. -/
lemma IsProperLorentzCovariant.smul {g : Bilin V} {K : DisKinematics V} {W : Bilin V}
    (hW : IsProperLorentzCovariant g K W) (c : ℝ) : IsProperLorentzCovariant g K (c • W) := by
  intro f hf hdet v w
  simp only [LinearMap.smul_apply, hW f hf hdet v w]

/-- Proper covariance is preserved by sums. -/
lemma IsProperLorentzCovariant.add {g : Bilin V} {K : DisKinematics V} {W W' : Bilin V}
    (hW : IsProperLorentzCovariant g K W) (hW' : IsProperLorentzCovariant g K W') :
    IsProperLorentzCovariant g K (W + W') := by
  intro f hf hdet v w
  simp only [LinearMap.add_apply, hW f hf hdet v w, hW' f hf hdet v w]

/-- Proper covariance is preserved by negation. -/
lemma IsProperLorentzCovariant.neg {g : Bilin V} {K : DisKinematics V} {W : Bilin V}
    (hW : IsProperLorentzCovariant g K W) : IsProperLorentzCovariant g K (-W) := by
  intro f hf hdet v w
  simp only [LinearMap.neg_apply, hW f hf hdet v w]

/-- Proper covariance is preserved by differences. -/
lemma IsProperLorentzCovariant.sub {g : Bilin V} {K : DisKinematics V} {W W' : Bilin V}
    (hW : IsProperLorentzCovariant g K W) (hW' : IsProperLorentzCovariant g K W') :
    IsProperLorentzCovariant g K (W - W') :=
  sub_eq_add_neg W W' ▸ hW.add hW'.neg

/-- Proper covariance is preserved by exchanging the two slots. -/
lemma IsProperLorentzCovariant.flip {g : Bilin V} {K : DisKinematics V} {W : Bilin V}
    (hW : IsProperLorentzCovariant g K W) : IsProperLorentzCovariant g K W.flip := by
  intro f hf hdet v w
  simp only [LinearMap.BilinForm.flip_apply]
  exact hW f hf hdet w v

/-- Pairing against a vector fixed by a stabilizer element is invariant. -/
lemma pairing_invariant_of_fixed (g : Bilin V) (K : DisKinematics V) {f : V →ₗ[ℝ] V}
    (hf : IsKinematicStabilizer g K f) {a : V} (ha : f a = a) (v : V) :
    g a (f v) = g a v := by
  calc g a (f v) = g (f a) (f v) := by rw [ha]
    _ = g a v := hf.isOrthogonal a v

/-- A stabilizer element fixes the transverse hadron momentum. -/
lemma stabilizer_fixes_pTransverse (g : Bilin V) (K : DisKinematics V) {f : V →ₗ[ℝ] V}
    (hf : IsKinematicStabilizer g K f) :
    f (pTransverse g K) = pTransverse g K := by
  simp only [pTransverse_eq_sub_smul, map_sub, map_smul, hf.fixes_left,
    hf.fixes_right]

/-- A properly covariant tensor annihilates `p_T` against any vector that a determinant-one
stabilizer element reverses: the component is both invariant under the element and negated
by it. -/
lemma IsProperLorentzCovariant.apply_pTransverse_eq_zero_of_apply_eq_neg {g : Bilin V}
    {K : DisKinematics V} {W : Bilin V} (hW : IsProperLorentzCovariant g K W)
    {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) (hdet : LinearMap.det f = 1)
    {u : V} (hfu : f u = -u) : W (pTransverse g K) u = 0 :=
  Bilin.apply_eq_zero_of_apply_eq_self_of_apply_eq_neg (hW f hf hdet _ _)
    (stabilizer_fixes_pTransverse g K hf) hfu

/-- A properly covariant tensor annihilates `p_T` in the second slot against any vector that a
determinant-one stabilizer element reverses. -/
lemma IsProperLorentzCovariant.apply_pTransverse_right_eq_zero_of_apply_eq_neg {g : Bilin V}
    {K : DisKinematics V} {W : Bilin V} (hW : IsProperLorentzCovariant g K W)
    {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) (hdet : LinearMap.det f = 1)
    {u : V} (hfu : f u = -u) : W u (pTransverse g K) = 0 := by
  rw [← LinearMap.BilinForm.flip_apply]
  exact hW.flip.apply_pTransverse_eq_zero_of_apply_eq_neg hf hdet hfu

/-- The transverse metric projector is Lorentz covariant. -/
lemma transverseMetric_isLorentzCovariant (g : Bilin V) (K : DisKinematics V) :
    IsLorentzCovariant g K (transverseMetric g K) := by
  intro f hf v w
  rw [transverseMetric_apply, transverseMetric_apply, hf.isOrthogonal v w,
    pairing_invariant_of_fixed g K hf hf.fixes_right v,
    pairing_invariant_of_fixed g K hf hf.fixes_right w]

/-- The transverse hadron rank-one tensor is Lorentz covariant. -/
lemma linMulLin_pTransverse_isLorentzCovariant (g : Bilin V) (K : DisKinematics V) :
    IsLorentzCovariant g K (linMulLin (g (pTransverse g K)) (g (pTransverse g K))) := by
  intro f hf v w
  rw [linMulLin_apply, linMulLin_apply,
    pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf) v,
    pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf) w]

/-- A spectator vector — one `g`-orthogonal to `q` and to `p_T` — is `g`-orthogonal to `p`. -/
lemma apply_p_eq_zero_of_spectator (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) {u : V} (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0) :
    g u K.p = 0 := by
  rw [pTransverse_pairing, huq, mul_zero, sub_zero] at huT
  rw [hSymm.eq u K.p, huT]

/-- **Covariance has content.** A Lorentz-covariant tensor has no mixed component between a
spectator direction `u` — one `g`-orthogonal to `q` and to `p_T`, and non-null when non-zero —
and any vector `g`-orthogonal to `u`: the reflection in `u` is a stabilizer element that
reverses `u` and fixes `v`, so covariance forces `W u v = - W u v`. This is the step that
removes the `p^μ u^ν` and off-diagonal spectator structures from a general symmetric
conserved tensor. -/
theorem covariant_spectator_offDiagonal_zero (g : Bilin V) (K : DisKinematics V) (W : Bilin V)
    (hSymm : g.IsSymm) (hW : IsLorentzCovariant g K W) {u v : V} (hu : u ≠ 0 → g u u ≠ 0)
    (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0) (huv : g u v = 0) :
    W u v = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  have hf : IsKinematicStabilizer g K (g.reflection u) :=
    g.isPairStabilizer_reflection hSymm u
      (apply_p_eq_zero_of_spectator g K hSymm huq huT) (by rw [hSymm.eq, huq])
  have h := hW _ hf u v
  rw [g.reflection_apply_self u (hu hu0), g.reflection_apply_of_orthogonal u v huv,
    map_neg, LinearMap.neg_apply] at h
  -- `h : -W u v = W u v`
  linarith

/-!

## The hadronic tensor and its `F1`/`F2` decomposition

-/

/-- Assumptions on an abstract hadronic tensor: Lorentz covariance in the concrete sense of
`IsLorentzCovariant`, current conservation in both slots, and symmetry (the parity-even,
electromagnetic case). -/
structure Assumptions (g : Bilin V) (K : DisKinematics V) (W : Bilin V) : Prop where
  /-- Invariance under every `g`-isometry fixing `p` and `q`. -/
  covariant : IsLorentzCovariant g K W
  /-- Current conservation in the first tensor slot. -/
  conserved_left : ∀ v : V, W K.q v = 0
  /-- Current conservation in the second tensor slot. -/
  conserved_right : ∀ v : V, W v K.q = 0
  /-- Symmetry of the hadronic tensor. -/
  symm : W.IsSymm

/-- Pointwise `F1`/`F2` decomposition relation in the transverse basis. `F2` here carries the
literature's `1/(p·q)` normalization: it is `F₂/(p·q)`. -/
def IsF1F2Decomposition
    (g : Bilin V) (K : DisKinematics V) (W : Bilin V) (F1 F2 : ℝ) : Prop :=
  ∀ v w : V, W v w = F1 * transverseMetric g K v w
    + F2 * (g (pTransverse g K) v * g (pTransverse g K) w)

open LinearMap (applyₗ)

/-- Transverse absorption along a spectator `e`, divided by its squared spatial length. -/
@[no_expose] noncomputable def projectedF1 (g : Bilin V) (e : V) : Bilin V →ₗ[ℝ] ℝ :=
  (-g e e)⁻¹ • (applyₗ e ∘ₗ applyₗ e)

@[simp] lemma projectedF1_apply (g : Bilin V) (e : V) (W : Bilin V) :
    projectedF1 g e W = W e e / (-g e e) := by
  simp [projectedF1, div_eq_inv_mul]

/-- The coefficient of `p_T ⊗ p_T` obtained from the longitudinal measurement and `F₁`.
Multiplication by `p·q` gives the physical `F₂`. The coefficient itself requires no
division by `p·q`. -/
@[no_expose] noncomputable def projectedF2Coeff (g : Bilin V) (K : DisKinematics V) (e : V) :
    Bilin V →ₗ[ℝ] ℝ :=
  let t := pTransverse g K
  (g t t)⁻¹ • ((g t t)⁻¹ • (applyₗ t ∘ₗ applyₗ t) + projectedF1 g e)

@[simp] lemma projectedF2Coeff_apply (g : Bilin V) (K : DisKinematics V) (e : V) (W : Bilin V) :
    projectedF2Coeff g K e W =
      (W (pTransverse g K) (pTransverse g K) / g (pTransverse g K) (pTransverse g K) +
        projectedF1 g e W) / g (pTransverse g K) (pTransverse g K) := by
  simp [projectedF2Coeff, div_eq_inv_mul, mul_add]

/-- One concrete representative built from `F1` and `F2` coefficients in the transverse
basis. `F2` carries the literature's `1/(p·q)` normalization. -/
noncomputable def fromF1F2
    (g : Bilin V) (K : DisKinematics V) (F1 F2 : ℝ) : Bilin V :=
  F1 • transverseMetric g K +
    F2 • linMulLin (g (pTransverse g K)) (g (pTransverse g K))

/-- Pointwise value of the transverse-basis representative. -/
lemma fromF1F2_apply (g : Bilin V) (K : DisKinematics V) (F1 F2 : ℝ) (v w : V) :
    fromF1F2 g K F1 F2 v w = F1 * transverseMetric g K v w
      + F2 * (g (pTransverse g K) v * g (pTransverse g K) w) := by
  simp only [fromF1F2, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    linMulLin_apply]

/-- The transverse-basis representative vanishes when both coefficients vanish. -/
@[simp] lemma fromF1F2_zero_zero (g : Bilin V) (K : DisKinematics V) : fromF1F2 g K 0 0 = 0 := by
  simp only [fromF1F2, zero_smul, add_zero]

/-- The transverse-basis representative decomposes with the coefficients it was built from. -/
lemma fromF1F2_isDecomposition
    (g : Bilin V) (K : DisKinematics V) (F1 F2 : ℝ) :
    IsF1F2Decomposition g K (fromF1F2 g K F1 F2) F1 F2 := by
  intro v w
  rw [fromF1F2_apply]

/-- A tensor decomposing on the transverse basis is the representative `fromF1F2` with the same
coefficients. This is the bridge from the pointwise predicate to the canonical representative,
the converse of `fromF1F2_isDecomposition`. -/
theorem IsF1F2Decomposition.eq {g : Bilin V} {K : DisKinematics V} {W : Bilin V} {F1 F2 : ℝ}
    (h : IsF1F2Decomposition g K W F1 F2) : W = fromF1F2 g K F1 F2 :=
  LinearMap.ext₂ fun v w => by rw [h, fromF1F2_apply]

/-- The transverse-basis representative is conserved in the first slot. -/
lemma fromF1F2_conserved_left (g : Bilin V) (K : DisKinematics V) (hQ2 : g K.q K.q ≠ 0)
    (F1 F2 : ℝ) (v : V) :
    fromF1F2 g K F1 F2 K.q v = 0 := by
  rw [fromF1F2_apply, transverseMetric_conserved_left g K hQ2 v,
    pTransverse_orthogonal_q g K hQ2]
  ring

/-- The transverse-basis representative is conserved in the second slot. -/
lemma fromF1F2_conserved_right (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (F1 F2 : ℝ) (v : V) :
    fromF1F2 g K F1 F2 v K.q = 0 := by
  rw [fromF1F2_apply, transverseMetric_conserved_right g K hSymm hQ2 v,
    pTransverse_orthogonal_q g K hQ2]
  ring

/-- The transverse-basis representative is symmetric when `g` is. -/
lemma fromF1F2_isSymm (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm) (F1 F2 : ℝ) :
    (fromF1F2 g K F1 F2).IsSymm := by
  refine { eq := ?_ }
  intro v w
  have hg : ∀ x y : V, g x y = g y x := hSymm.eq
  simp [fromF1F2_apply, transverseMetric_apply, hg, mul_comm]

/-- A tensor admitting an `F1`/`F2` decomposition is symmetric when the metric is. -/
lemma IsF1F2Decomposition.isSymm {g : Bilin V} {K : DisKinematics V} {W : Bilin V}
    {F1 F2 : ℝ} (hW : IsF1F2Decomposition g K W F1 F2) (hg : g.IsSymm) : W.IsSymm := by
  rw [hW.eq]
  exact fromF1F2_isSymm g K hg F1 F2

/-- The transverse-basis representative is Lorentz covariant. -/
lemma fromF1F2_isLorentzCovariant (g : Bilin V) (K : DisKinematics V) (F1 F2 : ℝ) :
    IsLorentzCovariant g K (fromF1F2 g K F1 F2) := by
  intro f hf v w
  rw [fromF1F2_apply, fromF1F2_apply, transverseMetric_isLorentzCovariant g K f hf v w,
    pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf) v,
    pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf) w]

/-- **`Assumptions` is instantiable in the transverse basis, for every pair of structure
functions.** This is the statement that fails in the non-transverse basis
`F1 • g + F2 • linMulLin (g p) (g p)`, where `conserved_left` forces `F1 = 0` and
`F2 * g p q = 0`.
The only hypotheses are symmetry of `g` and `Q² ≠ 0`. -/
theorem assumptions_fromF1F2 (g : Bilin V) (K : DisKinematics V) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (F1 F2 : ℝ) :
    Assumptions g K (fromF1F2 g K F1 F2) :=
  { covariant := fromF1F2_isLorentzCovariant g K F1 F2
    conserved_left := fromF1F2_conserved_left g K hQ2 F1 F2
    conserved_right := fromF1F2_conserved_right g K hSymm hQ2 F1 F2
    symm := fromF1F2_isSymm g K hSymm F1 F2 }

/-- On a spectator direction `e`, `g`-orthogonal to `q` and to `p_T`, a tensor with an
`F1`/`F2` decomposition takes the value `-(e·e) F1`: only the transverse projector sees `e`.
On a unit spacelike spectator (`e·e = -1`) this is `F1`, the transverse absorption. -/
lemma apply_self_of_isF1F2Decomposition_of_spectator (g : Bilin V) (K : DisKinematics V)
    {W : Bilin V} {F1 F2 : ℝ} (hW : IsF1F2Decomposition g K W F1 F2) {e : V}
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) :
    W e e = -g e e * F1 := by
  rw [hW, transverseMetric_apply, hqe, hTe]
  ring

/-- The transverse projector `-g + q ⊗ q / q²` acts as minus the identity on the transverse
hadron momentum, because `p_T` is orthogonal to `q`. -/
lemma transverseMetric_pTransverse_self (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) :
    transverseMetric g K (pTransverse g K) (pTransverse g K)
      = - g (pTransverse g K) (pTransverse g K) := by
  have hqpT : g K.q (pTransverse g K) = 0 := by
    rw [hSymm.eq K.q (pTransverse g K)]
    exact pTransverse_orthogonal_q g K hQ2
  rw [transverseMetric_apply, hqpT]
  ring

/-- Value of a decomposed hadronic tensor on `(p_T, p_T)`, the longitudinal polarization
direction of the virtual photon. -/
lemma apply_pTransverse_self (g : Bilin V) (K : DisKinematics V) (W : Bilin V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (F1 F2c : ℝ)
    (hW : IsF1F2Decomposition g K W F1 F2c) :
    W (pTransverse g K) (pTransverse g K)
      = g (pTransverse g K) (pTransverse g K)
        * (F2c * g (pTransverse g K) (pTransverse g K) - F1) := by
  rw [hW (pTransverse g K) (pTransverse g K),
    transverseMetric_pTransverse_self g K hSymm hQ2]
  ring

/-- **Orthogonal splitting along `p_T` and `q`.** When `q` and `p_T` are non-null, every vector
splits as `v = a p_T + b q + u` with `u` `g`-orthogonal to `p_T` and to `q`, which is the
`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl` that `SpectatorAssumptions` extends: since
`g p_T q = 0`, the Gram determinant of `(p_T, q)` is `(p_T·p_T) (q·q) ≠ 0`. -/
lemma isSpanningWithOrthogonalCompl_pTransverse_q (g : Bilin V) (K : DisKinematics V)
    (hqq : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q := by
  refine g.isSpanningWithOrthogonalCompl_of_pairGramDet_ne_zero ?_
  rw [LinearMap.BilinForm.pairGramDet_def, pTransverse_orthogonal_q g K hqq, zero_mul, sub_zero]
  exact mul_ne_zero hTT hqq

/-- **Orthogonal splitting of a decomposed tensor.** Write `v = a p_T + b q + u` with `u`
`g`-orthogonal to `q` and to `p_T` (`isSpanningWithOrthogonalCompl_pTransverse_q`), so that
`a = (p_T·v) / (p_T·p_T)`. A tensor with an `F1`/`F2` decomposition then takes the value
`-(u·u) F1 + a² W(p_T, p_T)` on `v`: the `q` component is invisible and the cross terms
vanish. -/
lemma exists_apply_self_eq_of_isF1F2Decomposition (g : Bilin V) (K : DisKinematics V)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {W : Bilin V} {F1 F2 : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2) (v : V) :
    ∃ u : V, g K.q u = 0 ∧ g (pTransverse g K) u = 0 ∧
      W v v = -g u u * F1 + (g (pTransverse g K) v / g (pTransverse g K) (pTransverse g K)) ^ 2
        * W (pTransverse g K) (pTransverse g K) := by
  obtain ⟨a, b, u, huT, huq, rfl⟩ :=
    (isSpanningWithOrthogonalCompl_pTransverse_q g K hqq hTT).span v
  refine ⟨u, huq, huT, ?_⟩
  have hTq : g (pTransverse g K) K.q = 0 := pTransverse_orthogonal_q g K hqq
  have hqT : g K.q (pTransverse g K) = 0 := by rw [hSymm.eq, hTq]
  rw [hW _ _, hW, transverseMetric_apply, transverseMetric_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hqT, hTq, huq, huT, hSymm.eq u K.q, hSymm.eq u (pTransverse g K)]
  field_simp
  ring

/-- When the spectator subspace is negative semidefinite and contains a spacelike direction,
the tensor is nonnegative on every vector exactly when `F₁` and its longitudinal diagonal
entry are nonnegative. -/
theorem IsF1F2Decomposition.forall_apply_self_nonneg_iff_F1_nonneg_and_apply_pTransverse_nonneg
    {g W : Bilin V} {K : DisKinematics V} {e : V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) :
    (∀ v, 0 ≤ W v v) ↔ 0 ≤ F1 ∧ 0 ≤ W (pTransverse g K) (pTransverse g K) := by
  refine ⟨fun h => ⟨?_, h _⟩, fun ⟨hF1, hL⟩ v => ?_⟩
  · have hWe := h e
    rw [apply_self_of_isF1F2Decomposition_of_spectator g K hW hqe hTe] at hWe
    nlinarith
  obtain ⟨u, hqu, hTu, hWv⟩ :=
    exists_apply_self_eq_of_isF1F2Decomposition g K hSymm hqq hTT hW v
  rw [hWv]
  exact add_nonneg (mul_nonneg (neg_nonneg.mpr (hspec u hqu hTu)) hF1)
    (mul_nonneg (sq_nonneg _) hL)

/-- Assumptions that separate `F1` and `F2` coefficients via probe vectors, stated against
the transverse basis: one pair of vectors sees the projector but not `p_T ⊗ p_T`, and one
pair does the reverse. Its `.linearIndependent` discharges the linear-independence hypothesis
of `decomposition_unique` and `fromF1F2_ne_zero`. -/
abbrev UniquenessAssumptions (g : Bilin V) (K : DisKinematics V) : Type _ :=
  LinearMap.DistinguishingProbes (transverseMetric g K)
    (linMulLin (g (pTransverse g K)) (g (pTransverse g K)))

/-- With the two transverse basis structures linearly independent, the representative
`fromF1F2` determines its coefficients. -/
theorem fromF1F2_inj (g : Bilin V) (K : DisKinematics V)
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))])
    {F1 F2 F1' F2' : ℝ} :
    fromF1F2 g K F1 F2 = fromF1F2 g K F1' F2' ↔ F1 = F1' ∧ F2 = F2' :=
  ⟨fun h => hLI.eq_of_pair (by rwa [fromF1F2, fromF1F2] at h), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- With the two transverse basis structures linearly independent, a decomposition with
`(F1, F2) ≠ (0, 0)` is a non-zero tensor. Together with `assumptions_fromF1F2` this shows
that the transverse decomposition is a non-trivial conserved hadronic tensor. -/
lemma fromF1F2_ne_zero (g : Bilin V) (K : DisKinematics V) (F1 F2 : ℝ)
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))]) (h : F1 ≠ 0 ∨ F2 ≠ 0) :
    fromF1F2 g K F1 F2 ≠ 0 := by
  rw [← fromF1F2_zero_zero g K, Ne, fromF1F2_inj g K hLI]
  exact not_and_or.mpr h

/-- **Uniqueness of the structure functions.** Given linear independence of the transverse
projector and `p_T ⊗ p_T`, the coefficients of a decomposition are pinned. -/
lemma decomposition_unique
    (g : Bilin V) (K : DisKinematics V) (W : Bilin V)
    (F1 F2 F1' F2' : ℝ)
    (hW : IsF1F2Decomposition g K W F1 F2)
    (hW' : IsF1F2Decomposition g K W F1' F2')
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))]) :
    F1 = F1' ∧ F2 = F2' :=
  (fromF1F2_inj g K hLI).mp (hW.eq.symm.trans hW'.eq)

/-- The probe pairs of `UniquenessAssumptions` supplied by one non-null spectator `e`:
`(e, e)` sees only the transverse projector, and `(p_T + e, p_T - (p_T·p_T / e·e) e)` sees only
`p_T ⊗ p_T`, which needs `p_T` to be non-null. -/
noncomputable def uniquenessAssumptionsOfSpectator {g : Bilin V} {K : DisKinematics V}
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    {e : V} (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (he : g e e ≠ 0) :
    UniquenessAssumptions g K where
  v₁ := e
  w₁ := e
  apply₁₁_ne_zero := by
    rw [transverseMetric_apply, heq, mul_zero, mul_zero, add_zero, neg_ne_zero]
    exact he
  apply₂₁_eq_zero := by rw [linMulLin_apply, heT, mul_zero]
  v₂ := pTransverse g K + e
  w₂ := pTransverse g K - (g (pTransverse g K) (pTransverse g K) / g e e) • e
  apply₁₂_eq_zero := by
    have hqT : g K.q (pTransverse g K) = 0 := by
      rw [hSymm.eq, pTransverse_orthogonal_q g K hQ2]
    have heT' : g e (pTransverse g K) = 0 := by rw [hSymm.eq, heT]
    rw [transverseMetric_apply]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul, hqT, heq, heT,
      heT']
    field_simp [he]
    ring
  apply₂₂_ne_zero := by
    rw [linMulLin_apply]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, heT, mul_zero, add_zero, sub_zero]
    exact mul_ne_zero hTT hTT

section uniquenessAssumptionsOfSpectator

variable {g : Bilin V} {K : DisKinematics V} (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {e : V} (heq : g K.q e = 0)
  (heT : g (pTransverse g K) e = 0) (he : g e e ≠ 0)

@[simp] lemma uniquenessAssumptionsOfSpectator_v₁ :
    (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT heq heT he).v₁ = e := (rfl)

@[simp] lemma uniquenessAssumptionsOfSpectator_w₁ :
    (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT heq heT he).w₁ = e := (rfl)

@[simp] lemma uniquenessAssumptionsOfSpectator_v₂ :
    (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT heq heT he).v₂ = pTransverse g K + e :=
  (rfl)

@[simp] lemma uniquenessAssumptionsOfSpectator_w₂ :
    (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT heq heT he).w₂ =
      pTransverse g K - (g (pTransverse g K) (pTransverse g K) / g e e) • e :=
  (rfl)

end uniquenessAssumptionsOfSpectator

/-!

## Exhaustion: covariance and conservation leave exactly two structures

The theorem below shows that `IsF1F2Decomposition` is a *consequence* of `Assumptions`, not
a definition users must posit.

Note that exhaustion is false for an arbitrary abstract `V` and `g`: if the stabilizer of the
kinematics is trivial then `IsLorentzCovariant` is vacuous and any conserved symmetric `W`
qualifies. The three linear-algebra inputs that make the argument go through are collected in
`SpectatorAssumptions`; they hold for `V = Lorentz.Vector 3` with `g` the Minkowski form, `p`
timelike and `q` spacelike, and none of them is the conclusion.

-/

/-- Linear-algebra inputs about the spectator subspace `{p, q}^⊥` needed to turn covariance
plus conservation into the two-structure decomposition. These are facts about `g`, `p`, `q`
and the isometry group — not about the hadronic tensor. Like the inherited spanning condition,
every field is stated for the pair `(p_T, q)`. -/
structure SpectatorAssumptions (g : Bilin V) (K : DisKinematics V) : Prop
    extends g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q where
  /-- The spectator subspace is negative definite — spacelike, in the `+---` convention of
  `Kinematics`. In particular every non-zero spectator direction is non-null, so
  `LinearMap.BilinForm.reflection` supplies a stabilizer element for it. -/
  definite : ∀ u : V, g (pTransverse g K) u = 0 → g K.q u = 0 → u ≠ 0 → g u u < 0
  /-- Witt-type transitivity: the kinematic stabilizer acts transitively on spectator
  vectors of equal norm. -/
  transitive : ∀ u u' : V, g (pTransverse g K) u = 0 → g K.q u = 0 →
    g (pTransverse g K) u' = 0 → g K.q u' = 0 → g u u = g u' u' →
    ∃ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f ∧ f u = u'

/-- Under `SpectatorAssumptions` every non-zero spectator is non-null. -/
lemma SpectatorAssumptions.isAnisotropicOrthogonalCompl {g : Bilin V} {K : DisKinematics V}
    (hS : SpectatorAssumptions g K) : g.IsAnisotropicOrthogonalCompl (pTransverse g K) K.q :=
  ⟨fun u huT huq hu => (hS.definite u huT huq hu).ne⟩

/-- On the spectator subspace a covariant tensor has the same diagonal ratio to `g` in every
direction: for a non-zero spectator `e` and any spectator `u`, `W u u * g e e = W e e * g u u`. -/
lemma IsLorentzCovariant.apply_self_mul_eq_of_spectator {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hW : IsLorentzCovariant g K W) (hS : SpectatorAssumptions g K) {e u : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (he : e ≠ 0)
    (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0) :
    W u u * g e e = W e e * g u u := by
  by_cases hu : u = 0
  · simp [hu]
  have hee := hS.definite e heT heq he
  have huu := hS.definite u huT huq hu
  set s := √(g e e / g u u)
  have hs : s ^ 2 * g u u = g e e := by
    rw [Real.sq_sqrt (div_nonneg_of_nonpos hee.le huu.le), div_mul_cancel₀ _ huu.ne]
  have hsu : g e e = g (s • u) (s • u) :=
    (apply_smul_sqrt_div_self g huu.ne (div_nonneg_of_nonpos hee.le huu.le)).symm
  obtain ⟨f, hf, hfe⟩ := hS.transitive e (s • u) heT heq
    (by rw [map_smul, huT, smul_zero]) (by rw [map_smul, huq, smul_zero]) hsu
  have h := hW f hf e e
  rw [hfe, map_smul, map_smul] at h
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h, ← hs]
  ring

/-- On the spectator subspace a symmetric covariant tensor is proportional to `g`, with the
ratio read off from any non-zero spectator `e`: for spectators `u`, `u'`,
`W u u' * g e e = W e e * g u u'`. The diagonal case `u = u'` is
`IsLorentzCovariant.apply_self_mul_eq_of_spectator`, which needs neither symmetry hypothesis. -/
lemma IsLorentzCovariant.apply_mul_eq_of_spectator {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hW : IsLorentzCovariant g K W) (hSymm : g.IsSymm) (hWSymm : W.IsSymm)
    (hS : SpectatorAssumptions g K) {e u u' : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (he : e ≠ 0)
    (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0)
    (hu'q : g K.q u' = 0) (hu'T : g (pTransverse g K) u' = 0) :
    W u u' * g e e = W e e * g u u' := by
  have hp := hW.apply_self_mul_eq_of_spectator hS heq heT he (u := u + u')
    (by rw [map_add, huq, hu'q, add_zero]) (by rw [map_add, huT, hu'T, add_zero])
  have hm := hW.apply_self_mul_eq_of_spectator hS heq heT he (u := u - u')
    (by rw [map_sub, huq, hu'q, sub_zero]) (by rw [map_sub, huT, hu'T, sub_zero])
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    hWSymm.eq u' u, hSymm.eq u' u] at hp hm
  linear_combination (hp - hm) / 4

/-- **Exhaustion of the transverse basis.** Lorentz covariance, current conservation and
symmetry leave exactly the two transverse structures: under `SpectatorAssumptions` every
hadronic tensor satisfying `Assumptions` has an `F1`/`F2` decomposition, so
`IsF1F2Decomposition` is a consequence of the physical hypotheses rather than an interface.
Together with `decomposition_unique` the coefficients are then determined by `W`. -/
theorem exists_isF1F2Decomposition (g : Bilin V) (K : DisKinematics V) (W : Bilin V)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hS : SpectatorAssumptions g K)
    (hA : Assumptions g K W) :
    ∃ F1 F2 : ℝ, IsF1F2Decomposition g K W F1 F2 := by
  set t := pTransverse g K with ht
  have htq : g t K.q = 0 := pTransverse_orthogonal_q g K hQ2
  have hqt : g K.q t = 0 := by rw [hSymm.eq, htq]
  -- Conservation removes every `q` component. Reflections in spectator directions remove the
  -- mixed components between a spectator and `p_T`.
  have hWut : ∀ u, g K.q u = 0 → g t u = 0 → W u t = 0 := fun u huq huT =>
    covariant_spectator_offDiagonal_zero g K W hSymm hA.covariant
      (hS.isAnisotropicOrthogonalCompl.apply_self_ne_zero u huT huq) huq huT (by rw [hSymm.eq, huT])
  -- By `transitive` and polarization, `W = F1 • (-g)` on the spectator subspace.
  obtain ⟨e, hF1⟩ : ∃ e : V, ∀ u u' : V, g K.q u = 0 → g t u = 0 → g K.q u' = 0 →
      g t u' = 0 → W u u' = projectedF1 g e W * -g u u' := by
    by_cases hne : ∃ e, g K.q e = 0 ∧ g t e = 0 ∧ e ≠ 0
    · obtain ⟨e, heq, heT, he⟩ := hne
      have hee := (hS.definite e heT heq he).ne
      refine ⟨e, fun u u' huq huT hu'q hu'T => ?_⟩
      rw [projectedF1_apply, div_neg_eq_neg_div]
      have h := hA.covariant.apply_mul_eq_of_spectator hSymm hA.symm hS heq heT he
        huq huT hu'q hu'T
      field_simp
      linear_combination h
    · push Not at hne
      exact ⟨0, fun u u' huq huT _ _ => by simp [hne u huq huT]⟩
  -- The `p_T ⊗ p_T` component. If `p_T` is null it is a spectator, hence zero by `definite`.
  have hWtt : W t t = projectedF1 g e W * -g t t +
      projectedF2Coeff g K e W * (g t t * g t t) := by
    by_cases htt : g t t = 0
    · have ht0 : t = 0 := by
        by_contra ht0
        exact (hS.definite t htt hqt ht0).ne htt
      simp [ht0]
    · rw [projectedF2Coeff_apply, ← ht]
      field_simp
      ring
  refine ⟨projectedF1 g e W, projectedF2Coeff g K e W, fun v w => ?_⟩
  obtain ⟨a, b, u, huT, huq, rfl⟩ := hS.span v
  obtain ⟨a', b', u', hu'T, hu'q, rfl⟩ := hS.span w
  rw [← ht] at huT hu'T ⊢
  have huq' : g u K.q = 0 := by rw [hSymm.eq, huq]
  have huT' : g u t = 0 := by rw [hSymm.eq, huT]
  have hWtu' : W t u' = 0 := by rw [hA.symm.eq, hWut u' hu'q hu'T]
  rw [transverseMetric_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hA.conserved_left, hA.conserved_right, hWut u huq huT, hWtu', hF1 u u' huq huT hu'q hu'T,
    hWtt, htq, hqt, huq, huT, hu'q, hu'T, huq', huT']
  field_simp
  ring

/-!

## Audit of `IsLorentzCovariant`: what the predicate does and does not assert

`Hadronic.Assumptions.covariant` is the field that the critique of placeholder assumption
bundles named. The section above asserts in prose that it "has teeth" and that it degenerates
when the kinematic stabilizer is trivial. Neither claim was backed by a witness, so neither
was checked. This section settles both by construction, and the verdict is:

**`IsLorentzCovariant` is a genuine predicate, not a vacuous one — but it is not a predicate
of `W` alone. Its strength is exactly the size of the kinematic stabilizer, which is a
property of `(V, g, p, q)` and not of `W`.** Concretely:

* `not_isLorentzCovariant_wWit` exhibits `(V, g, K, W)` where the predicate **fails**. So it
  is not satisfiable by every `W` and is therefore not vacuous. This is the test a vacuous
  field cannot pass: `foo : Prop` paired with `hFoo : foo` admits `foo := True`, and no
  witness of failure exists for it. One does here.
* `isLorentzCovariant_line` exhibits kinematics on which the predicate holds for **every**
  bilinear form, because the stabilizer there is the identity alone
  (`stabilizer_line_eq_id`). So the predicate is *conditionally* uninformative, exactly as
  the prose caveat before `SpectatorAssumptions` states — now as a theorem.

Both witnesses use the same `+---`-signature construction restricted to one time and two
space directions, `ℝ × ℝ × ℝ` with `g (v₀,v₁,v₂) (w₀,w₁,w₂) = v₀w₀ - v₁w₁ - v₂w₂`, which is
the smallest space carrying a timelike `p`, a spacelike `q` orthogonal to it, and one
spectator direction — the minimum needed for `covariant_spectator_offDiagonal_zero` to bite.

The same construction supplies `uniquenessWit`, a `LinearMap.DistinguishingProbes` witness
(`UniquenessAssumptions gWit kWit`) whose `.linearIndependent` discharges the
linear-independence hypothesis of `decomposition_unique` and `fromF1F2_ne_zero`, and
`spectatorAssumptions_kWit`, which instantiates `SpectatorAssumptions`, the hypothesis of
`exists_isF1F2Decomposition`.

-/

namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit gWit_apply gWit_isSymm)

/-- Witness kinematics: timelike hadron momentum `p = (1,0,0)` and spacelike momentum
transfer `q = (0,1,0)`, orthogonal to `p`, which leaves `(0,0,1)` as a spectator direction
orthogonal to both. Here `g q q = -1`, so `Q² = 1 > 0`, the physical DIS sign. -/
def kWit : DisKinematics (ℝ × ℝ × ℝ) where
  p := (1, 0, 0)
  pPrime := 0
  k := (0, 1, 0)
  kPrime := 0
  q := (0, 1, 0)
  hq := by simp

@[simp] lemma kWit_p : kWit.p = ((1, 0, 0) : ℝ × ℝ × ℝ) := rfl

@[simp] lemma kWit_q : kWit.q = ((0, 1, 0) : ℝ × ℝ × ℝ) := rfl

/-- The off-diagonal spectator-hadron structure `W v w = v₂ w₀`, i.e. `u^μ p^ν` for `u` the
spectator direction. This is precisely one of the structures that Lorentz covariance is
supposed to forbid in the hadronic tensor, so it is the natural candidate for a failure
witness. -/
def wWit : Bilin (ℝ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun v w => v.2.2 * w.1)
    (fun _ _ _ => by simp only [Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, smul_eq_mul]; ring)

@[simp] lemma wWit_apply (v w : ℝ × ℝ × ℝ) : wWit v w = v.2.2 * w.1 := rfl

/-- **`IsLorentzCovariant` is not vacuous: here is a tensor that fails it.** The spectator
direction `u = (0,0,1)` is non-null and orthogonal to both `p` and `q`, so reflection in it
is a kinematic stabilizer element; covariance would then force the mixed component
`W u p` to vanish, but `wWit u p = 1`.

This is the decisive test for a placeholder field. A field of the form `foo : Prop` together
with `hFoo : foo` admits `foo := True`, so no instantiation can ever fail it and no witness
like this one exists. That `IsLorentzCovariant` has one settles the question the assumption
bundle critique raised about `Assumptions.covariant`: the field asserts something. -/
lemma not_isLorentzCovariant_wWit : ¬ IsLorentzCovariant gWit kWit wWit := by
  intro hW
  have h : wWit ((0, 0, 1) : ℝ × ℝ × ℝ) ((1, 0, 0) : ℝ × ℝ × ℝ) = 0 :=
    covariant_spectator_offDiagonal_zero gWit kWit wWit gWit_isSymm hW
      (u := (0, 0, 1)) (v := (1, 0, 0)) (fun _ => by norm_num) (by simp)
      (by simp [pTransverse_eq_sub_smul]) (by norm_num)
  norm_num at h

/-- Corollary: `Hadronic.Assumptions` is not satisfied by every symmetric conserved tensor,
because its `covariant` field alone already rules `wWit` out. -/
lemma not_assumptions_wWit : ¬ Assumptions gWit kWit wWit := fun hA =>
  not_isLorentzCovariant_wWit hA.covariant

/-- The transverse hadron momentum of the witness kinematics is `p` itself, since `p` is
already `gWit`-orthogonal to `q`. -/
@[simp] lemma pTransverse_kWit : pTransverse gWit kWit = ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  rw [pTransverse_eq_sub_smul]
  simp

/-- **`UniquenessAssumptions` is satisfiable.** These are the probe pairs
`uniquenessAssumptionsOfSpectator` builds from the spectator `u = (0,0,1)`. The `F1` probe is
`(u, u)`, which sees the transverse projector (`g u u = -1`) but is orthogonal to `p_T`; the
`F2` probe `(p_T + u, p_T - (p_T·p_T / u·u) u)` is here the null pair `(n, n)` with
`n = (1,0,1)`, for which the projector value `-n₀² + n₂²` vanishes while `g p_T n = 1`.

`uniquenessWit.linearIndependent` discharges the linear-independence hypothesis of
`decomposition_unique` and `fromF1F2_ne_zero`. -/
noncomputable def uniquenessWit : UniquenessAssumptions gWit kWit :=
  uniquenessAssumptionsOfSpectator (e := ((0, 0, 1) : ℝ × ℝ × ℝ)) gWit_isSymm (by norm_num)
    (by simp) (by simp) (by simp) (by norm_num)

/-- The first `F1` probe vector of `uniquenessWit` is the spectator `(0,0,1)`. -/
@[simp] lemma uniquenessWit_v₁ : uniquenessWit.v₁ = ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [uniquenessWit]

/-- The second `F1` probe vector of `uniquenessWit` is the spectator `(0,0,1)`. -/
@[simp] lemma uniquenessWit_w₁ : uniquenessWit.w₁ = ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [uniquenessWit]

/-- The first `F2` probe vector of `uniquenessWit` is the null vector `(1,0,1)`. -/
@[simp] lemma uniquenessWit_v₂ : uniquenessWit.v₂ = ((1, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [uniquenessWit]

/-- The second `F2` probe vector of `uniquenessWit` is also `(1,0,1)`: the general
`p_T - (p_T·p_T / u·u) u` of `uniquenessAssumptionsOfSpectator` evaluates to it here. -/
@[simp] lemma uniquenessWit_w₂ : uniquenessWit.w₂ = ((1, 0, 1) : ℝ × ℝ × ℝ) := by
  simp [uniquenessWit]

/-- **`SpectatorAssumptions` is satisfiable.** On the witness kinematics the spectator
subspace is the spacelike line through `u = (0,0,1)`. Two spectator vectors of equal norm are
equal or opposite, so the identity or the reflection in `u` carries one onto the other.

Hence `exists_isF1F2Decomposition` is not conditioned on an empty hypothesis: on these
kinematics every tensor satisfying `Assumptions` has an `F1`/`F2` decomposition, which
`uniquenessWit` then pins down. -/
lemma spectatorAssumptions_kWit : SpectatorAssumptions gWit kWit where
  span v := ⟨v.1, v.2.1, (0, 0, v.2.2), by simp, by simp, by ext <;> simp⟩
  definite u hT hq hu := by
    simp only [kWit_q, gWit_apply, pTransverse_kWit] at hq hT ⊢
    have h : u.2.2 ≠ 0 := by
      rintro h
      apply hu
      ext <;> simp <;> linarith
    nlinarith [mul_self_pos.mpr h]
  transitive u u' hT hq hT' hq' huu := by
    simp only [kWit_q, gWit_apply, pTransverse_kWit] at hq hT hq' hT' huu
    rcases mul_self_eq_mul_self_iff.mp (by nlinarith : u.2.2 * u.2.2 = u'.2.2 * u'.2.2) with
      h | h
    · refine ⟨LinearMap.id, gWit.isPairStabilizer_id _ _, ?_⟩
      ext <;> simp <;> linarith
    · refine ⟨gWit.reflection (0, 0, 1),
        gWit.isPairStabilizer_reflection gWit_isSymm (0, 0, 1)
          (by norm_num) (by norm_num), ?_⟩
      ext <;> simp [LinearMap.BilinForm.reflection_apply] <;> linarith

/-!

### The other side: covariance is only as strong as the stabilizer

-/

/-- If the identity is the only element of the kinematic stabilizer, then every bilinear form
is Lorentz covariant, so the predicate carries no information about `W`. This is the precise
form of the caveat recorded in prose before `SpectatorAssumptions`. -/
lemma isLorentzCovariant_of_stabilizer_eq_id (g : Bilin V) (K : DisKinematics V)
    (hTriv : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f → f = LinearMap.id)
    (W : Bilin V) :
    IsLorentzCovariant g K W := by
  intro f hf v w
  rw [hTriv f hf]
  simp

/-- The multiplication form on the line. -/
def gLine : Bilin ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v * w)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)

@[simp] lemma gLine_apply (v w : ℝ) : gLine v w = v * w := rfl

/-- Degenerate one-dimensional kinematics, `p = q = 1`. There is no spectator direction. -/
def kLine : DisKinematics ℝ where
  p := 1
  pPrime := 0
  k := 1
  kPrime := 0
  q := 1
  hq := by norm_num

/-- On the line, a kinematic stabilizer element is the identity: it fixes `p = 1`, and `1`
spans. Note that the `isOrthogonal` field is not even needed. -/
lemma stabilizer_line_eq_id (f : ℝ →ₗ[ℝ] ℝ) (hf : IsKinematicStabilizer gLine kLine f) :
    f = LinearMap.id := by
  have h1 : f 1 = 1 := hf.fixes_right
  refine LinearMap.ext fun x => ?_
  change f x = x
  calc f x = f (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = x • f 1 := map_smul f x 1
    _ = x := by rw [h1, smul_eq_mul, mul_one]

/-- **`IsLorentzCovariant` is uninformative on these kinematics: every bilinear form
satisfies it.** Together with `not_isLorentzCovariant_wWit` this pins the verdict — the
predicate is neither vacuous nor a constraint on `W` alone. It is a constraint on `W`
*relative to a stabilizer group*, and it is empty exactly when that group is trivial. Any
downstream use of `Assumptions.covariant` therefore carries an unstated dependence on the
ambient geometry, which is what `SpectatorAssumptions` exists to supply. -/
lemma isLorentzCovariant_line (W : Bilin ℝ) : IsLorentzCovariant gLine kLine W :=
  isLorentzCovariant_of_stabilizer_eq_id gLine kLine stabilizer_line_eq_id W

end Witness

end Hadronic

end Tensors
end DIS
end Scattering
end QFT
end EpsilonEridani
