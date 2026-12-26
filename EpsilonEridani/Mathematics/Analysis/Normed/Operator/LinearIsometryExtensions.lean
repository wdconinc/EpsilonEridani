/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Algebra.Group.IsApply

/-!
# Application of linear isometry automorphisms

The identity linear isometry acts as the identity, and multiplication acts by composition.
These instances make generic lemmas about group representations applicable to actions
by linear isometry equivalences. In particular, gauge-link differentiation uses them
to compose transport maps in the representation on colour components.
`LinearIsometryEquiv.toContinuousLinearMapHom` is the inclusion of the linear isometry automorphisms
in the continuous linear endomorphisms, as a monoid homomorphism.
-/

public section

namespace EpsilonEridani

/-- The identity linear isometry fixes each vector. -/
instance {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
    IsOneApplyEqSelf (E ≃ₗᵢ[R] E) where

/-- The product of linear isometries acts by composition. -/
instance {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
    IsMulApplyEqComp (E ≃ₗᵢ[R] E) where

/-- The linear isometry automorphisms of `E` as continuous linear endomorphisms. Composing with it
turns an action by linear isometries into a representation in a normed algebra. -/
def _root_.LinearIsometryEquiv.toContinuousLinearMapHom {R E : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] : (E ≃ₗᵢ[R] E) →* (E →L[R] E) where
  toFun e := e.toContinuousLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of the linear isometry automorphisms is the coercion to continuous linear maps. -/
theorem _root_.LinearIsometryEquiv.toContinuousLinearMapHom_apply {R E : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] (e : E ≃ₗᵢ[R] E) :
    LinearIsometryEquiv.toContinuousLinearMapHom e = (e : E →L[R] E) := (rfl)

@[simp]
theorem _root_.LinearIsometryEquiv.toContinuousLinearMapHom_apply_apply {R E : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] (e : E ≃ₗᵢ[R] E) (x : E) :
    LinearIsometryEquiv.toContinuousLinearMapHom e x = e x := (rfl)

end EpsilonEridani
