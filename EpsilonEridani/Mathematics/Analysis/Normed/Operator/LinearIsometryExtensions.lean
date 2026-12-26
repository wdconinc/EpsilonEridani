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
-/

public section

namespace EpsilonEridani

/-- The identity linear isometry fixes each vector. -/
instance {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
    IsOneApplyEqSelf (E ≃ₗᵢ[R] E) where

/-- The product of linear isometries acts by composition. -/
instance {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
    IsMulApplyEqComp (E ≃ₗᵢ[R] E) where

end EpsilonEridani
