/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial

/-!
# Continuity of the Lorentz action on Lorentz vectors

The Lorentz group acts continuously on `Lorentz.Vector d`, jointly in the Lorentz transformation
and the vector: the action is the matrix-vector product on the components. Mathlib derives from
this instance that each fixed Lorentz transformation acts continuously (`ContinuousConstSMul`).
-/

public section

namespace Lorentz
namespace Vector

/-- The Lorentz group acts continuously on Lorentz vectors, jointly in the Lorentz transformation
and the vector: the action is the matrix-vector product on the components. -/
instance {d : ℕ} : ContinuousSMul (LorentzGroup d) (Vector d) where
  continuous_smul := by
    refine continuous_of_apply _ fun i => ?_
    simp only [smul_eq_sum]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_subtypeVal.comp continuous_fst).matrix_elem i j).mul
        ((coord_continuous j).comp continuous_snd)

end Vector
end Lorentz
