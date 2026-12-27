import dowker_space.Defs
import Mathlib.SetTheory.Cardinal.Basic

namespace dowker_space

universe u

def L0261.Stmt : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] [T4Space W],
    Cardinal.mk W ≤ Cardinal.aleph0 →
    CountablyParacompactSpace W

end dowker_space
