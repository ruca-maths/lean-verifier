import dowker_space.Defs
import dowker_space.Problem
import Mathlib.Topology.UnitInterval

namespace dowker_space

-- `MainStatement` が `Prop` 型として整合していることの確認。
#check (MainStatement : Prop)

-- `T4Space` が自明に非空（満たされる例が存在する）ことの確認。
example : T4Space PUnit := inferInstance

-- `unitInterval` が `T4Space` であることの確認。
example : T4Space unitInterval := inferInstance

/-- 1点空間 `PUnit` は可算パラコンパクトであることの確認（`CountablyParacompactSpace` の非空性チェック）。 -/
theorem countablyParacompact_punit : CountablyParacompactSpace PUnit := by
  intro V _ hV_cover
  have hmem : (PUnit.unit : PUnit) ∈ ⋃ n, V n := by
    rw [hV_cover]
    exact Set.mem_univ _
  rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
  refine ⟨PUnit, fun _ => Set.univ, fun _ => isOpen_univ, ?_, ?_, ?_⟩
  · exact Set.iUnion_const Set.univ
  · intro _
    exact ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  · intro _
    refine ⟨n, fun x _ => ?_⟩
    have hx : x = PUnit.unit := Subsingleton.elim x PUnit.unit
    simpa [hx] using hn

-- 1点空間 `PUnit` は Dowker 空間ではないことの確認（否定条件が自明に真でないことの確認）。
example : ¬ IsDowkerSpace PUnit := by
  intro h
  exact h.2 countablyParacompact_punit

end dowker_space
