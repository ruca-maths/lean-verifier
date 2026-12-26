import dowker_space.Statements.L0173a

namespace dowker_space
universe u

theorem L0173a : L0173a.Stmt.{u} := by
  intro X Y _ _ f A hf ⟨G, hG_open, hGA⟩
  refine ⟨fun n => f ⁻¹' G n, fun n => (hG_open n).preimage hf, ?_⟩
  rw [hGA, Set.preimage_iInter]

end dowker_space
