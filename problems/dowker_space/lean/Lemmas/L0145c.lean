import dowker_space.Statements.L0145c

namespace dowker_space
universe u

theorem L0145c : L0145c.Stmt.{u} := by
  intro X _ hne hscat heq
  rcases hscat Set.univ hne with ⟨x, _, U, hUo, hU⟩
  rw [Set.inter_univ] at hU
  have hxU : x ∈ U := by
    rw [hU]
    exact Set.mem_singleton x
  have hUc : U.Countable := by
    rw [hU]
    exact Set.countable_singleton x
  have hx : x ∈ {y : X | ∀ V : Set X, IsOpen V → y ∈ V → ¬ V.Countable} := by
    rw [heq]
    exact Set.mem_univ x
  exact hx U hUo hxU hUc

end dowker_space
