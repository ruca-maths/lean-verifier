import dowker_space.Statements.L0162a

namespace dowker_space
universe u

theorem L0162a : L0162a.Stmt.{u} := by
  intro X Y _ _ f hf A hnot
  by_contra h
  have hcl : IsClosed A := isClosed_of_closure_subset fun x hx => by
    by_contra hxA
    exact h ⟨x, hx, hxA⟩
  exact hnot (hf A hcl)

end dowker_space
