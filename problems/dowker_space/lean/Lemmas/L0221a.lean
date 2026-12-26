import dowker_space.Statements.L0221a

namespace dowker_space
universe u

theorem L0221a : L0221a.Stmt.{u} := by
  intro X ι W hne hdisj i j hij
  by_contra hne_ij
  obtain ⟨x, hx⟩ := hne i
  have hxj : x ∈ W j := by rw [← hij]; exact hx
  exact Set.disjoint_left.mp (hdisj i j hne_ij) hx hxj

end dowker_space
