import dowker_space.Statements.L0179a

namespace dowker_space
universe u

theorem L0179a : L0179a.Stmt.{u} := by
  intro X _ K F hK_cc hF_closed hF_dec hF_empty
  by_contra hall
  push_neg at hall
  have hne : ∀ n, (K ∩ F n).Nonempty := fun n => Set.not_disjoint_iff_nonempty_inter.mp (hall n)
  rcases hK_cc F hF_closed hF_dec hne with ⟨x, _, hxI⟩
  rw [hF_empty] at hxI
  exact hxI

end dowker_space
