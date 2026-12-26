import dowker_space.Statements.L0216b

namespace dowker_space
universe u

theorem L0216b : L0216b.Stmt.{u} := by
  intro X _ K S hK
  rw [interior_inter, hK.isOpen.interior_eq]

end dowker_space
