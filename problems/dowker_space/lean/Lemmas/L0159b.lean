import dowker_space.Statements.L0159b

namespace dowker_space
universe u

theorem L0159b : L0159b.Stmt.{u} := by
  intro X _ C hC hC_count
  apply hC_count.mono
  intro x hx
  obtain ⟨y, hyx, hyC⟩ := hC.inter_open_nonempty {x} hx (Set.singleton_nonempty x)
  rw [Set.mem_singleton_iff] at hyx
  rwa [← hyx]

end dowker_space
