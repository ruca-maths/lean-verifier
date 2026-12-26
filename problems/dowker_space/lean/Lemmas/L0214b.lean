import dowker_space.Statements.L0214b

namespace dowker_space
universe u

theorem L0214b : L0214b.Stmt.{u} := by
  intro X F O K U hFO hFKU m x hxFm
  refine ⟨hFO m hxFm, ?_⟩
  intro hxU
  obtain ⟨n, _, hxKn, hxNotU⟩ := Set.mem_iUnion₂.mp hxU
  exact hxNotU (hFKU n m ⟨hxFm, hxKn⟩)

end dowker_space
