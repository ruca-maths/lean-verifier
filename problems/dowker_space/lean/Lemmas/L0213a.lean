import dowker_space.Statements.L0213a

namespace dowker_space
universe u

theorem L0213a : L0213a.Stmt.{u} := by
  intro X _ ι K hK hlf
  exact ⟨hlf.isClosed_iUnion (fun i => (hK i).isClosed), isOpen_iUnion (fun i => (hK i).isOpen)⟩

end dowker_space
