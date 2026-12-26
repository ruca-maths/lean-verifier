import dowker_space.Statements.L0196a

namespace dowker_space
universe u

theorem L0196a : L0196a.Stmt.{u} := by
  intro X _ ι K hK hlf
  refine ⟨?_, ?_⟩
  · exact hlf.isClosed_iUnion fun i => (hK i).isClosed
  · exact isOpen_iUnion fun i => (hK i).isOpen

end dowker_space
