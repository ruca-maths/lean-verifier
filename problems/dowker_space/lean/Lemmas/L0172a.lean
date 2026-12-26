import dowker_space.Statements.L0172a

namespace dowker_space
universe u

theorem L0172a : L0172a.Stmt.{u} := by
  intro X _ A B ⟨F, hF_closed, hFA⟩ ⟨G, hG_closed, hGB⟩
  refine ⟨fun n => F n ∪ G n, fun n => (hF_closed n).union (hG_closed n), ?_⟩
  rw [hFA, hGB]
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  · rintro ⟨n, hn | hn⟩
    · exact Or.inl ⟨n, hn⟩
    · exact Or.inr ⟨n, hn⟩

end dowker_space
