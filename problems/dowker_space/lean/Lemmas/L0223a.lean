import dowker_space.Statements.L0223a

namespace dowker_space
universe u

theorem L0223a : L0223a.Stmt.{u} := by
  intro X _ P hsum hnotP Y
  by_cases h : ∃ G : Set X, IsOpen G ∧ Y ⊆ G ∧ ¬ P Gᶜ
  · exact Or.inl h
  · right
    intro G hG hYG hPcl
    have hPGc : P Gᶜ := by
      by_contra hnot
      exact h ⟨G, hG, hYG, hnot⟩
    have huniv : closure G ∪ Gᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ G
      · exact Or.inl (subset_closure hx)
      · exact Or.inr hx
    exact hnotP (hsum (closure G) Gᶜ isClosed_closure hG.isClosed_compl huniv hPcl hPGc)

end dowker_space
