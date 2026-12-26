import dowker_space.Statements.L0211a

namespace dowker_space
universe u

theorem L0211a : L0211a.Stmt.{u} := by
  intro X _ IsClosedDowker
  by_cases h : ∃ Y : Set X, IsClosedDowker Y ∧
      (∀ F₁ F₂ : Set X, F₁ ⊆ Y → F₂ ⊆ Y → IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
        F₁.Countable ∨ F₂.Countable)
  · exact Or.inl h
  · right
    push_neg at h
    intro Y hY
    rcases h Y hY with ⟨F₁, F₂, h1, h2, hc1, hc2, hdisj, hnc1, hnc2⟩
    exact ⟨F₁, F₂, h1, h2, hc1, hc2, hdisj, hnc1, hnc2⟩

end dowker_space
