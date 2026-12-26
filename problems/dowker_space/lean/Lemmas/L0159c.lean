import dowker_space.Statements.L0159c

namespace dowker_space
universe u

theorem L0159c : L0159c.Stmt.{u} := by
  intro X _ hP1 F₁ F₂ hF₁ hF₂ hdisj
  by_contra h
  have hF₁_nc : ¬ F₁.Countable := fun hc => h (Or.inl hc)
  have hF₂_nc : ¬ F₂.Countable := fun hc => h (Or.inr hc)
  have hsub : F₁ ⊆ F₂ᶜ := Set.disjoint_left.mp hdisj
  have hcompl : (F₂ᶜ)ᶜ.Countable := hP1 F₁ F₂ᶜ hF₁ hF₂.isOpen_compl hF₁_nc hsub
  rw [compl_compl] at hcompl
  exact hF₂_nc hcompl

end dowker_space
