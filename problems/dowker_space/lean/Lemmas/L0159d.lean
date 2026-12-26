import dowker_space.Statements.L0159d

namespace dowker_space
universe u

theorem L0159d : L0159d.Stmt.{u} := by
  intro X _ hloc hP1 F₁ F₂ hF₁ hF₂ hF₁_nc hF₂_nc hinter
  choose U hU_open hU_mem hU_count using hloc
  let V : Set X := ⋃ x ∈ F₁ ∩ F₂, U x
  have hV_open : IsOpen V := isOpen_biUnion fun x _ => hU_open x
  have hV_count : V.Countable := hinter.biUnion fun x _ => hU_count x
  have hsubV : F₁ ∩ F₂ ⊆ V := fun x hx => Set.mem_biUnion hx (hU_mem x)
  have hG₁_closed : IsClosed (F₁ ∩ Vᶜ) := hF₁.inter hV_open.isClosed_compl
  have hG₂_closed : IsClosed (F₂ ∩ Vᶜ) := hF₂.inter hV_open.isClosed_compl
  have hG₁_nc : ¬ (F₁ ∩ Vᶜ).Countable := by
    intro hc
    apply hF₁_nc
    apply (hc.union hV_count).mono
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inr hxV
    · exact Or.inl ⟨hx, hxV⟩
  have hG₂_nc : ¬ (F₂ ∩ Vᶜ).Countable := by
    intro hc
    apply hF₂_nc
    apply (hc.union hV_count).mono
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inr hxV
    · exact Or.inl ⟨hx, hxV⟩
  have hdisj : F₁ ∩ Vᶜ ⊆ (F₂ ∩ Vᶜ)ᶜ := by
    intro x hx1 hx2
    exact hx1.2 (hsubV ⟨hx1.1, hx2.1⟩)
  have hcompl : ((F₂ ∩ Vᶜ)ᶜ)ᶜ.Countable :=
    hP1 (F₁ ∩ Vᶜ) (F₂ ∩ Vᶜ)ᶜ hG₁_closed hG₂_closed.isOpen_compl hG₁_nc hdisj
  rw [compl_compl] at hcompl
  exact hG₂_nc hcompl

end dowker_space
