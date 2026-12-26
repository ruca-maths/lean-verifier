import dowker_space.Statements.L0193b

namespace dowker_space
universe u

theorem L0193b : L0193b.Stmt.{u} := by
  intro X _ U K A B hU hK hAU hBU hinsep ⟨W₁, W₂, hW₁, hW₂, hW₁U, hW₂U, hAW₁, hBW₂, hWdisj⟩
  rintro ⟨V₁, V₂, hV₁, hV₂, hV₁KU, hV₂KU, hAV₁, hBV₂, hVdisj⟩
  apply hinsep
  refine ⟨V₁ ∪ (W₁ ∩ Kᶜ), V₂ ∪ (W₂ ∩ Kᶜ),
    hV₁.union (hW₁.inter hK.isClosed.isOpen_compl),
    hV₂.union (hW₂.inter hK.isClosed.isOpen_compl),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (hV₁KU hx).2
    · exact hW₁U hx.1
  · rintro x (hx | hx)
    · exact (hV₂KU hx).2
    · exact hW₂U hx.1
  · intro x hxA
    by_cases hxK : x ∈ K
    · exact Or.inl (hAV₁ ⟨hxA, hxK⟩)
    · exact Or.inr ⟨hAW₁ ⟨hxA, hxK⟩, hxK⟩
  · intro x hxB
    by_cases hxK : x ∈ K
    · exact Or.inl (hBV₂ ⟨hxB, hxK⟩)
    · exact Or.inr ⟨hBW₂ ⟨hxB, hxK⟩, hxK⟩
  · rw [Set.disjoint_left]
    rintro x (hx1 | hx1) (hx2 | hx2)
    · exact Set.disjoint_left.mp hVdisj hx1 hx2
    · exact hx2.2 (hV₁KU hx1).1
    · exact hx1.2 (hV₂KU hx2).1
    · exact Set.disjoint_left.mp hWdisj hx1.1 hx2.1

end dowker_space
