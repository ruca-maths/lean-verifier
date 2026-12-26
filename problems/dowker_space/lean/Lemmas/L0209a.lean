import dowker_space.Statements.L0209a

namespace dowker_space
universe u

theorem L0209a : L0209a.Stmt.{u} := by
  intro X _ A B F hA hB hAB ⟨V, hV, hFV, hV_emp⟩ ⟨W, hW, hFW, hW_emp⟩
  let G : ℕ → Set X := fun n => ((A \ V n) ∪ (B \ W n))ᶜ
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n
    exact ((hA.sdiff (hV n)).union (hB.sdiff (hW n))).isOpen_compl
  · intro n x hxFn
    rintro (⟨hxA, hxV⟩ | ⟨hxB, hxW⟩)
    · exact hxV (hFV n ⟨hxFn, hxA⟩)
    · exact hxW (hFW n ⟨hxFn, hxB⟩)
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hxG
    have hxAB : x ∈ A ∪ B := by
      rw [hAB]
      trivial
    rcases hxAB with hxA | hxB
    · have hall : x ∈ ⋂ n, V n ∩ A := by
        rw [Set.mem_iInter]
        intro n
        refine ⟨?_, hxA⟩
        by_contra hxV
        exact hxG n (Or.inl ⟨hxA, hxV⟩)
      rw [hV_emp] at hall
      exact hall
    · have hall : x ∈ ⋂ n, W n ∩ B := by
        rw [Set.mem_iInter]
        intro n
        refine ⟨?_, hxB⟩
        by_contra hxW
        exact hxG n (Or.inr ⟨hxB, hxW⟩)
      rw [hW_emp] at hall
      exact hall

end dowker_space
