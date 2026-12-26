import dowker_space.Statements.L0159f

namespace dowker_space
universe u

theorem L0159f : L0159f.Stmt.{u} := by
  intro X _ _ D D₁ D₂ hD hdisc h₁ h₂ _
  have aux : ∀ S : Set X, S ⊆ D → IsClosed S := by
    intro S hS
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxD : x ∈ D
    · rcases hdisc x hxD with ⟨W, hWopen, hWD⟩
      refine ⟨W, ?_, hWopen, ?_⟩
      · intro y hyW hyS
        have hmem : y ∈ ({x} : Set X) := by
          rw [← hWD]
          exact ⟨hyW, hS hyS⟩
        rw [Set.mem_singleton_iff] at hmem
        rw [hmem] at hyS
        exact hx hyS
      · have hmem : x ∈ W ∩ D := by
          rw [hWD]
          exact Set.mem_singleton x
        exact hmem.1
    · refine ⟨Dᶜ, ?_, hD.isOpen_compl, hxD⟩
      intro y hyD hyS
      exact hyD (hS hyS)
  exact ⟨aux D₁ h₁, aux D₂ h₂⟩

end dowker_space
