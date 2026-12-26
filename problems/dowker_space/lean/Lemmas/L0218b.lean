import dowker_space.Statements.L0218b

namespace dowker_space
universe u

theorem L0218b : L0218b.Stmt.{u} := by
  intro X _ hP1 D D₀ D₁ hD_closed hD_disc h0 h1 hdisj
  have hclosed_sub : ∀ A : Set X, A ⊆ D → IsClosed A := by
    intro A hAD
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxA
    by_cases hxD : x ∈ D
    · obtain ⟨U, hU_open, hUD⟩ := hD_disc x hxD
      refine ⟨U, ?_, hU_open, ?_⟩
      · intro y hyU hyA
        have hyx : y = x := by
          have hmem : y ∈ U ∩ D := ⟨hyU, hAD hyA⟩
          rw [hUD] at hmem
          exact Set.mem_singleton_iff.mp hmem
        rw [hyx] at hyA
        exact hxA hyA
      · have hxmem : x ∈ ({x} : Set X) := Set.mem_singleton x
        rw [← hUD] at hxmem
        exact hxmem.1
    · exact ⟨Dᶜ, fun y hyDc hyA => hyDc (hAD hyA), hD_closed.isOpen_compl, hxD⟩
  exact hP1 D₀ D₁ (hclosed_sub D₀ h0) (hclosed_sub D₁ h1) hdisj

end dowker_space
