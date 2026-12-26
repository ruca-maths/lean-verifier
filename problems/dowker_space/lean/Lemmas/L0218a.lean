import dowker_space.Statements.L0218a

namespace dowker_space
universe u

theorem L0218a : L0218a.Stmt.{u} := by
  intro X _ D A hD_closed hD_disc hAD
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hxA
  by_cases hxD : x ∈ D
  · obtain ⟨U, hU_open, hUD⟩ := hD_disc x hxD
    refine ⟨U, ?_, hU_open, ?_⟩
    · intro y hyU hyA
      have hyD : y ∈ D := hAD hyA
      have hyx : y = x := by
        have hmem : y ∈ U ∩ D := ⟨hyU, hyD⟩
        rw [hUD] at hmem
        exact Set.mem_singleton_iff.mp hmem
      rw [hyx] at hyA
      exact hxA hyA
    · have hxmem : x ∈ ({x} : Set X) := Set.mem_singleton x
      rw [← hUD] at hxmem
      exact hxmem.1
  · refine ⟨Dᶜ, ?_, hD_closed.isOpen_compl, hxD⟩
    exact fun y hyDc hyA => hyDc (hAD hyA)

end dowker_space
