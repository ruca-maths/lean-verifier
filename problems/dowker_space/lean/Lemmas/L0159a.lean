import dowker_space.Statements.L0159a

namespace dowker_space
universe u

theorem L0159a : L0159a.Stmt.{u} := by
  intro X _ _ hloc y
  obtain ⟨V, hV_open, hyV, hV_count⟩ := hloc y
  let S : Set X := V \ {y}
  have hS_count : S.Countable := hV_count.mono Set.diff_subset
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨fun _ => V, fun _ => hV_open, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl _
      exact hyV
    · intro hx
      by_contra hxy
      have hmem : x ∈ S := ⟨hx 0, hxy⟩
      rw [hS] at hmem
      exact hmem
  · obtain ⟨f, hf⟩ := hS_count.exists_eq_range hS
    refine ⟨fun n => V \ {f n}, ?_, ?_⟩
    · intro n
      rw [Set.diff_eq]
      exact hV_open.inter isClosed_singleton.isOpen_compl
    · ext x
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro rfl n
        refine ⟨hyV, ?_⟩
        intro hyf
        have hmem : f n ∈ S := by
          rw [hf]
          exact ⟨n, rfl⟩
        exact hmem.2 hyf.symm
      · intro hx
        by_contra hxy
        have hmem : x ∈ S := ⟨(hx 0).1, hxy⟩
        rw [hf] at hmem
        obtain ⟨n, rfl⟩ := hmem
        exact (hx n).2 rfl

end dowker_space
