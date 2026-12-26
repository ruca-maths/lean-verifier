import dowker_space.Statements.L0159a

namespace dowker_space
universe u

theorem L0159a : L0159a.Stmt.{u} := by
  intro X _ _ hloc y
  obtain ⟨V, hV_open, hyV, hV_count⟩ := hloc y
  let D : Set X := V \ {y}
  have hD_cnt : D.Countable := hV_count.mono Set.diff_subset
  by_cases hD : D.Nonempty
  · obtain ⟨f, hf⟩ := hD_cnt.exists_eq_range hD
    refine ⟨fun n => V \ {f n}, fun n => hV_open.sdiff isClosed_singleton, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_diff]
    constructor
    · rintro rfl n
      refine ⟨hyV, ?_⟩
      intro hxeq
      have hfn_mem : f n ∈ D := by
        rw [hf]
        exact Set.mem_range_self n
      rw [← hxeq] at hfn_mem
      exact hfn_mem.2 rfl
    · intro hx
      by_contra hxy
      have hxD : x ∈ D := ⟨(hx 0).1, hxy⟩
      rw [hf] at hxD
      obtain ⟨n, hn⟩ := hxD
      exact (hx n).2 hn.symm
  · have hV_eq : ({y} : Set X) = V := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact hyV
      · intro hxV
        by_contra hxy
        exact hD ⟨x, hxV, hxy⟩
    refine ⟨fun _ => V, fun _ => hV_open, ?_⟩
    simpa [Set.iInter_const] using hV_eq

end dowker_space
