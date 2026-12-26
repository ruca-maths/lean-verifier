import dowker_space.Statements.L0150a

namespace dowker_space
universe u

theorem L0150a.proof : L0150a.Stmt.{u} := by
  intro X _ _ hloc A hA_cnt
  let N : X → Set X := fun x => Classical.choose (hloc x)
  have hN : ∀ x : X, IsOpen (N x) ∧ x ∈ N x ∧ (N x).Countable :=
    fun x => Classical.choose_spec (hloc x)
  let U : Set X := ⋃ a ∈ A, N a
  have hU_open : IsOpen U := isOpen_biUnion fun a _ => (hN a).1
  have hU_cnt : U.Countable := hA_cnt.biUnion fun a _ => (hN a).2.2
  have hAU : A ⊆ U := fun a ha => Set.mem_biUnion ha (hN a).2.1
  let D : Set X := U \ A
  have hD_cnt : D.Countable := hU_cnt.mono Set.diff_subset
  by_cases hD : D.Nonempty
  · obtain ⟨f, hf⟩ := hD_cnt.exists_eq_range hD
    refine ⟨fun n => U \ {f n}, fun n => hU_open.sdiff isClosed_singleton, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · intro hx n
      refine ⟨hAU hx, ?_⟩
      intro hxeq
      have hfn_mem : f n ∈ D := by
        rw [hf]
        exact Set.mem_range_self n
      rw [← hxeq] at hfn_mem
      exact hfn_mem.2 hx
    · intro hx
      by_contra hxA
      have hxD : x ∈ D := ⟨(hx 0).1, hxA⟩
      rw [hf] at hxD
      obtain ⟨n, hn⟩ := hxD
      exact (hx n).2 hn.symm
  · have hU_eq_A : A = U := by
      ext x
      constructor
      · exact fun hx => hAU hx
      · intro hxU
        by_contra hxA
        exact hD ⟨x, hxU, hxA⟩
    refine ⟨fun _ => U, fun _ => hU_open, ?_⟩
    simpa [Set.iInter_const] using hU_eq_A

end dowker_space
