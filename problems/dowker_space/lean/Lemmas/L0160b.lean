import dowker_space.Statements.L0160b

namespace dowker_space
universe u

theorem L0160b : L0160b.Stmt.{u} := by
  intro X _ _ hloc hω1 E hE_uncnt hE_disc hB_cnt
  choose V hV_open hV_mem hV_cnt using hloc
  let U : Set X := ⋃ x ∈ closure E \ E, V x
  have hU_open : IsOpen U := isOpen_biUnion (fun x _ => hV_open x)
  have hU_sup : closure E \ E ⊆ U := fun x hx => Set.mem_biUnion hx (hV_mem x)
  have hU_cnt : U.Countable := hB_cnt.biUnion (fun x _ => hV_cnt x)
  let D : Set X := closure E \ U
  have hD_eq : D = E \ U := by
    ext x
    constructor
    · intro ⟨hx_cl, hx_nU⟩
      refine ⟨?_, hx_nU⟩
      by_contra hx_nE
      exact hx_nU (hU_sup ⟨hx_cl, hx_nE⟩)
    · intro ⟨hxE, hx_nU⟩
      exact ⟨subset_closure hxE, hx_nU⟩
  have hD_closed : IsClosed D := isClosed_closure.sdiff hU_open
  have hD_disc : ∀ d ∈ D, ∃ W : Set X, IsOpen W ∧ W ∩ D = {d} := by
    intro d hdD
    have hdE : d ∈ E := by
      have : d ∈ E \ U := by
        rw [← hD_eq]
        exact hdD
      exact this.1
    rcases hE_disc d hdE with ⟨W, hW_open, hW_inter⟩
    refine ⟨W, hW_open, ?_⟩
    ext y
    constructor
    · intro ⟨hyW, hyD⟩
      have hyE : y ∈ E := by
        have : y ∈ E \ U := by
          rw [← hD_eq]
          exact hyD
        exact this.1
      rw [← hW_inter]
      exact ⟨hyW, hyE⟩
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hdW : d ∈ W := by
        have : d ∈ W ∩ E := by
          rw [hW_inter]
          exact Set.mem_singleton d
        exact this.1
      exact ⟨hdW, hdD⟩
  have hD_cnt : D.Countable := hω1 D hD_closed hD_disc
  have hE_sub : E ⊆ D ∪ U := by
    intro x hxE
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · exact Or.inl ⟨subset_closure hxE, hxU⟩
  exact hE_uncnt ((hD_cnt.union hU_cnt).mono hE_sub)

end dowker_space
