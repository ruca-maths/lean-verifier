import dowker_space.Statements.L0201a

namespace dowker_space
universe u

theorem L0201a : L0201a.Stmt.{u} := by
  intro X _ S F G H hG hSG hG_inter hFG hH hH_dec hFH hH_empty
  have hH_anti : ∀ k {a b}, a ≤ b → H b k ⊆ H a k := by
    intro k a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hH_dec k _).trans ih
  let O : ℕ → Set X := fun n => (closure (G n))ᶜ ∩ ⋂ k ∈ Finset.range (n + 1), (H n k ∪ G k)
  refine ⟨O, ?_, ?_, ?_⟩
  · intro n
    refine isClosed_closure.isOpen_compl.inter ?_
    exact isOpen_biInter_finset fun k _ => (hH n k).union (hG k)
  · intro n x hxFn
    refine ⟨Set.disjoint_left.mp (hFG n) hxFn, ?_⟩
    simp only [Set.mem_iInter]
    intro k _
    by_cases hxGk : x ∈ G k
    · exact Or.inr hxGk
    · exact Or.inl (hFH n k ⟨hxFn, hxGk⟩)
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hxO
    have hx_not_S : x ∉ S := by
      intro hxS
      exact (hxO 0).1 (subset_closure (hSG 0 hxS))
    have hx_not_all : ¬ ∀ k, x ∈ G k := by
      intro hall
      have hxcl : x ∈ ⋂ k, closure (G k) := Set.mem_iInter.mpr (fun k => subset_closure (hall k))
      rw [hG_inter] at hxcl
      exact hx_not_S hxcl
    push_neg at hx_not_all
    rcases hx_not_all with ⟨k₀, hxk₀⟩
    have hx_all_H : ∀ n, x ∈ H n k₀ \ G k₀ := by
      intro n
      have hm : x ∈ H (max n k₀) k₀ := by
        have hk_mem : k₀ ∈ Finset.range (max n k₀ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n k₀))
        rcases Set.mem_iInter₂.mp (hxO (max n k₀)).2 k₀ hk_mem with hHmax | hGk₀
        · exact hHmax
        · exact False.elim (hxk₀ hGk₀)
      exact ⟨hH_anti k₀ (le_max_left n k₀) hm, hxk₀⟩
    have hmem : x ∈ ⋂ n, H n k₀ \ G k₀ := Set.mem_iInter.mpr hx_all_H
    rw [hH_empty k₀] at hmem
    exact hmem

end dowker_space
