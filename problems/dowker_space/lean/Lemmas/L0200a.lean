import dowker_space.Statements.L0200a

namespace dowker_space
universe u

theorem L0200a : L0200a.Stmt.{u} := by
  intro X _ F W O hW hW_dec hW_empty hO hO_dec hFO hO_empty
  have hW_anti : ∀ {a b}, a ≤ b → W b ⊆ W a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hW_dec _).trans ih
  have hO_anti : ∀ k {a b}, a ≤ b → O b k ⊆ O a k := by
    intro k a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hO_dec k _).trans ih
  let G : ℕ → Set X := fun n => W n ∪ ⋂ k ∈ Finset.range (n + 1), (O n k ∪ W k)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n
    refine (hW n).union ?_
    exact isOpen_biInter_finset fun k _ => (hO n k).union (hW k)
  · intro n x hxFn
    by_cases hxWn : x ∈ W n
    · exact Or.inl hxWn
    · refine Or.inr ?_
      simp only [Set.mem_iInter]
      intro k _
      by_cases hxWk : x ∈ W k
      · exact Or.inr hxWk
      · exact Or.inl (hFO n k ⟨hxFn, hxWk⟩)
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hxG
    have hx_not_all : ¬ ∀ k, x ∈ W k := by
      intro hall
      have hmem : x ∈ ⋂ k, W k := Set.mem_iInter.mpr hall
      rw [hW_empty] at hmem
      exact hmem
    push_neg at hx_not_all
    rcases hx_not_all with ⟨k₀, hxk₀⟩
    have hx_all_O : ∀ n, x ∈ O n k₀ \ W k₀ := by
      intro n
      have hm : x ∈ O (max n k₀) k₀ := by
        have hnotW : x ∉ W (max n k₀) := fun h => hxk₀ (hW_anti (le_max_right n k₀) h)
        rcases hxG (max n k₀) with hWmax | hImax
        · exact False.elim (hnotW hWmax)
        · have hk_mem : k₀ ∈ Finset.range (max n k₀ + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n k₀))
          rcases Set.mem_iInter₂.mp hImax k₀ hk_mem with hOmax | hWk₀
          · exact hOmax
          · exact False.elim (hxk₀ hWk₀)
      exact ⟨hO_anti k₀ (le_max_left n k₀) hm, hxk₀⟩
    have hmem : x ∈ ⋂ n, O n k₀ \ W k₀ := Set.mem_iInter.mpr hx_all_O
    rw [hO_empty k₀] at hmem
    exact hmem

end dowker_space
