import dowker_space.Statements.L0164b

namespace dowker_space
universe u

theorem L0164b : L0164b.Stmt.{u} := by
  intro X _ F hF hX V hV_open hV_cover
  have hU_exists : ∀ n, ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = V n := by
    intro n
    exact isOpen_induced_iff.mp (hV_open n)
  choose U hU_open hU_pre using hU_exists
  let U' : ℕ → Set X := fun n => U n ∪ Fᶜ
  have hU'_open : ∀ n, IsOpen (U' n) := by
    intro n
    exact (hU_open n).union hF.isOpen_compl
  have hU'_cover : (⋃ n, U' n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U', Set.mem_union, Set.mem_compl_iff]
    by_cases hx : x ∈ F
    · have hmem : (⟨x, hx⟩ : F) ∈ (⋃ n, V n) := by
        rw [hV_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
      refine ⟨n, Or.inl ?_⟩
      rw [← hU_pre n] at hn
      exact hn
    · exact ⟨0, Or.inr hx⟩
  rcases hX U' hU'_open hU'_cover with ⟨β, W, hW_open, hW_cover, hW_lf, hW_ref⟩
  refine ⟨β, fun b => Subtype.val ⁻¹' (W b), ?_, ?_, ?_, ?_⟩
  · intro b
    exact (hW_open b).preimage continuous_subtype_val
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ b, W b) := by
      rw [hW_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  · intro x
    rcases hW_lf x.1 with ⟨t, ht_nhds, ht_fin⟩
    refine ⟨Subtype.val ⁻¹' t,
      continuous_subtype_val.continuousAt.preimage_mem_nhds ht_nhds, ?_⟩
    refine ht_fin.subset ?_
    intro b hb
    rcases hb with ⟨y, hy_W, hy_t⟩
    exact ⟨y.1, hy_W, hy_t⟩
  · intro b
    rcases hW_ref b with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro x hx
    have hx' : x.1 ∈ U n ∪ Fᶜ := hn hx
    rcases hx' with hU | hFc
    · rw [← hU_pre n]
      exact hU
    · exact False.elim (hFc x.2)

end dowker_space
