import dowker_space.Statements.L0168a

namespace dowker_space
universe u

theorem L0168a : L0168a.Stmt.{u} := by
  intro K _ _ x D _ hinf hclosedL hdisc
  by_contra hx
  have hU : ∀ y : K, ∃ U : Set K, IsOpen U ∧ y ∈ U ∧ (U ∩ D).Subsingleton := by
    intro y
    by_cases hyx : y = x
    · refine ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
      · rw [hyx]
        exact hx
      · intro a ha _ _
        exact False.elim (ha.1 (subset_closure ha.2))
    · by_cases hyD : y ∈ D
      · obtain ⟨U, hUopen, hUD⟩ := hdisc y hyD
        have hyU : y ∈ U := by
          have : y ∈ U ∩ D := by
            rw [hUD]
            exact Set.mem_singleton y
          exact this.1
        refine ⟨U, hUopen, hyU, ?_⟩
        rw [hUD]
        exact Set.subsingleton_singleton
      · obtain ⟨U, hUopen, hyU, hdisj⟩ := hclosedL y hyx hyD
        refine ⟨U, hUopen, hyU, ?_⟩
        rw [hdisj.inter_eq]
        exact Set.subsingleton_empty
  choose U hUopen hmem hsub using hU
  have hcover : (Set.univ : Set K) ⊆ ⋃ y : K, U y := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, hmem y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  have hDsub : D ⊆ ⋃ y ∈ t, U y ∩ D := by
    intro d hd
    obtain ⟨y, hyt, hdy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ d))
    exact Set.mem_iUnion₂.mpr ⟨y, hyt, hdy, hd⟩
  have hfin : (⋃ y ∈ t, U y ∩ D).Finite :=
    t.finite_toSet.biUnion fun y _ => (hsub y).finite
  exact hinf (hfin.subset hDsub)

end dowker_space
