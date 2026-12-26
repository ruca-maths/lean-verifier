import dowker_space.Statements.L0164a

namespace dowker_space
universe u

theorem L0164a : L0164a.Stmt.{u} := by
  intro X _ hcwh F hF D hD_closed hD_disc
  let D' : Set X := Subtype.val '' D
  have hD'_closed : IsClosed D' := by
    rcases isClosed_induced_iff.mp hD_closed with ⟨T, hT_closed, hT_eq⟩
    have hEq : D' = T ∩ F := by
      ext x
      constructor
      · intro ⟨y, hyD, hyx⟩
        have hyT : y ∈ Subtype.val ⁻¹' T := by
          rw [hT_eq]
          exact hyD
        refine ⟨?_, ?_⟩
        · rw [← hyx]
          exact hyT
        · rw [← hyx]
          exact y.2
      · intro ⟨hxT, hxF⟩
        refine ⟨⟨x, hxF⟩, ?_, rfl⟩
        rw [← hT_eq]
        exact hxT
    rw [hEq]
    exact hT_closed.inter hF
  have hD'_disc : ∀ x ∈ D', ∃ W : Set X, IsOpen W ∧ W ∩ D' = {x} := by
    intro x ⟨d, hdD, hdx⟩
    rcases hD_disc d hdD with ⟨W_sub, hW_sub_open, hW_sub_inter⟩
    rcases isOpen_induced_iff.mp hW_sub_open with ⟨W, hW_open, hW_eq⟩
    refine ⟨W, hW_open, ?_⟩
    ext y
    constructor
    · intro ⟨hyW, ⟨e, heD, hey⟩⟩
      have heW_sub : e ∈ W_sub := by
        rw [← hW_eq]
        change e.1 ∈ W
        rw [hey]
        exact hyW
      have he_eq : e ∈ ({d} : Set F) := by
        rw [← hW_sub_inter]
        exact ⟨heW_sub, heD⟩
      rw [Set.mem_singleton_iff] at he_eq ⊢
      rw [← hey, he_eq, hdx]
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, ← hdx]
      have hdW_sub : d ∈ W_sub := by
        have : d ∈ W_sub ∩ D := by
          rw [hW_sub_inter]
          exact Set.mem_singleton d
        exact this.1
      have hdW : d.1 ∈ W := by
        have : d ∈ Subtype.val ⁻¹' W := by
          rw [hW_eq]
          exact hdW_sub
        exact this
      exact ⟨hdW, ⟨d, hdD, rfl⟩⟩
  rcases hcwh D' hD'_closed hD'_disc with ⟨V', hV', hdisj'⟩
  refine ⟨fun d => Subtype.val ⁻¹' V' d.1, ?_, ?_⟩
  · intro d hdD
    have hdD' : d.1 ∈ D' := ⟨d, hdD, rfl⟩
    exact ⟨(hV' d.1 hdD').1.preimage continuous_subtype_val, (hV' d.1 hdD').2⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    have hne' : d₁.1 ≠ d₂.1 := fun h => hne (Subtype.ext h)
    have hdisj_val : Disjoint (V' d₁.1) (V' d₂.1) :=
      hdisj' ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩ hne'
    exact Set.disjoint_left.mpr (fun z hz1 hz2 => Set.disjoint_left.mp hdisj_val hz1 hz2)

end dowker_space
