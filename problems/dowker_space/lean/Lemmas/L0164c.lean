import dowker_space.Statements.L0164c

namespace dowker_space
universe u

theorem L0164c : L0164c.Stmt.{u} := by
  intro X _ A B hA_clopen hB_clopen hdisj hunion hA_cp hB_cp V hV_open hV_cover
  have open_val_image : ∀ {S : Set X}, IsOpen S → ∀ {U : Set S}, IsOpen U → IsOpen (Subtype.val '' U) := by
    intro S hS U hU
    rcases isOpen_induced_iff.mp hU with ⟨G, hG, rfl⟩
    have heq : Subtype.val '' (Subtype.val ⁻¹' G : Set S) = G ∩ S := by
      ext x
      simp [and_comm]
    rw [heq]
    exact hG.inter hS
  have mem_nhds_val_image : ∀ {S : Set X}, IsOpen S → ∀ {x : S} {t : Set S},
      t ∈ nhds x → Subtype.val '' t ∈ nhds (x : X) := by
    intro S hS x t ht
    rcases mem_nhds_iff.mp ht with ⟨u, hut, hu_open, hxu⟩
    exact mem_nhds_iff.mpr ⟨Subtype.val '' u, Set.image_subset Subtype.val hut,
      open_val_image hS hu_open, ⟨x, hxu, rfl⟩⟩
  let VA : ℕ → Set A := fun n => Subtype.val ⁻¹' (V n)
  let VB : ℕ → Set B := fun n => Subtype.val ⁻¹' (V n)
  have hVA_open : ∀ n, IsOpen (VA n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVB_open : ∀ n, IsOpen (VB n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVA_cover : (⋃ n, VA n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VA, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  have hVB_cover : (⋃ n, VB n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VB, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  rcases hA_cp VA hVA_open hVA_cover with ⟨βA, WA, hWA_open, hWA_cover, hWA_lf, hWA_ref⟩
  rcases hB_cp VB hVB_open hVB_cover with ⟨βB, WB, hWB_open, hWB_cover, hWB_lf, hWB_ref⟩
  let W : βA ⊕ βB → Set X := fun
    | Sum.inl a => Subtype.val '' WA a
    | Sum.inr b => Subtype.val '' WB b
  refine ⟨βA ⊕ βB, W, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl a => exact open_val_image hA_clopen.isOpen (hWA_open a)
    | inr b => exact open_val_image hB_clopen.isOpen (hWB_open b)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ A ∪ B := by
      rw [hunion]
      trivial
    rcases hx with hxA | hxB
    · have hmem : (⟨x, hxA⟩ : A) ∈ (⋃ a, WA a) := by
        rw [hWA_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨a, ha⟩
      exact ⟨Sum.inl a, ⟨⟨x, hxA⟩, ha, rfl⟩⟩
    · have hmem : (⟨x, hxB⟩ : B) ∈ (⋃ b, WB b) := by
        rw [hWB_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨b, hb⟩
      exact ⟨Sum.inr b, ⟨⟨x, hxB⟩, hb, rfl⟩⟩
  · intro x
    have hx : x ∈ A ∪ B := by
      rw [hunion]
      trivial
    rcases hx with hxA | hxB
    · rcases hWA_lf ⟨x, hxA⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t, mem_nhds_val_image hA_clopen.isOpen ht_nhds, ?_⟩
      refine (ht_fin.image Sum.inl).subset ?_
      intro i hi
      cases i with
      | inl a =>
        rcases hi with ⟨y, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy21⟩⟩
        have heq : y1 = y2 := Subtype.ext hy21.symm
        refine ⟨a, ⟨y1, hy1, ?_⟩, rfl⟩
        rw [heq]
        exact hy2
      | inr b =>
        rcases hi with ⟨y, ⟨y1, _, rfl⟩, ⟨y2, _, hy21⟩⟩
        have hyA : y1.1 ∈ A := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj hyA y1.2)
    · rcases hWB_lf ⟨x, hxB⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t, mem_nhds_val_image hB_clopen.isOpen ht_nhds, ?_⟩
      refine (ht_fin.image Sum.inr).subset ?_
      intro i hi
      cases i with
      | inl a =>
        rcases hi with ⟨y, ⟨y1, _, rfl⟩, ⟨y2, _, hy21⟩⟩
        have hyB : y1.1 ∈ B := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj y1.2 hyB)
      | inr b =>
        rcases hi with ⟨y, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy21⟩⟩
        have heq : y1 = y2 := Subtype.ext hy21.symm
        refine ⟨b, ⟨y1, hy1, ?_⟩, rfl⟩
        rw [heq]
        exact hy2
  · intro i
    cases i with
    | inl a =>
      rcases hWA_ref a with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy
    | inr b =>
      rcases hWB_ref b with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy

end dowker_space
