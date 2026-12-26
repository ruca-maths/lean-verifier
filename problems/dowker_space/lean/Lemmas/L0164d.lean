import dowker_space.Statements.L0164d

namespace dowker_space
universe u

theorem L0164d : L0164d.Stmt.{u} := by
  intro X _ W hX_dowker hW_clopen hW_cp
  haveI : T1Space X := hX_dowker.1.toT1Space
  haveI : NormalSpace X := hX_dowker.1.toNormalSpace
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
  have closed_val_image : ∀ {S : Set X}, IsClosed S → ∀ {F : Set S}, IsClosed F → IsClosed (Subtype.val '' F) := by
    intro S hS F hF
    rcases isClosed_induced_iff.mp hF with ⟨G, hG, rfl⟩
    have heq : Subtype.val '' (Subtype.val ⁻¹' G : Set S) = G ∩ S := by
      ext x
      simp [and_comm]
    rw [heq]
    exact hG.inter hS
  have hWc_closed : IsClosed (Wᶜ : Set X) := hW_clopen.isOpen.isClosed_compl
  haveI : NormalSpace (Wᶜ : Set X) := by
    refine ⟨fun s t hs ht hst => ?_⟩
    have hs' : IsClosed (Subtype.val '' s) := closed_val_image hWc_closed hs
    have ht' : IsClosed (Subtype.val '' t) := closed_val_image hWc_closed ht
    have hst' : Disjoint (Subtype.val '' s) (Subtype.val '' t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      have heq : y = x := Subtype.ext hyx
      rw [← heq] at hx
      exact Set.disjoint_left.mp hst hx hy
    rcases normal_separation hs' ht' hst' with ⟨u, v, hu, hv, hsu, htv, huv⟩
    refine ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v,
      hu.preimage continuous_subtype_val, hv.preimage continuous_subtype_val,
      ?_, ?_, huv.preimage Subtype.val⟩
    · intro x hx
      exact hsu ⟨x, hx, rfl⟩
    · intro x hx
      exact htv ⟨x, hx, rfl⟩
  have hWc_t4 : T4Space (Wᶜ : Set X) :=
    { toT1Space := inferInstance
      toNormalSpace := inferInstance }
  refine ⟨hWc_t4, ?_⟩
  intro hWc_cp
  apply hX_dowker.2
  intro V hV_open hV_cover
  let VW : ℕ → Set W := fun n => Subtype.val ⁻¹' (V n)
  let VWc : ℕ → Set (Wᶜ : Set X) := fun n => Subtype.val ⁻¹' (V n)
  have hVW_open : ∀ n, IsOpen (VW n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVWc_open : ∀ n, IsOpen (VWc n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVW_cover : (⋃ n, VW n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VW, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  have hVWc_cover : (⋃ n, VWc n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VWc, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  rcases hW_cp VW hVW_open hVW_cover with ⟨βW, U1, hU1_open, hU1_cover, hU1_lf, hU1_ref⟩
  rcases hWc_cp VWc hVWc_open hVWc_cover with ⟨βWc, U2, hU2_open, hU2_cover, hU2_lf, hU2_ref⟩
  have hdisj : Disjoint W Wᶜ := disjoint_compl_right
  have hunion : W ∪ Wᶜ = Set.univ := Set.union_compl_self W
  let U : βW ⊕ βWc → Set X := fun
    | Sum.inl a => Subtype.val '' U1 a
    | Sum.inr b => Subtype.val '' U2 b
  refine ⟨βW ⊕ βWc, U, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl a => exact open_val_image hW_clopen.isOpen (hU1_open a)
    | inr b => exact open_val_image hW_clopen.compl.isOpen (hU2_open b)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ W ∪ Wᶜ := by
      rw [hunion]
      trivial
    rcases hx with hxW | hxWc
    · have hmem : (⟨x, hxW⟩ : W) ∈ (⋃ a, U1 a) := by
        rw [hU1_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨a, ha⟩
      exact ⟨Sum.inl a, ⟨⟨x, hxW⟩, ha, rfl⟩⟩
    · have hmem : (⟨x, hxWc⟩ : (Wᶜ : Set X)) ∈ (⋃ b, U2 b) := by
        rw [hU2_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨b, hb⟩
      exact ⟨Sum.inr b, ⟨⟨x, hxWc⟩, hb, rfl⟩⟩
  · intro x
    have hx : x ∈ W ∪ Wᶜ := by
      rw [hunion]
      trivial
    rcases hx with hxW | hxWc
    · rcases hU1_lf ⟨x, hxW⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t, mem_nhds_val_image hW_clopen.isOpen ht_nhds, ?_⟩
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
        have hyW : y1.1 ∈ W := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj hyW y1.2)
    · rcases hU2_lf ⟨x, hxWc⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t, mem_nhds_val_image hW_clopen.compl.isOpen ht_nhds, ?_⟩
      refine (ht_fin.image Sum.inr).subset ?_
      intro i hi
      cases i with
      | inl a =>
        rcases hi with ⟨y, ⟨y1, _, rfl⟩, ⟨y2, _, hy21⟩⟩
        have hyWc : y1.1 ∈ Wᶜ := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj y1.2 hyWc)
      | inr b =>
        rcases hi with ⟨y, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy21⟩⟩
        have heq : y1 = y2 := Subtype.ext hy21.symm
        refine ⟨b, ⟨y1, hy1, ?_⟩, rfl⟩
        rw [heq]
        exact hy2
  · intro i
    cases i with
    | inl a =>
      rcases hU1_ref a with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy
    | inr b =>
      rcases hU2_ref b with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy

end dowker_space
