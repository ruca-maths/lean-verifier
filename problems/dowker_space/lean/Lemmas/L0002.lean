import dowker_space.Statements.L0002

namespace dowker_space

universe u

abbrev L0002.Stmt : Prop := L0002_stmt.{u}

theorem L0002 : L0002.Stmt.{u} := by
  intro X _ Y hY
  have hCP : CountablyParacompactSpace X → CountablyParacompactSpace (Subtype Y) := by
    intro hX V hV_open hV_cover
    have hG_ex : ∀ n : ℕ, ∃ G : Set X, IsOpen G ∧ Subtype.val ⁻¹' G = V n := fun n =>
      isOpen_induced_iff.mp (hV_open n)
    choose G hG_open hG_pre using hG_ex
    let K : ℕ → Set X := fun n =>
      match n with
      | 0 => Yᶜ
      | n + 1 => G n
    have hK_open : ∀ n, IsOpen (K n) := by
      intro n
      cases n with
      | zero => exact hY.isOpen_compl
      | succ n => exact hG_open n
    have hK_cover : (⋃ n, K n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ Y
      · have hx' : (⟨x, hx⟩ : Subtype Y) ∈ ⋃ n, V n := by
          rw [hV_cover]; exact Set.mem_univ _
        rw [Set.mem_iUnion] at hx'
        rcases hx' with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        change x ∈ G n
        rw [← hG_pre n] at hn
        exact hn
      · exact ⟨0, hx⟩
    rcases hX K hK_open hK_cover with ⟨β, W, hW_open, hW_cover, hW_lf, hW_ref⟩
    let β' : Type u := { b : β // (W b ∩ Y).Nonempty }
    let W' : β' → Set (Subtype Y) := fun b' => Subtype.val ⁻¹' (W b'.1)
    refine ⟨β', W', ?_, ?_, ?_, ?_⟩
    · intro b'
      exact (hW_open b'.1).preimage continuous_subtype_val
    · ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hy : y.1 ∈ ⋃ b, W b := by
        rw [hW_cover]; exact Set.mem_univ _
      rw [Set.mem_iUnion] at hy
      rcases hy with ⟨b, hb⟩
      have hne : (W b ∩ Y).Nonempty := ⟨y.1, hb, y.2⟩
      exact ⟨⟨b, hne⟩, hb⟩
    · intro y
      rcases hW_lf y.1 with ⟨t, ht, hfin⟩
      refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt.preimage_mem_nhds ht, ?_⟩
      have hinj : Function.Injective (fun b' : β' => b'.1) := fun _ _ h => Subtype.ext h
      have hpre : ((fun b' : β' => b'.1) ⁻¹' {b : β | (W b ∩ t).Nonempty}).Finite :=
        hfin.preimage hinj.injOn
      exact hpre.subset fun b' hb' => by
        rcases hb' with ⟨y', hy'W, hy't⟩
        exact ⟨y'.1, hy'W, hy't⟩
    · intro b'
      rcases hW_ref b'.1 with ⟨n, hn⟩
      cases n with
      | zero =>
        exfalso
        rcases b'.2 with ⟨x, hxW, hxY⟩
        exact hn hxW hxY
      | succ n =>
        refine ⟨n, ?_⟩
        intro y hy
        rw [← hG_pre n]
        exact hn hy
  have hNorm : NormalSpace X → NormalSpace (Subtype Y) := by
    intro hN
    constructor
    intro s t hs ht hst
    rcases isClosed_induced_iff.mp hs with ⟨s', hs', rfl⟩
    rcases isClosed_induced_iff.mp ht with ⟨t', ht', rfl⟩
    have hsY : IsClosed (s' ∩ Y) := hs'.inter hY
    have htY : IsClosed (t' ∩ Y) := ht'.inter hY
    have hdisj : Disjoint (s' ∩ Y) (t' ∩ Y) := by
      rw [Set.disjoint_left]
      rintro x ⟨hxs, hxY⟩ ⟨hxt, -⟩
      have hy_s : (⟨x, hxY⟩ : Subtype Y) ∈ Subtype.val ⁻¹' s' := hxs
      have hy_t : (⟨x, hxY⟩ : Subtype Y) ∈ Subtype.val ⁻¹' t' := hxt
      exact Set.disjoint_left.mp hst hy_s hy_t
    rcases normal_separation hsY htY hdisj with ⟨u, v, hu, hv, hsu, htv, huv⟩
    refine ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v,
      hu.preimage continuous_subtype_val, hv.preimage continuous_subtype_val,
      ?_, ?_, huv.preimage Subtype.val⟩
    · intro y hy
      exact hsu ⟨hy, y.2⟩
    · intro y hy
      exact htv ⟨hy, y.2⟩
  have hT4 : T4Space X → T4Space (Subtype Y) := by
    intro hX
    exact { toNormalSpace := hNorm hX.toNormalSpace, toT1Space := inferInstance }
  exact ⟨hCP, hNorm, hT4⟩

end dowker_space
