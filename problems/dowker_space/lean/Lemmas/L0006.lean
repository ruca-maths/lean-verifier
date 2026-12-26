import dowker_space.Statements.L0006

namespace dowker_space

universe u

private lemma normal_shrink {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {F U : Set X} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ H : Set X, IsOpen H ∧ F ⊆ H ∧ closure H ⊆ U := by
  have hdisj : Disjoint F Uᶜ :=
    Set.disjoint_left.mpr fun _ hxF hxU => hxU (hFU hxF)
  obtain ⟨H, V, hH_open, hV_open, hFH, hUV, hHV_disj⟩ :=
    normal_separation hF hU.isClosed_compl hdisj
  refine ⟨H, hH_open, hFH, ?_⟩
  have hHV_sub : H ⊆ Vᶜ :=
    fun _ hxH hxV => Set.disjoint_left.mp hHV_disj hxH hxV
  have hcl : closure H ⊆ Vᶜ := closure_minimal hHV_sub hV_open.isClosed_compl
  have hVcU : Vᶜ ⊆ U := fun _ hx => by
    by_contra hxU
    exact hx (hUV hxU)
  exact hcl.trans hVcU

private def PartialShrink {X : Type u} [TopologicalSpace X] (U : ℕ → Set X) (n : ℕ) :=
  { H : Fin n → Set X //
    (∀ i : Fin n, IsOpen (H i)) ∧
    (∀ i : Fin n, closure (H i) ⊆ U i.val) ∧
    (∀ x : X, (∃ i : Fin n, x ∈ H i) ∨ (∃ k : ℕ, n ≤ k ∧ x ∈ U k)) }

theorem L0006 : L0006.Stmt.{u} := by
  intro X _ _ hcp G hG_open hG_cov
  obtain ⟨β, W, hW_open, hW_cov, hW_lf, hW_ref⟩ := hcp G hG_open hG_cov
  let idx : β → ℕ := fun b => Classical.choose (hW_ref b)
  have hidx : ∀ b : β, W b ⊆ G (idx b) := fun b => Classical.choose_spec (hW_ref b)
  let U : ℕ → Set X := fun n => ⋃ b : β, ⋃ (_ : idx b = n), W b
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n =>
    isOpen_iUnion fun b => isOpen_iUnion fun _ => hW_open b
  have hU_sub : ∀ n : ℕ, U n ⊆ G n := by
    intro n x hx
    rcases Set.mem_iUnion.mp hx with ⟨b, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨heq, hxW⟩
    rw [← heq]
    exact hidx b hxW
  have hU_cov : (⋃ n : ℕ, U n) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ b : β, W b := by rw [hW_cov]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨b, hb⟩
    exact Set.mem_iUnion.mpr ⟨idx b, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨rfl, hb⟩⟩⟩
  have hU_fin : ∀ x : X, {n : ℕ | x ∈ U n}.Finite := by
    intro x
    obtain ⟨t, ht_nhds, ht_fin⟩ := hW_lf x
    have hx_t : x ∈ t := mem_of_mem_nhds ht_nhds
    refine (ht_fin.image idx).subset ?_
    intro n hn
    rcases Set.mem_iUnion.mp hn with ⟨b, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨heq, hxW⟩
    exact ⟨b, ⟨x, hxW, hx_t⟩, heq⟩
  let base : PartialShrink U 0 :=
    ⟨Fin.elim0,
     fun i => i.elim0,
     fun i => i.elim0,
     fun x => Or.inr (by
       have hx : x ∈ ⋃ k, U k := by rw [hU_cov]; trivial
       rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
       exact ⟨k, Nat.zero_le k, hk⟩)⟩
  let step : ∀ n : ℕ, PartialShrink U n → PartialShrink U (n + 1) := fun n s =>
    let E : Set X := (⋃ i : Fin n, s.val i) ∪ (⋃ k : ℕ, ⋃ (_ : n < k), U k)
    let F : Set X := Eᶜ
    have hE_open : IsOpen E :=
      (isOpen_iUnion s.property.1).union
        (isOpen_iUnion fun k => isOpen_iUnion fun _ => hU_open k)
    have hF_closed : IsClosed F := hE_open.isClosed_compl
    have hFU : F ⊆ U n := by
      intro x hxF
      rcases s.property.2.2 x with ⟨i, hi⟩ | ⟨k, hnk, hk⟩
      · exact False.elim (hxF (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)))
      · rcases eq_or_lt_of_le hnk with rfl | hlt
        · exact hk
        · exact False.elim (hxF (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt, hk⟩⟩)))
    let hex := normal_shrink hF_closed (hU_open n) hFU
    let Hn : Set X := Classical.choose hex
    have hHn := Classical.choose_spec hex
    ⟨fun i => if h : i.val < n then s.val ⟨i.val, h⟩ else Hn,
     by
       intro i
       dsimp only
       by_cases h : i.val < n
       · rw [dif_pos h]
         exact s.property.1 ⟨i.val, h⟩
       · rw [dif_neg h]
         exact hHn.1,
     by
       intro i
       dsimp only
       by_cases h : i.val < n
       · rw [dif_pos h]
         exact s.property.2.1 ⟨i.val, h⟩
       · rw [dif_neg h]
         have hi : i.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp h)
         rw [hi]
         exact hHn.2.2,
     by
       intro x
       by_cases hxF : x ∈ F
       · refine Or.inl ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
         dsimp only
         rw [dif_neg (Nat.lt_irrefl n)]
         exact hHn.2.1 hxF
       · have hxE : x ∈ E := Set.not_mem_compl_iff.mp hxF
         rcases hxE with hx1 | hx2
         · rcases Set.mem_iUnion.mp hx1 with ⟨i, hi⟩
           refine Or.inl ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩, ?_⟩
           dsimp only
           rw [dif_pos i.isLt]
           exact hi
         · rcases Set.mem_iUnion.mp hx2 with ⟨k, hk⟩
           rcases Set.mem_iUnion.mp hk with ⟨hlt, hkU⟩
           exact Or.inr ⟨k, Nat.succ_le_of_lt hlt, hkU⟩⟩
  let seq : ∀ n : ℕ, PartialShrink U n := Nat.rec base step
  let H : ℕ → Set X := fun n => (seq (n + 1)).val ⟨n, Nat.lt_succ_self n⟩
  have seq_agree : ∀ (m n : ℕ) (h : n < m), (seq m).val ⟨n, h⟩ = H n := by
    intro m
    induction m with
    | zero =>
      intro n h
      exact False.elim (Nat.not_lt_zero n h)
    | succ m ih =>
      intro n h
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
      · rfl
      · have hstep : (seq (m + 1)).val ⟨n, h⟩ = (seq m).val ⟨n, hlt⟩ := by
          dsimp only [seq, step]
          rw [dif_pos hlt]
        exact hstep.trans (ih n hlt)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n
    exact (seq (n + 1)).property.1 ⟨n, Nat.lt_succ_self n⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨M, hM⟩ := (hU_fin x).bddAbove
    rcases (seq (M + 1)).property.2.2 x with ⟨i, hi⟩ | ⟨k, hk, hxU⟩
    · refine Set.mem_iUnion.mpr ⟨i.val, ?_⟩
      rwa [← seq_agree (M + 1) i.val i.isLt]
    · exfalso
      have hkM : k ≤ M := hM hxU
      exact Nat.not_lt_of_ge hkM (Nat.lt_of_succ_le hk)
  · intro n
    exact ((seq (n + 1)).property.2.1 ⟨n, Nat.lt_succ_self n⟩).trans (hU_sub n)

end dowker_space
