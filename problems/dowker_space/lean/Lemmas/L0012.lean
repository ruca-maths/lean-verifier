import dowker_space.Statements.L0012
import dowker_space.Lemmas.L0001
import Mathlib.Data.Finset.Max

namespace dowker_space

universe u

theorem L0012 : L0012.Stmt.{u} := by
  have hpart_a : ∀ (Y : Type u) [TopologicalSpace Y] (U : ℕ → Set Y),
      Monotone U →
      (∀ n, IsOpen (U n)) →
      (⋃ n, U n) = Set.univ →
      ((∃ (β : Type u) (W : β → Set Y),
          (∀ b, IsOpen (W b)) ∧
          (⋃ b, W b) = Set.univ ∧
          Aux.L0012.PointFinite W ∧
          ∀ b, ∃ n, W b ⊆ U n) ↔
        (∃ F : ℕ → Set Y,
          Monotone F ∧
          (∀ n, IsClosed (F n)) ∧
          (∀ n, F n ⊆ U n) ∧
          (⋃ n, F n) = Set.univ)) := by
    intro Y _ U hU_mono hU_open hU_cov
    constructor
    · rintro ⟨β, W, hW_open, hW_cov, hW_pf, hW_ref⟩
      let F : ℕ → Set Y := fun n => (⋃ (b : β) (_ : ¬ W b ⊆ U n), W b)ᶜ
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · intro m n hmn y hy hy_mem
        apply hy
        simp only [Set.mem_iUnion] at hy_mem ⊢
        rcases hy_mem with ⟨b, hb_not, hyb⟩
        exact ⟨b, fun hbm => hb_not (hbm.trans (hU_mono hmn)), hyb⟩
      · intro n
        exact (isOpen_iUnion fun b => isOpen_iUnion fun _ => hW_open b).isClosed_compl
      · intro n y hy
        have hy_cov : y ∈ ⋃ b, W b := by rw [hW_cov]; exact Set.mem_univ y
        rw [Set.mem_iUnion] at hy_cov
        rcases hy_cov with ⟨b, hyb⟩
        have hsub : W b ⊆ U n := by
          by_contra hb_not
          apply hy
          simp only [Set.mem_iUnion]
          exact ⟨b, hb_not, hyb⟩
        exact hsub hyb
      · apply Set.eq_univ_of_forall
        intro y
        let J : Finset β := (hW_pf y).toFinset
        let k : β → ℕ := fun b => Classical.choose (hW_ref b)
        have hk : ∀ b, W b ⊆ U (k b) := fun b => Classical.choose_spec (hW_ref b)
        let m : ℕ := J.sup k
        rw [Set.mem_iUnion]
        refine ⟨m, ?_⟩
        intro hy_mem
        simp only [Set.mem_iUnion] at hy_mem
        rcases hy_mem with ⟨b, hb_not, hyb⟩
        have hbJ : b ∈ J := (hW_pf y).mem_toFinset.mpr hyb
        have hkm : k b ≤ m := Finset.le_sup (f := k) hbJ
        exact hb_not ((hk b).trans (hU_mono hkm))
    · rintro ⟨F, hF_mono, hF_closed, hFU, hF_cov⟩
      let V : ℕ → Set Y := fun n =>
        match n with
        | 0 => U 0
        | k + 1 => U (k + 1) \ F k
      refine ⟨ULift.{u} ℕ, fun b => V b.down, ?_, ?_, ?_, ?_⟩
      · intro b
        cases b.down with
        | zero => exact hU_open 0
        | succ k => exact (hU_open (k + 1)).sdiff (hF_closed k)
      · apply Set.eq_univ_of_forall
        intro y
        have hy_cov : y ∈ ⋃ n, F n := by rw [hF_cov]; exact Set.mem_univ y
        rw [Set.mem_iUnion] at hy_cov
        classical
        let m := Nat.find hy_cov
        have hm : y ∈ F m := Nat.find_spec hy_cov
        rw [Set.mem_iUnion]
        refine ⟨ULift.up m, ?_⟩
        cases hm_eq : m with
        | zero =>
          rw [hm_eq] at hm
          exact hFU 0 hm
        | succ k =>
          rw [hm_eq] at hm
          have hnot : y ∉ F k := by
            have hlt : k < m := by omega
            exact Nat.find_min hy_cov hlt
          exact ⟨hFU (k + 1) hm, hnot⟩
      · intro y
        have hy_cov : y ∈ ⋃ n, F n := by rw [hF_cov]; exact Set.mem_univ y
        rw [Set.mem_iUnion] at hy_cov
        rcases hy_cov with ⟨k, hyk⟩
        refine (((Finset.range (k + 1)).image ULift.up).finite_toSet).subset ?_
        intro b hb
        have hle : b.down ≤ k := by
          by_contra hgt
          push_neg at hgt
          obtain ⟨j, hj⟩ : ∃ j, b.down = j + 1 := ⟨b.down - 1, by omega⟩
          have hkj : k ≤ j := by omega
          have hyj : y ∈ F j := hF_mono hkj hyk
          have hmem : y ∈ U (j + 1) \ F j := by
            change y ∈ V b.down at hb
            rw [hj] at hb
            exact hb
          exact hmem.2 hyj
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨b.down, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
      · intro b
        refine ⟨b.down, ?_⟩
        cases b.down with
        | zero => exact Set.Subset.rfl
        | succ k => exact Set.diff_subset
  constructor
  · exact hpart_a
  · intro X _ _
    constructor
    · intro hcp V hV_open hV_cov
      rcases hcp V hV_open hV_cov with ⟨β, W, hW_open, hW_cov, hW_lf, hW_ref⟩
      refine ⟨β, W, hW_open, hW_cov, ?_, hW_ref⟩
      intro x
      rcases hW_lf x with ⟨t, ht, hfin⟩
      exact hfin.subset fun b hb => ⟨x, hb, mem_of_mem_nhds ht⟩
    · intro hcm
      refine (L0001.{u} X).1.mpr ?_
      intro K hK_closed hK_anti hK_empty
      let U : ℕ → Set X := fun n => (K n)ᶜ
      have hU_mono : Monotone U := fun m n hmn => Set.compl_subset_compl.mpr (hK_anti hmn)
      have hU_open : ∀ n, IsOpen (U n) := fun n => (hK_closed n).isOpen_compl
      have hU_cov : (⋃ n, U n) = Set.univ := by
        rw [show (⋃ n, U n) = (⋂ n, K n)ᶜ by simp [U], hK_empty, Set.compl_empty]
      have hpf := hcm U hU_open hU_cov
      rcases (hpart_a X U hU_mono hU_open hU_cov).mp hpf with
        ⟨F, _, hF_closed, hFU, hF_cov⟩
      refine ⟨fun n => (F n)ᶜ, fun n => (hF_closed n).isOpen_compl, ?_, ?_⟩
      · intro n x hxK hxF
        exact hFU n hxF hxK
      · rw [show (⋂ n, (F n)ᶜ) = (⋃ n, F n)ᶜ by simp, hF_cov, Set.compl_univ]

end dowker_space
