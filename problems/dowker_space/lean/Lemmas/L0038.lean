import dowker_space.Statements.L0038
import dowker_space.Lemmas.L0001
import Mathlib.Data.Finset.Max

namespace dowker_space

universe u

theorem L0038 : L0038.Stmt.{u} := by
  intro X _ _ hsub
  refine (L0001.{u} X).1.mpr fun F hF_closed hF_anti hF_inter => ?_
  have hU_open : ∀ i : ULift.{u} ℕ, IsOpen (F i.down)ᶜ := fun i =>
    (hF_closed i.down).isOpen_compl
  have hU_cov : (⋃ i : ULift.{u} ℕ, (F i.down)ᶜ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_contra hx
    push_neg at hx
    have hx_mem : x ∈ ⋂ n : ℕ, F n := Set.mem_iInter.mpr fun n => hx ⟨n⟩
    rw [hF_inter] at hx_mem
    exact hx_mem
  obtain ⟨β, W, hW_open, hW_cov, hW_ref, hW_pf⟩ :=
    hsub (ULift.{u} ℕ) (fun i => (F i.down)ᶜ) hU_open hU_cov
  let C : ℕ → ℕ → Set X := fun n k =>
    (⋃ (b : β n) (_ : ¬ W n b ⊆ (F k)ᶜ), W n b)ᶜ
  have hC_closed : ∀ n k, IsClosed (C n k) := fun n k =>
    (isOpen_iUnion fun b => isOpen_iUnion fun _ => hW_open n b).isClosed_compl
  have hC_sub : ∀ n k, C n k ⊆ (F k)ᶜ := by
    intro n k x hx
    have hx_cov : x ∈ ⋃ b : β n, W n b := by
      rw [hW_cov n]
      exact Set.mem_univ x
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx_cov
    have hb_sub : W n b ⊆ (F k)ᶜ := by
      by_contra hnot
      exact hx (Set.mem_iUnion₂.mpr ⟨b, hnot, hb⟩)
    exact hb_sub hb
  have hC_cov : ∀ x : X, ∃ n k, x ∈ C n k := by
    intro x
    obtain ⟨n, hfin⟩ := hW_pf x
    let J : Finset (β n) := hfin.toFinset
    let idx : β n → ℕ := fun b => (Classical.choose (hW_ref n b)).down
    let k : ℕ := J.sup idx
    refine ⟨n, k, ?_⟩
    intro hx
    obtain ⟨b, hnot, hxb⟩ := Set.mem_iUnion₂.mp hx
    have hbJ : b ∈ J := hfin.mem_toFinset.mpr hxb
    have hle : idx b ≤ k := Finset.le_sup (f := idx) hbJ
    have hW_sub_idx : W n b ⊆ (F (idx b))ᶜ := Classical.choose_spec (hW_ref n b)
    have hidx_sub_k : (F (idx b))ᶜ ⊆ (F k)ᶜ := Set.compl_subset_compl.mpr (hF_anti hle)
    exact hnot (hW_sub_idx.trans hidx_sub_k)
  let D : ℕ → Set X := fun m =>
    ⋃ (n : Fin (m + 1)), ⋃ (k : Fin (m + 1)), C n.val k.val
  have hD_closed : ∀ m, IsClosed (D m) := fun m =>
    isClosed_iUnion_of_finite fun (n : Fin (m + 1)) =>
      isClosed_iUnion_of_finite fun (k : Fin (m + 1)) =>
        hC_closed n.val k.val
  refine ⟨fun m => (D m)ᶜ, fun m => (hD_closed m).isOpen_compl, ?_, ?_⟩
  · intro m x hxF hxD
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxD
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
    have hk_le : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    have hxFk : x ∈ F k.val := hF_anti hk_le hxF
    exact hC_sub n.val k.val hk hxFk
  · ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    push_neg
    obtain ⟨n, k, hnk⟩ := hC_cov x
    refine ⟨max n k, ?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le (le_max_left n k)⟩, ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le (le_max_right n k)⟩, hnk⟩

end dowker_space
