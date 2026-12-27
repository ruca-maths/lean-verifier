import dowker_space.Statements.L0261
import dowker_space.Lemmas.L0001

namespace dowker_space

universe u

theorem L0261 : L0261.Stmt.{u} := by
  intro W _ _ hcard
  haveI : Countable W := Cardinal.mk_le_aleph0_iff.mp hcard
  refine (L0001.{u} W).1.mpr ?_
  intro F _hF_closed hF_anti hF_inter
  by_cases hW : IsEmpty W
  · refine ⟨fun _ => (∅ : Set W), fun _ => isOpen_empty, ?_, ?_⟩
    · intro _ x _
      exact False.elim (hW.false x)
    · ext x
      exact False.elim (hW.false x)
  · haveI : Nonempty W := not_isEmpty_iff.mp hW
    obtain ⟨w, hw_surj⟩ := exists_surjective_nat W
    let A : ℕ → Set W := fun n => (w '' {k : ℕ | k ≤ n}) \ F n
    let U : ℕ → Set W := fun n => (A n)ᶜ
    have hA_finite : ∀ n : ℕ, (A n).Finite := by
      intro n
      have h_le : ({k : ℕ | k ≤ n} : Set ℕ).Finite := Set.finite_le_nat n
      have h_img : (w '' {k : ℕ | k ≤ n}).Finite := h_le.image w
      exact h_img.subset (fun _ hx => hx.1)
    have hA_closed : ∀ n : ℕ, IsClosed (A n) := by
      intro n
      exact (hA_finite n).isClosed
    have hU_open : ∀ n : ℕ, IsOpen (U n) := by
      intro n
      exact (hA_closed n).isOpen_compl
    have hF_sub_U : ∀ n : ℕ, F n ⊆ U n := by
      intro n x hxF hxA
      exact hxA.2 hxF
    have hU_inter : (⋂ n : ℕ, U n) = ∅ := by
      ext x
      constructor
      · intro hxU
        obtain ⟨k, hwk⟩ := hw_surj x
        have hx_not_mem : ∃ m : ℕ, x ∉ F m := by
          by_contra h_none
          have h_all : ∀ m : ℕ, x ∈ F m := fun m =>
            Classical.not_not.mp (fun hm => h_none ⟨m, hm⟩)
          have hx_in : x ∈ ⋂ m : ℕ, F m := Set.mem_iInter.mpr h_all
          rw [hF_inter] at hx_in
          exact hx_in
        obtain ⟨m, hxm⟩ := hx_not_mem
        let N : ℕ := max k m
        have hxmN : x ∉ F N := by
          intro hxN
          exact hxm (hF_anti (le_max_right k m) hxN)
        have hx_in_img : x ∈ w '' {j : ℕ | j ≤ N} := by
          exact ⟨k, le_max_left k m, hwk⟩
        have hx_in_A : x ∈ A N := ⟨hx_in_img, hxmN⟩
        have hx_in_UN : x ∈ U N := Set.mem_iInter.mp hxU N
        exact hx_in_UN hx_in_A
      · intro hx
        exact False.elim hx
    exact ⟨U, hU_open, hF_sub_U, hU_inter⟩

end dowker_space
