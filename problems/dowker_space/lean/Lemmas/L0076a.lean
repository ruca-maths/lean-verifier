import dowker_space.Defs
import dowker_space.Statements.L0076a

namespace dowker_space

universe u

theorem L0076a : L0076a.Stmt.{u} := by
  intro X _ _ hP
  have hclosed : ∀ A : Set X, A.Countable → IsClosed A := by
    intro A hA
    rw [← isOpen_compl_iff]
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨f, rfl⟩ := hA.exists_eq_range hne
      have heq : (Set.range f)ᶜ = ⋂ n : ℕ, ({f n} : Set X)ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iInter, Set.mem_singleton_iff]
        constructor
        · intro hx n hxeq
          exact hx ⟨n, hxeq.symm⟩
        · rintro h ⟨n, rfl⟩
          exact h n rfl
      rw [heq]
      exact hP (fun n => ({f n} : Set X)ᶜ) (fun n => isClosed_singleton.isOpen_compl)
  refine ⟨hclosed, fun hloc => ?_⟩
  have hsing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    obtain ⟨U, hU_open, hxU, hU_cnt⟩ := hloc x
    have heq : ({x} : Set X) = U ∩ (U \ {x})ᶜ := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
      constructor
      · rintro rfl
        exact ⟨hxU, fun h => h.2 rfl⟩
      · rintro ⟨hyU, h⟩
        by_contra hne
        exact h ⟨hyU, hne⟩
    rw [heq]
    exact hU_open.inter (hclosed (U \ {x}) (hU_cnt.mono Set.diff_subset)).isOpen_compl
  exact ⟨eq_bot_iff.mpr fun s _ => by
    rw [← Set.biUnion_of_singleton s]
    exact isOpen_biUnion fun x _ => hsing x⟩

end dowker_space
