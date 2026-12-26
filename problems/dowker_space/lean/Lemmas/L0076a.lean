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
    · haveI : Countable A := hA.to_subtype
      haveI : Nonempty A := hne.to_subtype
      obtain ⟨f, hf⟩ := exists_surjective_nat A
      have heq : Aᶜ = ⋂ n : ℕ, ({(f n : X)} : Set X)ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_singleton_iff]
        constructor
        · intro hx n hxeq
          exact hx (hxeq ▸ (f n).2)
        · intro h hxA
          obtain ⟨n, hn⟩ := hf ⟨x, hxA⟩
          exact h n (congrArg Subtype.val hn).symm
      rw [heq]
      exact hP (fun n => ({(f n : X)} : Set X)ᶜ) (fun n => isClosed_singleton.isOpen_compl)
  refine ⟨hclosed, fun hloc => ?_⟩
  rw [discreteTopology_iff_isOpen_singleton]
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

end dowker_space
