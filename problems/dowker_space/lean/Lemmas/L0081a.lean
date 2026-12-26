import dowker_space.Defs
import dowker_space.Statements.L0081a
import dowker_space.Lemmas.L0053a

namespace dowker_space

universe u

theorem L0081a : L0081a.Stmt.{u} := by
  classical
  intro X _ _ _
  rw [L0053a.{u} X]
  intro F hF_closed hF_anti hF_empty
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ x => (hEmpty.false x).elim, ?_⟩
    ext x
    exact (hEmpty.false x).elim
  · obtain ⟨p, hp⟩ := exists_surjective_nat X
    let K : ℕ → Set X := fun n =>
      ⋃ k ∈ (Finset.range (n + 1)).filter (fun k => p k ∉ F n), ({p k} : Set X)
    have hK_closed : ∀ n, IsClosed (K n) := fun n =>
      isClosed_biUnion_finset fun k _ => isClosed_singleton
    have hFK_disj : ∀ n, Disjoint (F n) (K n) := by
      intro n
      rw [Set.disjoint_left]
      intro x hxF hxK
      simp only [K, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        Set.mem_singleton_iff] at hxK
      obtain ⟨k, ⟨_, hpk⟩, rfl⟩ := hxK
      exact hpk hxF
    have hsep : ∀ n, ∃ G H : Set X,
        IsOpen G ∧ IsOpen H ∧ F n ⊆ G ∧ K n ⊆ H ∧ Disjoint G H :=
      fun n => normal_separation (hF_closed n) (hK_closed n) (hFK_disj n)
    choose G H hG_open hH_open hFG hKH hGH using hsep
    refine ⟨G, hG_open, hFG, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, rfl⟩ := hp x
    have hx_not_all : ¬ ∀ m, p k ∈ F m := by
      intro hall
      have : p k ∈ ⋂ m, F m := Set.mem_iInter.mpr hall
      rw [hF_empty] at this
      exact this
    push_neg at hx_not_all
    obtain ⟨m, hm⟩ := hx_not_all
    let n := max k m
    refine ⟨n, ?_⟩
    have hpk_not_Fn : p k ∉ F n := fun h => hm (hF_anti (le_max_right k m) h)
    have hpk_Kn : p k ∈ K n := by
      simp only [K, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        Set.mem_singleton_iff]
      exact ⟨k, ⟨Nat.lt_succ_of_le (le_max_left k m), hpk_not_Fn⟩, rfl⟩
    have hpk_Hn : p k ∈ H n := hKH n hpk_Kn
    have hcl : closure (G n) ⊆ (H n)ᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr (hGH n))
        (hH_open n).isClosed_compl
    exact fun hmem => hcl hmem hpk_Hn

end dowker_space
