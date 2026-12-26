import dowker_space.Statements.L0164e

namespace dowker_space
universe u

theorem L0164e : L0164e.Stmt.{u} := by
  intro X _ _ V hV_open hV_cover
  have hsub : ∃ s : Finset ℕ, Set.univ ⊆ ⋃ n ∈ s, V n :=
    isCompact_univ.elim_finite_subcover V hV_open (by rw [hV_cover])
  rcases hsub with ⟨s, hs⟩
  haveI : Finite (ULift.{u} { n : ℕ // n ∈ s }) :=
    Finite.of_injective ULift.down ULift.down_injective
  refine ⟨ULift.{u} { n : ℕ // n ∈ s }, fun b => V b.down.1, ?_, ?_, ?_, ?_⟩
  · intro b
    exact hV_open b.down.1
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ n ∈ s, V n := hs (Set.mem_univ x)
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨hns, hxn⟩
    exact ⟨⟨⟨n, hns⟩⟩, hxn⟩
  · intro x
    exact ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  · intro b
    exact ⟨b.down.1, Set.Subset.rfl⟩

end dowker_space
