import dowker_space.Statements.L0153a

namespace dowker_space
universe u

theorem L0153a : L0153a.Stmt.{u} := by
  intro X _ ι K hcov hK F hF hcnt
  have hsub : F ⊆ ⋃ i ∈ {i : ι | (F ∩ K i).Nonempty}, K i := by
    intro x hx
    have hx' : x ∈ ⋃ i, K i := by
      rw [hcov]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx' with ⟨i, hxi⟩
    exact Set.mem_biUnion (show i ∈ {i : ι | (F ∩ K i).Nonempty} from ⟨x, hx, hxi⟩) hxi
  exact hF ((hcnt.biUnion (fun i _ => hK i)).mono hsub)

end dowker_space
