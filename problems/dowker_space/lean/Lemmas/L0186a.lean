import dowker_space.Statements.L0186a

namespace dowker_space
universe u

theorem L0186a : L0186a.Stmt.{u} := by
  intro X _ F hF hLind ι U hU_open hF_cov
  let V : Option ι → Set X := fun
    | none => Fᶜ
    | some i => U i
  have hV_open : ∀ o, IsOpen (V o) := by
    intro o
    cases o with
    | none => exact hF.isOpen_compl
    | some i => exact hU_open i
  have hV_cov : (⋃ o, V o) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ F
    · rcases Set.mem_iUnion.mp (hF_cov hx) with ⟨i, hi⟩
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  rcases hLind (Option ι) V hV_open hV_cov with ⟨J, hJ_cnt, hJ_cov⟩
  let J' : Set ι := {i | some i ∈ J}
  have hJ'_cnt : J'.Countable := hJ_cnt.preimage (fun _ _ h => Option.some.inj h)
  refine ⟨J', hJ'_cnt, ?_⟩
  intro x hxF
  have hx : x ∈ ⋃ o ∈ J, V o := by
    rw [hJ_cov]
    trivial
  rcases Set.mem_iUnion₂.mp hx with ⟨o, hoJ, hxo⟩
  cases o with
  | none => exact False.elim (hxo hxF)
  | some i => exact Set.mem_iUnion₂.mpr ⟨i, hoJ, hxo⟩

end dowker_space
