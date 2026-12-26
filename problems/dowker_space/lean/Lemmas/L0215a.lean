import dowker_space.Statements.L0215a

namespace dowker_space
universe u

theorem L0215a : L0215a.Stmt.{u} := by
  intro X _ ι C K hC hlf
  have hcover : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ {i : ι | (K i ∩ U).Nonempty}.Finite := by
    intro x
    obtain ⟨t, ht_nhds, ht_fin⟩ := hlf x
    obtain ⟨U, hUt, hU_open, hxU⟩ := mem_nhds_iff.mp ht_nhds
    exact ⟨U, hU_open, hxU, ht_fin.subset (fun i ⟨y, hyK, hyU⟩ => ⟨y, hyK, hUt hyU⟩)⟩
  let U : X → Set X := fun x => Classical.choose (hcover x)
  have hU : ∀ x : X, IsOpen (U x) ∧ x ∈ U x ∧ {i : ι | (K i ∩ U x).Nonempty}.Finite :=
    fun x => Classical.choose_spec (hcover x)
  have hCsub : C ⊆ ⋃ x : X, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, (hU x).2.1⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover U (fun x => (hU x).1) hCsub
  have hsub : {i : ι | (C ∩ K i).Nonempty} ⊆ ⋃ x ∈ F, {i : ι | (K i ∩ U x).Nonempty} := by
    intro i ⟨y, hyC, hyK⟩
    have hyU : y ∈ ⋃ x ∈ F, U x := hF hyC
    obtain ⟨x, hxF, hyUx⟩ := Set.mem_iUnion₂.mp hyU
    exact Set.mem_iUnion₂.mpr ⟨x, hxF, ⟨y, hyK, hyUx⟩⟩
  exact (F.finite_toSet.biUnion (fun x _ => (hU x).2.2)).subset hsub

end dowker_space
