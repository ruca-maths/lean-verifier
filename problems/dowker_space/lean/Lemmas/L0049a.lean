import Mathlib.Topology.Order
import dowker_space.Defs
import dowker_space.Statements.L0049a

namespace dowker_space

universe u

theorem L0049a : L0049a.Stmt.{u} := by
  intro X _ _ hω1 ι A hne hlf
  choose x hx using hne
  let D : Set X := Set.range x
  have hloc : ∀ y : X, ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ∩ D ⊆ {y} ∧
      {i : ι | x i ∈ W}.Finite := by
    intro y
    obtain ⟨t, ht_nhds, ht_fin⟩ := hlf y
    obtain ⟨V, hVt, hV_open, hyV⟩ := mem_nhds_iff.mp ht_nhds
    have hJ : {i : ι | x i ∈ V}.Finite :=
      ht_fin.subset fun i hi => ⟨x i, hx i, hVt hi⟩
    have hVD : (V ∩ D).Finite := by
      refine (hJ.image x).subset ?_
      rintro z ⟨hzV, i, rfl⟩
      exact ⟨i, hzV, rfl⟩
    have hH_closed : IsClosed ((V ∩ D) \ {y}) :=
      (hVD.diff {y}).isClosed
    refine ⟨V \ ((V ∩ D) \ {y}), hV_open.sdiff hH_closed, ?_, ?_, ?_⟩
    · exact ⟨hyV, fun h => h.2 rfl⟩
    · rintro z ⟨⟨hzV, hzH⟩, hzD⟩
      by_contra hzy
      exact hzH ⟨⟨hzV, hzD⟩, hzy⟩
    · exact hJ.subset fun i hi => hi.1
  have hD_closed : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨W, hW_open, hyW, hWD, _⟩ := hloc y
    refine ⟨W, ?_, hW_open, hyW⟩
    intro z hzW hzD
    exact hy (Set.mem_singleton_iff.mp (hWD ⟨hzW, hzD⟩) ▸ hzD)
  have hD_disc : DiscreteTopology D := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro d
    obtain ⟨W, hW_open, hdW, hWD, _⟩ := hloc d.val
    refine isOpen_induced_iff.mpr ⟨W, hW_open, ?_⟩
    ext z
    constructor
    · intro hz
      exact Subtype.ext (Set.mem_singleton_iff.mp (hWD ⟨hz, z.property⟩))
    · rintro rfl
      exact hdW
  haveI : Countable D := (hω1 D hD_closed hD_disc).to_subtype
  rw [← Set.countable_univ_iff]
  have hcov : (Set.univ : Set ι) = ⋃ d : D, {i : ι | x i = d.val} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨⟨x i, ⟨i, rfl⟩⟩, rfl⟩
  rw [hcov]
  refine Set.countable_iUnion fun d => ?_
  obtain ⟨W, _, hdW, _, hW_fin⟩ := hloc d.val
  exact (hW_fin.subset fun i (hi : x i = d.val) => by
    show x i ∈ W
    rw [hi]
    exact hdW).countable

end dowker_space
