import dowker_space.Statements.L0036
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002

namespace dowker_space

universe u

private lemma closed_subspace_sep {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {K : Set X} (hK_closed : IsClosed K) (hK_cp : CountablyParacompactSpace K)
    {F : ℕ → Set X}
    (hF_closed : ∀ n, IsClosed (F n))
    (hF_anti : Antitone F)
    (hF_inter : (⋂ n, F n) = ∅) :
    ∃ B : ℕ → Set X,
      (∀ n, IsClosed (B n)) ∧
      (∀ n, B n ⊆ K) ∧
      (∀ n, Disjoint (B n) (F n)) ∧
      (⋃ n, B n) = K := by
  haveI : NormalSpace K := (L0002.{u} X K hK_closed).2.1 ‹NormalSpace X›
  have hG_closed : ∀ n, IsClosed (((↑) : K → X) ⁻¹' F n) :=
    fun n => (hF_closed n).preimage continuous_subtype_val
  have hG_anti : Antitone (fun n => ((↑) : K → X) ⁻¹' F n) :=
    fun _ _ hab => Set.preimage_mono (hF_anti hab)
  have hG_inter : (⋂ n, ((↑) : K → X) ⁻¹' F n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    have : x.1 ∈ ⋂ n, F n := Set.mem_iInter.mpr hx
    rw [hF_inter] at this
    exact this
  obtain ⟨W, hW_open, hFW, hW_inter⟩ :=
    (L0001.{u} K).1.mp hK_cp (fun n => ((↑) : K → X) ⁻¹' F n) hG_closed hG_anti hG_inter
  refine ⟨fun n => ((↑) : K → X) '' (W n)ᶜ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hK_closed.isClosedMap_subtype_val _ (hW_open n).isClosed_compl
  · intro n
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro n
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hxW, rfl⟩ hxF
    exact hxW (hFW n hxF)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨_, y, _, rfl⟩
      exact y.2
    · intro hxK
      by_contra h
      push_neg at h
      have : (⟨x, hxK⟩ : K) ∈ ⋂ n, W n := by
        refine Set.mem_iInter.mpr fun n => ?_
        by_contra hxW
        exact h n ⟨x, hxK⟩ hxW rfl
      rw [hW_inter] at this
      exact this

theorem L0036 : L0036.Stmt.{u} := by
  constructor
  · intro X _ _ K hK_closed hK_univ hK_cp
    refine (L0001.{u} X).1.mpr fun F hF_closed hF_anti hF_inter => ?_
    choose B hB_closed _ hB_disj hB_union using
      fun m => closed_subspace_sep (hK_closed m) (hK_cp m) hF_closed hF_anti hF_inter
    let C : ℕ → Set X := fun n =>
      ⋃ (m : Fin (n + 1)), ⋃ (j : Fin (n + 1)), B m.val j.val
    refine ⟨fun n => (C n)ᶜ, ?_, ?_, ?_⟩
    · intro n
      refine (isClosed_iUnion_of_finite fun (m : Fin (n + 1)) =>
        isClosed_iUnion_of_finite fun (j : Fin (n + 1)) => hB_closed m.val j.val).isOpen_compl
    · intro n x hxF hxC
      simp only [C, Set.mem_iUnion] at hxC
      obtain ⟨m, j, hxB⟩ := hxC
      have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      exact Set.disjoint_left.mp (hB_disj m.val j.val) hxB (hF_anti hjn hxF)
    · ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro hxU
      have hx_univ : x ∈ ⋃ m, K m := hK_univ.symm ▸ Set.mem_univ x
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx_univ
      have hx_km : x ∈ ⋃ j, B m j := (hB_union m).symm ▸ hxm
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx_km
      let n := max m j
      have hm_lt : m < n + 1 := Nat.lt_succ_of_le (le_max_left m j)
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le (le_max_right m j)
      have hxC : x ∈ C n := by
        simp only [C, Set.mem_iUnion]
        exact ⟨⟨m, hm_lt⟩, ⟨j, hj_lt⟩, hxj⟩
      exact hxU n hxC
  · intro X _ _ ι K hK_closed hK_univ hK_lf hK_cp
    refine (L0001.{u} X).1.mpr fun F hF_closed hF_anti hF_inter => ?_
    choose B hB_closed hB_sub hB_disj hB_union using
      fun i => closed_subspace_sep (hK_closed i) (hK_cp i) hF_closed hF_anti hF_inter
    let C : ℕ → Set X := fun n => ⋃ i, B i n
    refine ⟨fun n => (C n)ᶜ, ?_, ?_, ?_⟩
    · intro n
      exact ((hK_lf.subset (fun i => hB_sub i n)).isClosed_iUnion
        (fun i => hB_closed i n)).isOpen_compl
    · intro n x hxF hxC
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxC
      exact Set.disjoint_left.mp (hB_disj i n) hxi hxF
    · ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro hxU
      have hx_univ : x ∈ ⋃ i, K i := hK_univ.symm ▸ Set.mem_univ x
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
      have hx_ki : x ∈ ⋃ n, B i n := (hB_union i).symm ▸ hxi
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_ki
      exact hxU n (Set.mem_iUnion.mpr ⟨i, hxn⟩)

end dowker_space
