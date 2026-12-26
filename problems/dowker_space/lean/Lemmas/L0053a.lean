import dowker_space.Defs
import dowker_space.Statements.L0053a

namespace dowker_space

universe u

theorem L0053a.proof : L0053a.Stmt.{u} := by
  intro X _
  constructor
  · intro hcp F hF_closed hF_anti hF_empty
    have hcov : (⋃ n : ℕ, (F n)ᶜ) = Set.univ := by
      rw [← Set.compl_iInter, hF_empty, Set.compl_empty]
    obtain ⟨β, W, hW_open, hW_cov, hW_lf, hW_ref⟩ :=
      hcp (fun n => (F n)ᶜ) (fun n => (hF_closed n).isOpen_compl) hcov
    refine ⟨fun n => ⋃ (b : β) (_ : (W b ∩ F n).Nonempty), W b, ?_, ?_, ?_⟩
    · intro n
      exact isOpen_biUnion fun b _ => hW_open b
    · intro n x hx
      have hx_cov : x ∈ ⋃ b, W b := hW_cov.symm ▸ Set.mem_univ x
      obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hx_cov
      exact Set.mem_iUnion₂.mpr ⟨b, ⟨x, hxb, hx⟩, hxb⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨t, ht_nhds, ht_fin⟩ := hW_lf x
      obtain ⟨O, hOt, hO_open, hxO⟩ := mem_nhds_iff.mp ht_nhds
      choose k hk using hW_ref
      let s : Finset β := ht_fin.toFinset
      let N : ℕ := s.sup k
      refine ⟨N, ?_⟩
      rw [mem_closure_iff]
      push_neg
      refine ⟨O, hO_open, hxO, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hyO ⟨b, ⟨z, hzW, hzFN⟩, hyW⟩
      have hb_mem : b ∈ s := ht_fin.mem_toFinset.mpr ⟨y, hyW, hOt hyO⟩
      have hkb_le : k b ≤ N := Finset.le_sup hb_mem
      have hzFk : z ∈ F (k b) := hF_anti hkb_le hzFN
      exact hk b hzW hzFk
  · intro hish V hV_open hV_cov
    let F : ℕ → Set X := fun n => (⋃ i ∈ Finset.range (n + 1), V i)ᶜ
    have hF_closed : ∀ n, IsClosed (F n) := fun n =>
      (isOpen_biUnion fun i _ => hV_open i).isClosed_compl
    have hF_anti : Antitone F := by
      intro m n hmn x hx hmem
      apply hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hmem
      have hi' : i ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hmn 1))
      exact Set.mem_iUnion₂.mpr ⟨i, hi', hxi⟩
    have hF_empty : (⋂ n, F n) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      have hx : x ∈ ⋃ n, V n := hV_cov.symm ▸ Set.mem_univ x
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
      refine ⟨n, fun hmem => hmem ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hxn⟩
    obtain ⟨U, hU_open, hFU, hU_empty⟩ := hish F hF_closed hF_anti hF_empty
    let U' : ℕ → Set X := fun n => ⋂ i ∈ Finset.range (n + 1), U i
    have hU'_open : ∀ n, IsOpen (U' n) := fun n =>
      isOpen_biInter_finset fun i _ => hU_open i
    have hFU' : ∀ n, F n ⊆ U' n := by
      intro n x hx
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact hFU i (hF_anti hin hx)
    let W0 : ℕ → Set X := fun n =>
      match n with
      | 0 => V 0
      | m + 1 => V (m + 1) ∩ U' m
    refine ⟨ULift.{u} ℕ, fun b => W0 b.down, ?_, ?_, ?_, ?_⟩
    · intro b
      cases h : b.down with
      | zero => exact hV_open 0
      | succ m => exact (hV_open (m + 1)).inter (hU'_open m)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx_ex : ∃ n, x ∈ V n := Set.mem_iUnion.mp (hV_cov.symm ▸ Set.mem_univ x)
      classical
      let n := Nat.find hx_ex
      have hxn : x ∈ V n := Nat.find_spec hx_ex
      refine ⟨ULift.up n, ?_⟩
      cases hn : n with
      | zero =>
        rw [hn] at hxn
        exact hxn
      | succ m =>
        rw [hn] at hxn
        refine ⟨hxn, hFU' m ?_⟩
        intro hmem
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hmem
        have him : i < n := by
          rw [hn]
          exact Finset.mem_range.mp hi
        exact Nat.find_min hx_ex him hxi
    · intro x
      have hx_not : ∃ m, x ∉ closure (U m) := by
        by_contra h
        push_neg at h
        have : x ∈ ⋂ m, closure (U m) := Set.mem_iInter.mpr h
        rw [hU_empty] at this
        exact this
      obtain ⟨m, hxm⟩ := hx_not
      refine ⟨(closure (U m))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxm, ?_⟩
      have hsub : {b : ULift.{u} ℕ | (W0 b.down ∩ (closure (U m))ᶜ).Nonempty} ⊆
          ULift.up '' (Finset.range (m + 1) : Set ℕ) := by
        rintro ⟨n⟩ ⟨y, hyW, hyC⟩
        refine ⟨n, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        push_neg at hge
        cases n with
        | zero => omega
        | succ k =>
          have hmk : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_succ_le hge)
          have hyUm : y ∈ U m :=
            Set.mem_iInter₂.mp hyW.2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
          exact hyC (subset_closure hyUm)
      exact ((Finset.finite_toSet (Finset.range (m + 1))).image ULift.up).subset hsub
    · intro b
      refine ⟨b.down, ?_⟩
      cases b.down with
      | zero => exact Set.Subset.rfl
      | succ m => exact Set.inter_subset_left

end dowker_space
