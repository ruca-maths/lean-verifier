import dowker_space.Statements.L0001
import Mathlib.Data.Finset.Max

namespace dowker_space

universe u

theorem L0001 : L0001_stmt.{u} := by
  intro X _ _
  have h12 :
      CountablyParacompactSpace X →
        ∀ F : ℕ → Set X,
          (∀ n, IsClosed (F n)) →
          Antitone F →
          (⋂ n, F n) = ∅ →
          ∃ U : ℕ → Set X,
            (∀ n, IsOpen (U n)) ∧
            (∀ n, F n ⊆ U n) ∧
            (⋂ n, U n) = ∅ := by
    intro hcp F hF_closed hF_anti hF_empty
    let O : ℕ → Set X := fun n => (F n)ᶜ
    have hO_open : ∀ n, IsOpen (O n) := fun n => (hF_closed n).isOpen_compl
    have hO_cover : (⋃ n, O n) = Set.univ := by
      change (⋃ n, (F n)ᶜ) = Set.univ
      rw [← Set.compl_iInter, hF_empty, Set.compl_empty]
    rcases hcp O hO_open hO_cover with ⟨β, W, hW_open, hW_cover, hW_lf, hW_ref⟩
    let k : β → ℕ := fun b => Classical.choose (hW_ref b)
    have hk : ∀ b, W b ⊆ (F (k b))ᶜ := fun b => Classical.choose_spec (hW_ref b)
    let U : ℕ → Set X := fun n => ⋃ (b : β) (_ : (W b ∩ F n).Nonempty), W b
    refine ⟨U, ?_, ?_, ?_⟩
    · intro n
      exact isOpen_iUnion fun b => isOpen_iUnion fun _ => hW_open b
    · intro n x hx
      have hx_cov : x ∈ ⋃ b, W b := by rw [hW_cover]; trivial
      rcases Set.mem_iUnion.mp hx_cov with ⟨b, hxb⟩
      exact Set.mem_iUnion₂.mpr ⟨b, ⟨x, hxb, hx⟩, hxb⟩
    · apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      rcases hW_lf x with ⟨t, ht_nhds, hfin⟩
      have hxt : x ∈ t := mem_of_mem_nhds ht_nhds
      let J : Finset β := hfin.toFinset
      let N : ℕ := J.sup k
      have hxN : x ∈ U N := Set.mem_iInter.mp hx N
      rcases Set.mem_iUnion₂.mp hxN with ⟨b, ⟨y, hyW, hyF⟩, hxb⟩
      have hbJ : b ∈ J := hfin.mem_toFinset.mpr ⟨x, hxb, hxt⟩
      have hkb_le : k b ≤ N := Finset.le_sup (f := k) hbJ
      have hyFk : y ∈ F (k b) := hF_anti hkb_le hyF
      exact (hk b hyW) hyFk
  have h23 :
      (∀ F : ℕ → Set X,
          (∀ n, IsClosed (F n)) →
          Antitone F →
          (⋂ n, F n) = ∅ →
          ∃ U : ℕ → Set X,
            (∀ n, IsOpen (U n)) ∧
            (∀ n, F n ⊆ U n) ∧
            (⋂ n, U n) = ∅) →
        ∀ F : ℕ → Set X,
          (∀ n, IsClosed (F n)) →
          Antitone F →
          (⋂ n, F n) = ∅ →
          ∃ V : ℕ → Set X,
            (∀ n, IsOpen (V n)) ∧
            Antitone V ∧
            (∀ n, F n ⊆ V n) ∧
            (⋂ n, closure (V n)) = ∅ := by
    intro h2 F hF_closed hF_anti hF_empty
    rcases h2 F hF_closed hF_anti hF_empty with ⟨U, hU_open, hFU, hU_empty⟩
    have hsep : ∀ n, ∃ W Z : Set X,
        IsOpen W ∧ IsOpen Z ∧ F n ⊆ W ∧ (U n)ᶜ ⊆ Z ∧ Disjoint W Z := fun n =>
      normal_separation (hF_closed n) (hU_open n).isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr (hFU n))
    choose W Z hW_open hZ_open hFW hUZ hWZ using hsep
    have hW_cl : ∀ n, closure (W n) ⊆ U n := by
      intro n
      have h1 : closure (W n) ⊆ (Z n)ᶜ :=
        closure_minimal (hWZ n).subset_compl_right (hZ_open n).isClosed_compl
      have h2 : (Z n)ᶜ ⊆ U n := fun x hx => by
        by_contra hxu
        exact hx (hUZ n hxu)
      exact Set.Subset.trans h1 h2
    let V : ℕ → Set X := fun n => Nat.rec (W 0) (fun k vk => vk ∩ W (k + 1)) n
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => exact hW_open 0
      | succ k ih => exact ih.inter (hW_open (k + 1))
    · exact antitone_nat_of_succ_le fun _ => Set.inter_subset_left
    · intro n
      induction n with
      | zero => exact hFW 0
      | succ k ih =>
        exact Set.subset_inter (Set.Subset.trans (hF_anti (Nat.le_succ k)) ih) (hFW (k + 1))
    · apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      have hVW : ∀ n, V n ⊆ W n := by
        intro n
        cases n with
        | zero => exact Set.Subset.rfl
        | succ k => exact Set.inter_subset_right
      have hxU : x ∈ ⋂ n, U n :=
        Set.mem_iInter.mpr fun n => hW_cl n (closure_mono (hVW n) (Set.mem_iInter.mp hx n))
      rw [hU_empty] at hxU
      exact hxU
  have h31 :
      (∀ F : ℕ → Set X,
          (∀ n, IsClosed (F n)) →
          Antitone F →
          (⋂ n, F n) = ∅ →
          ∃ V : ℕ → Set X,
            (∀ n, IsOpen (V n)) ∧
            Antitone V ∧
            (∀ n, F n ⊆ V n) ∧
            (⋂ n, closure (V n)) = ∅) →
        CountablyParacompactSpace X := by
    intro h3 O hO_open hO_cover
    classical
    let F : ℕ → Set X := fun n => ⋂ k ≤ n, (O k)ᶜ
    have hF_closed : ∀ n, IsClosed (F n) := fun n =>
      isClosed_biInter fun k _ => (hO_open k).isClosed_compl
    have hF_anti : Antitone F := fun _ _ hmn _ hx =>
      Set.mem_iInter₂.mpr fun k hk => Set.mem_iInter₂.mp hx k (le_trans hk hmn)
    have hF_empty : (⋂ n, F n) = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      have hx_cov : x ∈ ⋃ n, O n := by rw [hO_cover]; trivial
      rcases Set.mem_iUnion.mp hx_cov with ⟨n, hxn⟩
      have hxFn : x ∈ F n := Set.mem_iInter.mp hx n
      exact (Set.mem_iInter₂.mp hxFn n (le_refl n)) hxn
    rcases h3 F hF_closed hF_anti hF_empty with ⟨V, hV_open, hV_anti, hFV, hV_empty⟩
    let H : ℕ → Set X := fun n =>
      match n with
      | 0 => O 0
      | k + 1 => O (k + 1) ∩ V k
    have hH_open : ∀ n, IsOpen (H n) := by
      intro n
      cases n with
      | zero => exact hO_open 0
      | succ k => exact (hO_open (k + 1)).inter (hV_open k)
    have hH_sub : ∀ n, H n ⊆ O n := by
      intro n
      cases n with
      | zero => exact Set.Subset.rfl
      | succ k => exact Set.inter_subset_left
    have hH_cover : ∀ x : X, ∃ n : ℕ, x ∈ H n := by
      intro x
      have hx_ex : ∃ n : ℕ, x ∈ O n := by
        have hx_cov : x ∈ ⋃ n, O n := by rw [hO_cover]; trivial
        exact Set.mem_iUnion.mp hx_cov
      let m : ℕ := Nat.find hx_ex
      have hxm : x ∈ O m := Nat.find_spec hx_ex
      have hxmin : ∀ k < m, x ∉ O k := fun k hk => Nat.find_min hx_ex hk
      cases hm : m with
      | zero =>
        refine ⟨0, ?_⟩
        simpa [H, hm] using hxm
      | succ k =>
        refine ⟨k + 1, ?_⟩
        have hxk_O : x ∈ O (k + 1) := by simpa [hm] using hxm
        have hxk_F : x ∈ F k :=
          Set.mem_iInter₂.mpr fun j hj =>
            hxmin j (by omega)
        exact ⟨hxk_O, hFV k hxk_F⟩
    have hH_lf : LocallyFinite H := by
      intro x
      have hx_not_inter : x ∉ ⋂ n, closure (V n) := by
        rw [hV_empty]; exact Set.not_mem_empty x
      have hx_ex : ∃ N : ℕ, x ∉ closure (V N) := by
        by_contra h
        push_neg at h
        exact hx_not_inter (Set.mem_iInter.mpr h)
      rcases hx_ex with ⟨N, hN⟩
      let t : Set X := (closure (V N))ᶜ
      refine ⟨t, isClosed_closure.isOpen_compl.mem_nhds hN, ?_⟩
      apply (Finset.range (N + 1)).finite_toSet.subset
      intro n hn
      change (H n ∩ t).Nonempty at hn
      change n ∈ Finset.range (N + 1)
      rw [Finset.mem_range]
      by_contra hge
      push_neg at hge
      have hpos : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rcases hpos with ⟨k, rfl⟩
      have hNk : N ≤ k := by omega
      rcases hn with ⟨y, hyH, hyt⟩
      have hyVk : y ∈ V k := hyH.2
      have hyVN : y ∈ V N := hV_anti hNk hyVk
      exact hyt (subset_closure hyVN)
    refine ⟨ULift.{u} ℕ, fun b => H b.down, ?_, ?_, ?_, ?_⟩
    · intro b
      exact hH_open b.down
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      rcases hH_cover x with ⟨n, hxn⟩
      exact Set.mem_iUnion.mpr ⟨ULift.up n, hxn⟩
    · intro x
      rcases hH_lf x with ⟨t, ht_nhds, hfin⟩
      refine ⟨t, ht_nhds, ?_⟩
      have hpre : {b : ULift.{u} ℕ | (H b.down ∩ t).Nonempty} =
          ULift.down ⁻¹' {i : ℕ | (H i ∩ t).Nonempty} := rfl
      rw [hpre]
      exact hfin.preimage (Function.Injective.injOn ULift.down_injective)
    · intro b
      exact ⟨b.down, hH_sub b.down⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

end dowker_space
