import dowker_space.Defs
import dowker_space.Statements.L0271
import dowker_space.Statements.L0272
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0267
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Homeomorph

set_option autoImplicit false

universe u

namespace dowker_space

private lemma countable_Iio_of_lt_aleph_one_ord (lam : Ordinal.{u})
    (hlam : lam < (Cardinal.aleph.{u} 1).ord) :
    (Set.Iio lam).Countable := by
  have hcard : lam.card ≤ Cardinal.aleph0 := by
    have hlt : lam.card < Cardinal.aleph.{u} 1 := by
      rwa [Cardinal.lt_ord] at hlam
    have h1 : Cardinal.aleph.{u} 1 = Order.succ (Cardinal.aleph0.{u}) := by
      rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ, Order.succ_eq_add_one, zero_add]
    rw [h1] at hlt
    exact Order.lt_succ_iff.mp hlt
  refine Ordinal.inductionOn lam (fun α r _ => ?_) hcard
  intro hcard_type
  rw [Ordinal.card_type] at hcard_type
  have hcnt : Countable α := Cardinal.mk_le_aleph0_iff.mp hcard_type
  let f : α → Set.Iio (Ordinal.type r) := fun a =>
    ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a⟩
  have hf : Function.Surjective f := by
    rintro ⟨β, hβ⟩
    obtain ⟨a, ha⟩ := Ordinal.typein_surj r hβ
    exact ⟨a, Subtype.ext ha⟩
  have hsub : Countable (Set.Iio (Ordinal.type r)) :=
    Function.Surjective.countable hf
  exact Set.countable_coe_iff.mp hsub

private lemma not_countable_Iio_aleph_one_ord :
    ¬ (Set.Iio (Cardinal.aleph.{u} 1).ord).Countable := by
  intro hcnt
  have hle_al0 : Cardinal.aleph.{u} 1 ≤ Cardinal.aleph0.{u} := by
    have hcard_eq : (Cardinal.aleph.{u} 1).ord.card = Cardinal.aleph.{u} 1 :=
      Cardinal.card_ord (Cardinal.aleph.{u} 1)
    rw [← hcard_eq]
    have haux : ∀ o : Ordinal.{u}, (Set.Iio o).Countable → o.card ≤ Cardinal.aleph0.{u} := by
      intro o
      refine Ordinal.inductionOn o (fun α r _ ho => ?_)
      rw [Ordinal.card_type]
      let f : α → Set.Iio (Ordinal.type r) := fun a =>
        ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a⟩
      have hf : Function.Injective f := by
        intro a b hab
        have h : Ordinal.typein r a = Ordinal.typein r b := congrArg Subtype.val hab
        exact (Ordinal.typein_inj r).mp h
      haveI : Countable (Set.Iio (Ordinal.type r)) := Set.countable_coe_iff.mpr ho
      exact Cardinal.mk_le_aleph0_iff.mpr hf.countable
    exact haux _ hcnt
  have hlt : Cardinal.aleph0.{u} < Cardinal.aleph.{u} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle_al0 hlt

private lemma add_one_lt_aleph_one_ord (α : Ordinal.{u})
    (hα : α < (Cardinal.aleph.{u} 1).ord) :
    α + 1 < (Cardinal.aleph.{u} 1).ord := by
  rw [Cardinal.lt_ord] at hα ⊢
  have h1 : α.card ≤ Cardinal.aleph0.{u} := by
    have heq : Cardinal.aleph.{u} 1 = Order.succ (Cardinal.aleph0.{u}) := by
      rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ, Order.succ_eq_add_one, zero_add]
    rw [heq] at hα
    exact Order.lt_succ_iff.mp hα
  have h2 : (α + 1).card ≤ Cardinal.aleph0.{u} := by
    calc (α + 1).card
        = α.card + (1 : Ordinal.{u}).card := Ordinal.card_add α 1
      _ = α.card + 1 := by rw [Ordinal.card_one]
      _ ≤ Cardinal.aleph0.{u} + Cardinal.aleph0.{u} :=
          add_le_add h1 (le_of_lt (Cardinal.nat_lt_aleph0 1))
      _ = Cardinal.aleph0.{u} := Cardinal.aleph0_add_aleph0
  have hlt0 : Cardinal.aleph0.{u} < Cardinal.aleph.{u} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact lt_of_le_of_lt h2 hlt0

private lemma exists_bound_lt_aleph_one_ord (S : Set Ordinal.{u})
    (hS_sub : ∀ α ∈ S, α < (Cardinal.aleph.{u} 1).ord)
    (hS_cnt : S.Countable) :
    ∃ α0 : Ordinal.{u}, α0 < (Cardinal.aleph.{u} 1).ord ∧ ∀ α ∈ S, α < α0 := by
  let U : Set Ordinal.{u} := ⋃ α ∈ S, Set.Iio (α + 1)
  have hU_cnt : U.Countable :=
    hS_cnt.biUnion fun α hα =>
      countable_Iio_of_lt_aleph_one_ord (α + 1) (add_one_lt_aleph_one_ord α (hS_sub α hα))
  have hdiff : (Set.Iio (Cardinal.aleph.{u} 1).ord \ U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact not_countable_Iio_aleph_one_ord (hU_cnt.mono hemp)
  obtain ⟨α0, hα0_lt, hα0_notU⟩ := hdiff
  refine ⟨α0, hα0_lt, fun α hα => ?_⟩
  have hnotlt : ¬ (α0 < α + 1) := by
    intro hlt
    exact hα0_notU (Set.mem_biUnion hα hlt)
  have hle : α + 1 ≤ α0 := le_of_not_lt hnotlt
  have hlt_succ : α < α + 1 := by
    rw [← Order.succ_eq_add_one]
    exact Order.lt_succ α
  exact lt_of_lt_of_le hlt_succ hle

private lemma mk_eq_aleph_one_of_not_countable {Z : Type u}
    (hZ : Cardinal.mk Z = Cardinal.aleph.{u} 1) {S : Set Z} (hS : ¬ S.Countable) :
    Cardinal.mk (↥S) = Cardinal.aleph.{u} 1 := by
  have hle : Cardinal.mk (↥S) ≤ Cardinal.aleph.{u} 1 := by
    rw [← hZ]
    exact Cardinal.mk_le_of_injective Subtype.val_injective
  have hgt : Cardinal.aleph0.{u} < Cardinal.mk (↥S) := by
    by_contra h
    push_neg at h
    exact hS (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp h))
  have hge : Cardinal.aleph.{u} 1 ≤ Cardinal.mk (↥S) := by
    have h1 : Cardinal.aleph.{u} 1 = Order.succ Cardinal.aleph0.{u} := by
      rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ, Order.succ_eq_add_one, zero_add]
    rw [h1]
    exact Order.succ_le_of_lt hgt
  exact le_antisymm hle hge

private lemma normalSpace_of_isClosed {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {Y : Set X} (hY : IsClosed Y) : NormalSpace (↥Y) := by
  refine ⟨fun s t hs ht hst => ?_⟩
  rw [isClosed_induced_iff] at hs ht
  obtain ⟨S, hS, rfl⟩ := hs
  obtain ⟨T, hT, rfl⟩ := ht
  have hSY : IsClosed (S ∩ Y) := hS.inter hY
  have hTY : IsClosed (T ∩ Y) := hT.inter hY
  have hdisj : Disjoint (S ∩ Y) (T ∩ Y) := by
    rw [Set.disjoint_left]
    intro x hxS hxT
    exact Set.disjoint_left.mp hst (show (⟨x, hxS.2⟩ : ↥Y) ∈ Subtype.val ⁻¹' S from hxS.1)
      (show (⟨x, hxS.2⟩ : ↥Y) ∈ Subtype.val ⁻¹' T from hxT.1)
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ := normal_separation hSY hTY hdisj
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
    hUo.preimage continuous_subtype_val, hVo.preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · intro x hx
    exact hsU ⟨hx, x.2⟩
  · intro x hx
    exact htV ⟨hx, x.2⟩
  · rw [Set.disjoint_left]
    intro x hxU hxV
    exact Set.disjoint_left.mp hUV hxU hxV

private lemma cp_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [NormalSpace Y] (e : X ≃ₜ Y) (hY : CountablyParacompactSpace Y) :
    CountablyParacompactSpace X := by
  have hXiff := (L0001.{u} X).1
  have hYiff := (L0001.{u} Y).1
  refine hXiff.mpr fun F hF_cl hF_anti hF_emp => ?_
  have hG_cl : ∀ n : ℕ, IsClosed (e.symm ⁻¹' F n) :=
    fun n => (hF_cl n).preimage e.symm.continuous
  have hG_anti : Antitone (fun n : ℕ => e.symm ⁻¹' F n) :=
    fun _ _ hmn _ hy => hF_anti hmn hy
  have hG_emp : (⋂ n : ℕ, e.symm ⁻¹' F n) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
    have hy : e.symm y ∉ ⋂ n : ℕ, F n := by rw [hF_emp]; exact Set.not_mem_empty _
    simpa [Set.mem_iInter] using hy
  obtain ⟨V, hV_o, hGV, hV_emp⟩ := hYiff.mp hY (fun n => e.symm ⁻¹' F n) hG_cl hG_anti hG_emp
  refine ⟨fun n => e ⁻¹' V n, fun n => (hV_o n).preimage e.continuous, ?_, ?_⟩
  · intro n x hx
    exact hGV n (by simpa [e.symm_apply_apply] using hx)
  · ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
    have hx : e x ∉ ⋂ n : ℕ, V n := by rw [hV_emp]; exact Set.not_mem_empty _
    simpa [Set.mem_iInter] using hx

private lemma isDowkerSpace_of_isClosed_of_not_cp {X : Type u} [TopologicalSpace X]
    (hX : IsDowkerSpace X) {Y : Set X} (hY : IsClosed Y)
    (hncp : ¬ CountablyParacompactSpace (↥Y)) :
    IsDowkerSpace (↥Y) := by
  haveI : NormalSpace X := hX.1.toNormalSpace
  haveI : T1Space X := hX.1.toT1Space
  haveI : NormalSpace (↥Y) := normalSpace_of_isClosed hY
  haveI : T1Space (↥Y) := Subtype.t1Space
  exact ⟨inferInstance, hncp⟩

private lemma not_cp_of_witness {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {E : ℕ → Set X} (hE : L0271.IsDowkerWitnessSeq X E) :
    ¬ CountablyParacompactSpace X := by
  intro hcp
  have hiff := (L0001.{u} X).1
  obtain ⟨U, hUo, hEU, hUemp⟩ := hiff.mp hcp E hE.1 (antitone_nat_of_succ_le hE.2.1) hE.2.2.1
  obtain ⟨x, hx⟩ := hE.2.2.2 U hUo hEU
  rw [hUemp] at hx
  exact hx

private lemma witness_restrict_of_countable_cover {X : Type u} [TopologicalSpace X]
    [NormalSpace X] (E : ℕ → Set X) (hE : L0271.IsDowkerWitnessSeq X E)
    (M0 : Set X) (hM0 : IsClosed M0)
    (M' : ℕ → Set X) (hM'_cl : ∀ m : ℕ, IsClosed (M' m))
    (hM'_cp : ∀ m : ℕ, CountablyParacompactSpace (↥(M' m)))
    (hcov : M0ᶜ ⊆ ⋃ m : ℕ, M' m) :
    L0271.IsDowkerWitnessSeq (↥M0) (fun k : ℕ => (Subtype.val : ↥M0 → X) ⁻¹' E k) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact (hE.1 k).preimage continuous_subtype_val
  · intro k x hx
    exact hE.2.1 k hx
  · ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
    have hx : (x : X) ∉ ⋂ k : ℕ, E k := by
      rw [hE.2.2.1]
      exact Set.not_mem_empty (x : X)
    simpa [Set.mem_iInter] using hx
  · intro U0_sub hU0_open hEU0
    by_contra hemp0
    rw [Set.not_nonempty_iff_eq_empty] at hemp0
    have hU0_ex : ∀ k : ℕ, ∃ U : Set X, IsOpen U ∧ (Subtype.val : ↥M0 → X) ⁻¹' U = U0_sub k :=
      fun k => isOpen_induced_iff.mp (hU0_open k)
    let U0 : ℕ → Set X := fun k => Classical.choose (hU0_ex k)
    have hU0_o : ∀ k : ℕ, IsOpen (U0 k) := fun k => (Classical.choose_spec (hU0_ex k)).1
    have hU0_eq : ∀ k : ℕ, (Subtype.val : ↥M0 → X) ⁻¹' U0 k = U0_sub k :=
      fun k => (Classical.choose_spec (hU0_ex k)).2
    have hU'_ex : ∀ m : ℕ, ∃ U : ℕ → Set X,
        (∀ k : ℕ, IsOpen (U k)) ∧
        (∀ k : ℕ, E k ∩ M' m ⊆ U k) ∧
        (⋂ k : ℕ, U k) ∩ M' m = ∅ := by
      intro m
      haveI : NormalSpace (↥(M' m)) := normalSpace_of_isClosed (hM'_cl m)
      have hiff := (L0001.{u} (↥(M' m))).1
      have hstep := hiff.mp (hM'_cp m) (fun k : ℕ => (Subtype.val : ↥(M' m) → X) ⁻¹' E k)
        (fun k => (hE.1 k).preimage continuous_subtype_val)
        (antitone_nat_of_succ_le (fun k x hx => hE.2.1 k hx))
        (by
          ext x
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
          have hx : (x : X) ∉ ⋂ k : ℕ, E k := by
            rw [hE.2.2.1]
            exact Set.not_mem_empty (x : X)
          simpa [Set.mem_iInter] using hx)
      obtain ⟨Vsub, hVsub_o, hEVsub, hVsub_emp⟩ := hstep
      have hVex : ∀ k : ℕ, ∃ V : Set X, IsOpen V ∧ (Subtype.val : ↥(M' m) → X) ⁻¹' V = Vsub k :=
        fun k => isOpen_induced_iff.mp (hVsub_o k)
      refine ⟨fun k => Classical.choose (hVex k),
        fun k => (Classical.choose_spec (hVex k)).1, ?_, ?_⟩
      · intro k x hx
        have hx' : (⟨x, hx.2⟩ : ↥(M' m)) ∈ Vsub k := hEVsub k hx.1
        rw [← (Classical.choose_spec (hVex k)).2] at hx'
        exact hx'
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxV hxM
        have hx' : (⟨x, hxM⟩ : ↥(M' m)) ∈ ⋂ k : ℕ, Vsub k := by
          rw [Set.mem_iInter]
          intro k
          rw [← (Classical.choose_spec (hVex k)).2]
          exact hxV k
        rw [hVsub_emp] at hx'
        exact hx'
    let M : ℕ → Set X := fun m => Nat.casesOn m M0 M'
    let U : ℕ → ℕ → Set X := fun m => Nat.casesOn m U0 (fun m' => Classical.choose (hU'_ex m'))
    have hM_cl : ∀ m : ℕ, IsClosed (M m) := fun m => Nat.casesOn m hM0 hM'_cl
    have hU_o : ∀ m k : ℕ, IsOpen (U m k) := fun m =>
      Nat.casesOn m hU0_o (fun m' => (Classical.choose_spec (hU'_ex m')).1)
    have hEU : ∀ m k : ℕ, E k ∩ M m ⊆ U m k := fun m =>
      Nat.casesOn m (fun k x hx => by
        have hx' : (⟨x, hx.2⟩ : ↥M0) ∈ U0_sub k := hEU0 k hx.1
        rw [← hU0_eq k] at hx'
        exact hx') (fun m' => (Classical.choose_spec (hU'_ex m')).2.1)
    have hU_emp : ∀ m : ℕ, (⋂ k : ℕ, U m k) ∩ M m = ∅ := fun m =>
      Nat.casesOn m (by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxU hxM
        have hx' : (⟨x, hxM⟩ : ↥M0) ∈ ⋂ k : ℕ, U0_sub k := by
          rw [Set.mem_iInter]
          intro k
          rw [← hU0_eq k]
          exact hxU k
        rw [hemp0] at hx'
        exact hx') (fun m' => (Classical.choose_spec (hU'_ex m')).2.2)
    have hM_cov : ∀ x : X, ∃ m : ℕ, x ∈ M m := by
      intro x
      by_cases hx : x ∈ M0
      · exact ⟨0, hx⟩
      · obtain ⟨m', hm'⟩ := Set.mem_iUnion.mp (hcov hx)
        exact ⟨m' + 1, hm'⟩
    let V : ℕ → ℕ → Set X := fun m k => ⋂ (j : ℕ) (_ : j ≤ k), U m j
    have hV_o : ∀ m k : ℕ, IsOpen (V m k) := fun m k =>
      (Set.finite_le_nat k).isOpen_biInter fun j _ => hU_o m j
    have hE_anti : ∀ j k : ℕ, j ≤ k → E k ⊆ E j := by
      intro j k hjk
      induction hjk with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact Set.Subset.trans (hE.2.1 _) ih
    have hEV : ∀ m k : ℕ, E k ∩ M m ⊆ V m k := by
      intro m k x hx
      rw [Set.mem_iInter₂]
      intro j hjk
      exact hEU m j ⟨hE_anti j k hjk hx.1, hx.2⟩
    let A : ℕ → Set X := fun k => ⋃ (m : ℕ) (_ : m ≤ k), (M m \ V m k)
    have hA_cl : ∀ k : ℕ, IsClosed (A k) := fun k =>
      (Set.finite_le_nat k).isClosed_biUnion fun m _ =>
        (hM_cl m).inter (hV_o m k).isClosed_compl
    have hEA_disj : ∀ k : ℕ, Disjoint (E k) (A k) := by
      intro k
      rw [Set.disjoint_left]
      intro x hxE hxA
      rw [Set.mem_iUnion₂] at hxA
      obtain ⟨m, _, hxM, hxnV⟩ := hxA
      exact hxnV (hEV m k ⟨hxE, hxM⟩)
    have hH_ex : ∀ k : ℕ, ∃ H : Set X, IsOpen H ∧ E k ⊆ H ∧ H ∩ A k = ∅ := by
      intro k
      obtain ⟨H, K, hHo, _, hEH, hAK, hHK⟩ := normal_separation (hE.1 k) (hA_cl k) (hEA_disj k)
      refine ⟨H, hHo, hEH, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxH hxA
      exact Set.disjoint_left.mp hHK hxH (hAK hxA)
    let H : ℕ → Set X := fun k => Classical.choose (hH_ex k)
    have hH_ne : (⋂ k : ℕ, H k).Nonempty :=
      hE.2.2.2 H (fun k => (Classical.choose_spec (hH_ex k)).1)
        (fun k => (Classical.choose_spec (hH_ex k)).2.1)
    obtain ⟨x, hxH⟩ := hH_ne
    obtain ⟨m, hxM⟩ := hM_cov x
    have hxnot : x ∉ ⋂ k : ℕ, U m k := by
      intro hmem
      have : x ∈ (⋂ k : ℕ, U m k) ∩ M m := ⟨hmem, hxM⟩
      rw [hU_emp m] at this
      exact this
    rw [Set.mem_iInter] at hxnot
    push_neg at hxnot
    obtain ⟨k0, hxnU⟩ := hxnot
    let k : ℕ := max m k0
    have hxnV : x ∉ V m k := by
      intro hxV
      rw [Set.mem_iInter₂] at hxV
      exact hxnU (hxV k0 (le_max_right m k0))
    have hxA : x ∈ A k := by
      rw [Set.mem_iUnion₂]
      exact ⟨m, le_max_left m k0, hxM, hxnV⟩
    have hxHk : x ∈ H k := Set.mem_iInter.mp hxH k
    have : x ∈ H k ∩ A k := ⟨hxHk, hxA⟩
    rw [(Classical.choose_spec (hH_ex k)).2.2] at this
    exact this

private lemma exists_seq_O_of_dowker {Z : Type u} [TopologicalSpace Z]
    (hZ_mk : Cardinal.mk Z = Cardinal.aleph.{u} 1)
    (hZ_dk : IsDowkerSpace Z)
    (hno_P1 : ∀ W : Set Z, IsClosed W → IsDowkerSpace (↥W) → ¬ L0271.HasP1 (↥W))
    (hcp_hyp : ∀ (W : Set Z) (O : ℕ → Set Z),
      IsClosed W → IsDowkerSpace (↥W) →
      (∀ n : ℕ, IsOpen (O n)) →
      (∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅) →
      (∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅) →
      (∀ n : ℕ, Cardinal.mk (↥(O n ∩ W)) = Cardinal.aleph.{u} 1) →
      ∀ n : ℕ, CountablyParacompactSpace (↥(closure (O n) ∩ W)))
    (W : Set Z) (hW_cl : IsClosed W) (hW_dk : IsDowkerSpace (↥W)) :
    ∃ O : ℕ → Set Z,
      (∀ n : ℕ, IsOpen (O n)) ∧
      (∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅) ∧
      (∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅) ∧
      (∀ n : ℕ, Cardinal.mk (↥(O n ∩ W)) = Cardinal.aleph.{u} 1) ∧
      (∀ n : ℕ, CountablyParacompactSpace (↥(closure (O n) ∩ W))) := by
  classical
  haveI : NormalSpace Z := hZ_dk.1.toNormalSpace
  have hstep : ∀ (R G : Set Z),
      IsClosed R → IsDowkerSpace (↥R) → R ⊆ W → IsOpen G → R ⊆ G →
      ∃ (R' G' O' : Set Z),
        IsClosed R' ∧ IsDowkerSpace (↥R') ∧ R' ⊆ W ∧
        IsOpen G' ∧ R' ⊆ G' ∧ G' ⊆ G ∧
        IsOpen O' ∧ O' ⊆ G ∧
        Disjoint (closure O') (closure G') ∧
        Cardinal.mk (↥(O' ∩ W)) = Cardinal.aleph.{u} 1 := by
    intro R G hR_cl hR_dk hRW hG_o hRG
    have hnp := hno_P1 R hR_cl hR_dk
    unfold L0271.HasP1 at hnp
    push_neg at hnp
    obtain ⟨B0, B1, hB0_cl, hB1_cl, hB_disj, hB0_nc, hB1_nc⟩ := hnp
    let A0 : Set Z := Subtype.val '' B0
    let A1 : Set Z := Subtype.val '' B1
    have hA0_sub : A0 ⊆ R := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hA1_sub : A1 ⊆ R := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hA0_cl : IsClosed A0 := by
      rw [isClosed_induced_iff] at hB0_cl
      obtain ⟨S, hS, rfl⟩ := hB0_cl
      convert hS.inter hR_cl using 1
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hyS, hy⟩
      · rintro ⟨hxS, hxR⟩; exact ⟨⟨x, hxR⟩, hxS, rfl⟩
    have hA1_cl : IsClosed A1 := by
      rw [isClosed_induced_iff] at hB1_cl
      obtain ⟨S, hS, rfl⟩ := hB1_cl
      convert hS.inter hR_cl using 1
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hyS, hy⟩
      · rintro ⟨hxS, hxR⟩; exact ⟨⟨x, hxR⟩, hxS, rfl⟩
    have hA_disj : Disjoint A0 A1 := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have : a = b := Subtype.ext hab.symm
      subst this
      have : a ∈ B0 ∩ B1 := ⟨ha, hb⟩
      rw [hB_disj] at this
      exact this
    have hA0_nc : ¬ A0.Countable := fun hc =>
      hB0_nc (by
        have hpre : Subtype.val ⁻¹' A0 = B0 := Set.preimage_image_eq B0 Subtype.val_injective
        rw [← hpre]
        exact hc.preimage Subtype.val_injective)
    have hA1_nc : ¬ A1.Countable := fun hc =>
      hB1_nc (by
        have hpre : Subtype.val ⁻¹' A1 = B1 := Set.preimage_image_eq B1 Subtype.val_injective
        rw [← hpre]
        exact hc.preimage Subtype.val_injective)
    obtain ⟨U0, U1, hU0_o, hU1_o, hA0U, hA1U, hU_disj⟩ := normal_separation hA0_cl hA1_cl hA_disj
    let K0 : Set Z := R \ U1
    let K1 : Set Z := R \ U0
    have hK0_cl : IsClosed K0 := hR_cl.inter hU1_o.isClosed_compl
    have hK1_cl : IsClosed K1 := hR_cl.inter hU0_o.isClosed_compl
    have hK_not_both : ¬ (CountablyParacompactSpace (↥K0) ∧ CountablyParacompactSpace (↥K1)) := by
      rintro ⟨hcp0, hcp1⟩
      haveI : NormalSpace (↥R) := normalSpace_of_isClosed hR_cl
      let Ksub : ℕ → Set (↥R) := fun m =>
        if m = 0 then (Subtype.val : ↥R → Z) ⁻¹' K0 else (Subtype.val : ↥R → Z) ⁻¹' K1
      have hKsub_cl : ∀ m : ℕ, IsClosed (Ksub m) := by
        intro m
        dsimp [Ksub]
        split_ifs
        · exact hK0_cl.preimage continuous_subtype_val
        · exact hK1_cl.preimage continuous_subtype_val
      have hKsub_cov : (⋃ m : ℕ, Ksub m) = Set.univ := by
        ext ⟨x, hxR⟩
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxU1 : x ∈ U1
        · refine ⟨1, ?_⟩
          simp only [Ksub, one_ne_zero, ↓reduceIte, Set.mem_preimage]
          exact ⟨hxR, fun hxU0 => Set.disjoint_left.mp hU_disj hxU0 hxU1⟩
        · refine ⟨0, ?_⟩
          simp only [Ksub, ↓reduceIte, Set.mem_preimage]
          exact ⟨hxR, hxU1⟩
      have hKsub_cp : ∀ m : ℕ, CountablyParacompactSpace (↥(Ksub m)) := by
        intro m
        by_cases hm : m = 0
        · haveI : NormalSpace (↥K0) := normalSpace_of_isClosed hK0_cl
          haveI : NormalSpace (↥(Ksub m)) := normalSpace_of_isClosed (hKsub_cl m)
          let e : (↥(Ksub m)) ≃ₜ (↥K0) :=
            { toFun := fun x => ⟨x.1.1, by
                have := x.2; simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage] at this; exact this⟩
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
                simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage]; exact y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              continuous_toFun :=
                (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => by
                  have := x.2; simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage] at this; exact this)
              continuous_invFun :=
                (continuous_subtype_val.subtype_mk (fun y => y.2.1)).subtype_mk (fun y => by
                  simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage]; exact y.2) }
          exact cp_of_homeomorph e hcp0
        · haveI : NormalSpace (↥K1) := normalSpace_of_isClosed hK1_cl
          haveI : NormalSpace (↥(Ksub m)) := normalSpace_of_isClosed (hKsub_cl m)
          let e : (↥(Ksub m)) ≃ₜ (↥K1) :=
            { toFun := fun x => ⟨x.1.1, by
                have := x.2; simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage] at this; exact this⟩
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
                simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage]; exact y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              continuous_toFun :=
                (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => by
                  have := x.2; simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage] at this; exact this)
              continuous_invFun :=
                (continuous_subtype_val.subtype_mk (fun y => y.2.1)).subtype_mk (fun y => by
                  simp only [Ksub, hm, ↓reduceIte, Set.mem_preimage]; exact y.2) }
          exact cp_of_homeomorph e hcp1
      have hRcp : CountablyParacompactSpace (↥R) :=
        (L0267.{u}).1 (↥R) inferInstance Ksub hKsub_cl hKsub_cov hKsub_cp
      exact hR_dk.2 hRcp
    have hchoice : ∃ (A R' : Set Z),
        IsClosed A ∧ A ⊆ R ∧ ¬ A.Countable ∧
        IsClosed R' ∧ R' ⊆ R ∧ ¬ CountablyParacompactSpace (↥R') ∧
        Disjoint A R' := by
      by_cases hcp0 : CountablyParacompactSpace (↥K0)
      · have hncp1 : ¬ CountablyParacompactSpace (↥K1) := fun hcp1 => hK_not_both ⟨hcp0, hcp1⟩
        refine ⟨A0, K1, hA0_cl, hA0_sub, hA0_nc, hK1_cl, Set.diff_subset, hncp1, ?_⟩
        rw [Set.disjoint_left]
        intro x hxA hxK
        exact hxK.2 (hA0U hxA)
      · refine ⟨A1, K0, hA1_cl, hA1_sub, hA1_nc, hK0_cl, Set.diff_subset, hcp0, ?_⟩
        rw [Set.disjoint_left]
        intro x hxA hxK
        exact hxK.2 (hA1U hxA)
    obtain ⟨A, R', hA_cl, hAR, hA_nc, hR'_cl, hR'R, hR'_ncp, hAR'_disj⟩ := hchoice
    obtain ⟨V, G1, hV_o, hG1_o, hAV, hR'G1, hVG1_disj⟩ := normal_separation hA_cl hR'_cl hAR'_disj
    have hAVc_disj : Disjoint A Vᶜ := by
      rw [Set.disjoint_left]
      intro x hxA hxVc
      exact hxVc (hAV hxA)
    obtain ⟨O1, W1, hO1_o, hW1_o, hAO1, hVcW1, hO1W1_disj⟩ :=
      normal_separation hA_cl hV_o.isClosed_compl hAVc_disj
    have hR'G1c_disj : Disjoint R' G1ᶜ := by
      rw [Set.disjoint_left]
      intro x hxR' hxG1c
      exact hxG1c (hR'G1 hxR')
    obtain ⟨G2, W2, hG2_o, hW2_o, hR'G2, hG1cW2, hG2W2_disj⟩ :=
      normal_separation hR'_cl hG1_o.isClosed_compl hR'G1c_disj
    let O' : Set Z := O1 ∩ G
    let G' : Set Z := G2 ∩ G
    have hclO1 : closure O1 ⊆ V := by
      have hsub : O1 ⊆ W1ᶜ := fun x hx hxW => Set.disjoint_left.mp hO1W1_disj hx hxW
      have hcl : closure O1 ⊆ W1ᶜ := closure_minimal hsub hW1_o.isClosed_compl
      intro x hx
      by_contra hxnV
      exact hcl hx (hVcW1 hxnV)
    have hclG2 : closure G2 ⊆ G1 := by
      have hsub : G2 ⊆ W2ᶜ := fun x hx hxW => Set.disjoint_left.mp hG2W2_disj hx hxW
      have hcl : closure G2 ⊆ W2ᶜ := closure_minimal hsub hW2_o.isClosed_compl
      intro x hx
      by_contra hxnG1
      exact hcl hx (hG1cW2 hxnG1)
    have hdisj_cl : Disjoint (closure O') (closure G') := by
      rw [Set.disjoint_left]
      intro x hxO hxG
      exact Set.disjoint_left.mp hVG1_disj
        (hclO1 (closure_mono Set.inter_subset_left hxO))
        (hclG2 (closure_mono Set.inter_subset_left hxG))
    have hA_sub_O'W : A ⊆ O' ∩ W := fun x hx =>
      ⟨⟨hAO1 hx, hRG (hAR hx)⟩, hRW (hAR hx)⟩
    have hO'_nc : ¬ (O' ∩ W).Countable := fun hc => hA_nc (hc.mono hA_sub_O'W)
    refine ⟨R', G', O', hR'_cl, isDowkerSpace_of_isClosed_of_not_cp hZ_dk hR'_cl hR'_ncp,
      Set.Subset.trans hR'R hRW, hG2_o.inter hG_o, fun x hx => ⟨hR'G2 hx, hRG (hR'R hx)⟩,
      Set.inter_subset_right, hO1_o.inter hG_o, Set.inter_subset_right,
      hdisj_cl, mk_eq_aleph_one_of_not_countable hZ_mk hO'_nc⟩
  let P (p : Set Z × Set Z) : Prop :=
    IsClosed p.1 ∧ IsDowkerSpace (↥p.1) ∧ p.1 ⊆ W ∧ IsOpen p.2 ∧ p.1 ⊆ p.2
  have hnext_ex : ∀ p : Set Z × Set Z, ∃ q : Set Z × Set Z,
      P p → P q ∧ q.2 ⊆ p.2 ∧
        ∃ O' : Set Z, IsOpen O' ∧ O' ⊆ p.2 ∧
          Disjoint (closure O') (closure q.2) ∧
          Cardinal.mk (↥(O' ∩ W)) = Cardinal.aleph.{u} 1 := by
    intro p
    by_cases hp : P p
    · obtain ⟨R', G', O', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        hstep p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      exact ⟨(R', G'), fun _ => ⟨⟨h1, h2, h3, h4, h5⟩, h6, O', h7, h8, h9, h10⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  let next : Set Z × Set Z → Set Z × Set Z := fun p => Classical.choose (hnext_ex p)
  let seq : ℕ → Set Z × Set Z := fun n => Nat.rec (W, Set.univ) (fun _ p => next p) n
  have hP_seq : ∀ n : ℕ, P (seq n) := by
    intro n
    induction n with
    | zero => exact ⟨hW_cl, hW_dk, Set.Subset.rfl, isOpen_univ, Set.subset_univ W⟩
    | succ n ih => exact (Classical.choose_spec (hnext_ex (seq n)) ih).1
  have hG_sub : ∀ n : ℕ, (seq (n + 1)).2 ⊆ (seq n).2 :=
    fun n => (Classical.choose_spec (hnext_ex (seq n)) (hP_seq n)).2.1
  have hG_anti : ∀ m n : ℕ, m ≤ n → (seq n).2 ⊆ (seq m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hG_sub _) ih
  have hO_ex : ∀ n : ℕ, ∃ O' : Set Z, IsOpen O' ∧ O' ⊆ (seq n).2 ∧
      Disjoint (closure O') (closure (seq (n + 1)).2) ∧
      Cardinal.mk (↥(O' ∩ W)) = Cardinal.aleph.{u} 1 :=
    fun n => (Classical.choose_spec (hnext_ex (seq n)) (hP_seq n)).2.2
  let O : ℕ → Set Z := fun n => Classical.choose (hO_ex n)
  have hO_o : ∀ n : ℕ, IsOpen (O n) := fun n => (Classical.choose_spec (hO_ex n)).1
  have hO_sub : ∀ n : ℕ, O n ⊆ (seq n).2 := fun n => (Classical.choose_spec (hO_ex n)).2.1
  have hO_disj_G : ∀ n : ℕ, Disjoint (closure (O n)) (closure (seq (n + 1)).2) :=
    fun n => (Classical.choose_spec (hO_ex n)).2.2.1
  have hO_mk : ∀ n : ℕ, Cardinal.mk (↥(O n ∩ W)) = Cardinal.aleph.{u} 1 :=
    fun n => (Classical.choose_spec (hO_ex n)).2.2.2
  have hO_cl_disj : ∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅ := by
    intro n m hnm
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxn hxm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have hm_sub : O m ⊆ (seq (n + 1)).2 :=
        Set.Subset.trans (hO_sub m) (hG_anti (n + 1) m hlt)
      exact Set.disjoint_left.mp (hO_disj_G n) hxn (closure_mono hm_sub hxm)
    · have hn_sub : O n ⊆ (seq (m + 1)).2 :=
        Set.Subset.trans (hO_sub n) (hG_anti (m + 1) n hgt)
      exact Set.disjoint_left.mp (hO_disj_G m) hxm (closure_mono hn_sub hxn)
  have hO_disj : ∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅ := by
    intro n m hnm
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxn hxm
    have : x ∈ closure (O n) ∩ closure (O m) := ⟨subset_closure hxn, subset_closure hxm⟩
    rw [hO_cl_disj n m hnm] at this
    exact this
  exact ⟨O, hO_o, hO_disj, hO_cl_disj, hO_mk,
    hcp_hyp W O hW_cl hW_dk hO_o hO_disj hO_cl_disj hO_mk⟩

theorem L0272 : L0272.Stmt.{u} := by
  intro Z _ T W0 F hZ_mk _ hZ_dk hT_cnt _ hno_P1 hW0_cl hW0_dk _ hW0_wit hcp_hyp
  classical
  haveI : NormalSpace Z := hZ_dk.1.toNormalSpace
  let D_cal : Set (Set Z) :=
    { X : Set Z | IsClosed X ∧ IsDowkerSpace (↥X) ∧
      L0271.IsDowkerWitnessSeq (↥X) (fun n : ℕ => (Subtype.val : ↥X → Z) ⁻¹' F n) }
  have hΦ_ex : ∀ X : Set Z, ∃ O_X : ℕ → Set Z,
      X ∈ D_cal →
        (∀ n : ℕ, IsOpen (O_X n)) ∧
        (∀ n m : ℕ, n ≠ m → O_X n ∩ O_X m = ∅) ∧
        (∀ n m : ℕ, n ≠ m → closure (O_X n) ∩ closure (O_X m) = ∅) ∧
        (∀ n : ℕ, Cardinal.mk (↥(O_X n ∩ X)) = Cardinal.aleph.{u} 1) ∧
        (∀ n : ℕ, CountablyParacompactSpace (↥(closure (O_X n) ∩ X))) := by
    intro X
    by_cases hX : X ∈ D_cal
    · obtain ⟨O_X, hO_X⟩ := exists_seq_O_of_dowker hZ_mk hZ_dk hno_P1 hcp_hyp X hX.1 hX.2.1
      exact ⟨O_X, fun _ => hO_X⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hX⟩
  let Φ : Set Z → ℕ → Set Z := fun X => Classical.choose (hΦ_ex X)
  let W : Ordinal.{u} → Set Z :=
    WellFoundedLT.fix fun α rec =>
      if h0 : α = 0 then W0
      else if hs : ∃ γ : Ordinal.{u}, α = γ + 1 then
        let γ := Classical.choose hs
        let hγ : γ < α := by
          have heq := Classical.choose_spec hs
          rw [heq, ← Order.succ_eq_add_one]
          exact Order.lt_succ γ
        rec γ hγ \ ⋃ n : ℕ, Φ (rec γ hγ) n
      else
        ⋂ (β : Ordinal.{u}) (hβ : β < α), rec β hβ
  let O : Ordinal.{u} → ℕ → Set Z := fun α => Φ (W α)
  have hW_zero : W 0 = W0 := by
    dsimp only [W]
    rw [WellFoundedLT.fix_eq]
    simp
  have hW_succ : ∀ γ : Ordinal.{u}, W (γ + 1) = W γ \ ⋃ n : ℕ, O γ n := by
    intro γ
    have hne0 : γ + 1 ≠ 0 := by
      intro h
      have hlt : γ < γ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ γ
      rw [h] at hlt
      exact not_lt_of_ge (Ordinal.zero_le γ) hlt
    have hs : ∃ γ' : Ordinal.{u}, γ + 1 = γ' + 1 := ⟨γ, rfl⟩
    have hch : Classical.choose hs = γ := by
      have heq : γ + 1 = Classical.choose hs + 1 := Classical.choose_spec hs
      generalize Classical.choose hs = c at heq ⊢
      rcases lt_trichotomy c γ with hlt | hEq | hgt
      · exfalso
        have hle : c + 1 ≤ γ := by
          rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlt
        have hlt2 : γ < γ + 1 := by
          rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ
        rw [← heq] at hle
        exact not_lt_of_ge hle hlt2
      · exact hEq
      · exfalso
        have hle : γ + 1 ≤ c := by
          rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt
        have hlt2 : c < c + 1 := by
          rw [← Order.succ_eq_add_one]; exact Order.lt_succ c
        rw [heq] at hle
        exact not_lt_of_ge hle hlt2
    conv_lhs =>
      dsimp only [W]
      rw [WellFoundedLT.fix_eq, dif_neg hne0, dif_pos hs]
      dsimp only
    rw [hch]
  have hW_lim : ∀ lam : Ordinal.{u},
      0 < lam →
      (∀ β : Ordinal.{u}, β < lam → β + 1 < lam) →
      W lam = ⋂ (α : Ordinal.{u}) (_ : α < lam), W α := by
    intro lam hpos hlim
    have hne0 : lam ≠ 0 := ne_of_gt hpos
    have hns : ¬ ∃ γ : Ordinal.{u}, lam = γ + 1 := by
      rintro ⟨γ, rfl⟩
      have hlt : γ < γ + 1 := by
        rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ
      exact lt_irrefl (γ + 1) (hlim γ hlt)
    dsimp only [W]
    rw [WellFoundedLT.fix_eq]
    simp only [hne0, ↓reduceDIte, hns]
  have hmain : ∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} 1).ord →
      W α ∈ D_cal ∧ ∀ β : Ordinal.{u}, β < α → W α ⊆ W β := by
    intro α
    refine @WellFounded.induction (Ordinal.{u}) (· < ·) wellFounded_lt
      (fun α : Ordinal.{u} => α < (Cardinal.aleph.{u} 1).ord →
        W α ∈ D_cal ∧ ∀ β : Ordinal.{u}, β < α → W α ⊆ W β)
      α ?_
    intro α ih hα_lt
    by_cases h0 : α = 0
    · subst h0
      rw [hW_zero]
      exact ⟨⟨hW0_cl, hW0_dk, hW0_wit⟩, fun β hβ => absurd hβ (not_lt_of_ge (Ordinal.zero_le β))⟩
    · by_cases hs : ∃ γ : Ordinal.{u}, α = γ + 1
      · obtain ⟨γ, rfl⟩ := hs
        have hγ_lt_succ : γ < γ + 1 := by
          rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ
        have hγ_lt : γ < (Cardinal.aleph.{u} 1).ord := lt_trans hγ_lt_succ hα_lt
        obtain ⟨hWγ_D, hWγ_sub⟩ := ih γ hγ_lt_succ hγ_lt
        have hOγ := Classical.choose_spec (hΦ_ex (W γ)) hWγ_D
        have hWsucc_eq : W (γ + 1) = W γ \ ⋃ n : ℕ, O γ n := hW_succ γ
        have hWsucc_sub : W (γ + 1) ⊆ W γ := by rw [hWsucc_eq]; exact Set.diff_subset
        have hWsucc_cl : IsClosed (W (γ + 1)) := by
          rw [hWsucc_eq]; exact hWγ_D.1.inter (isOpen_iUnion hOγ.1).isClosed_compl
        have hsub_all : ∀ β : Ordinal.{u}, β < γ + 1 → W (γ + 1) ⊆ W β := by
          intro β hβ
          have hβ_le : β ≤ γ := by
            rw [← Order.succ_eq_add_one] at hβ; exact Order.lt_succ_iff.mp hβ
          rcases lt_or_eq_of_le hβ_le with hlt | rfl
          · exact Set.Subset.trans hWsucc_sub (hWγ_sub β hlt)
          · exact hWsucc_sub
        haveI : NormalSpace (↥(W γ)) := normalSpace_of_isClosed hWγ_D.1
        let M0 : Set (↥(W γ)) := (Subtype.val : ↥(W γ) → Z) ⁻¹' W (γ + 1)
        let M' : ℕ → Set (↥(W γ)) :=
          fun m => (Subtype.val : ↥(W γ) → Z) ⁻¹' (closure (O γ m) ∩ W γ)
        have hM0_cl : IsClosed M0 := hWsucc_cl.preimage continuous_subtype_val
        have hM'_cl : ∀ m : ℕ, IsClosed (M' m) :=
          fun m => (isClosed_closure.inter hWγ_D.1).preimage continuous_subtype_val
        have hM'_cp : ∀ m : ℕ, CountablyParacompactSpace (↥(M' m)) := by
          intro m
          haveI : NormalSpace (↥(closure (O γ m) ∩ W γ)) :=
            normalSpace_of_isClosed (isClosed_closure.inter hWγ_D.1)
          haveI : NormalSpace (↥(M' m)) := normalSpace_of_isClosed (hM'_cl m)
          let e : (↥(M' m)) ≃ₜ (↥(closure (O γ m) ∩ W γ)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              continuous_toFun :=
                (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => x.2)
              continuous_invFun :=
                (continuous_subtype_val.subtype_mk (fun y => y.2.2)).subtype_mk (fun y => y.2) }
          exact cp_of_homeomorph e (hOγ.2.2.2.2 m)
        have hcov : M0ᶜ ⊆ ⋃ m : ℕ, M' m := by
          rintro ⟨x, hxWγ⟩ hxnot
          change x ∉ W (γ + 1) at hxnot
          rw [hWsucc_eq] at hxnot
          have hxU : x ∈ ⋃ n : ℕ, O γ n := by by_contra h; exact hxnot ⟨hxWγ, h⟩
          obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
          exact Set.mem_iUnion.mpr ⟨m, subset_closure hxm, hxWγ⟩
        have hwit0 := witness_restrict_of_countable_cover
          (fun n => (Subtype.val : ↥(W γ) → Z) ⁻¹' F n) hWγ_D.2.2 M0 hM0_cl M' hM'_cl hM'_cp hcov
        let e0 : (↥(W (γ + 1))) ≃ₜ (↥M0) :=
          { toFun := fun x => ⟨⟨x.1, hWsucc_sub x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            continuous_toFun :=
              (continuous_subtype_val.subtype_mk (fun x => hWsucc_sub x.2)).subtype_mk (fun x => x.2)
            continuous_invFun :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun y => y.2) }
        have hwit : L0271.IsDowkerWitnessSeq (↥(W (γ + 1)))
            (fun n : ℕ => (Subtype.val : ↥(W (γ + 1)) → Z) ⁻¹' F n) := by
          refine ⟨fun n => (hwit0.1 n).preimage e0.continuous,
            fun n x hx => hwit0.2.1 n (show e0 x ∈ _ from hx), ?_, ?_⟩
          · ext x
            simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
            have hx : e0 x ∉ ⋂ n : ℕ, (Subtype.val : ↥M0 → ↥(W γ)) ⁻¹'
                ((Subtype.val : ↥(W γ) → Z) ⁻¹' F n) := by
              rw [hwit0.2.2.1]; exact Set.not_mem_empty _
            simpa [Set.mem_iInter] using hx
          · intro U hUo hFU
            have hV := hwit0.2.2.2 (fun n => e0.symm ⁻¹' U n)
              (fun n => (hUo n).preimage e0.symm.continuous)
              (fun n y hy => hFU n (by simpa using hy))
            obtain ⟨y, hy⟩ := hV
            exact ⟨e0.symm y, by simpa [Set.mem_iInter] using hy⟩
        haveI : NormalSpace (↥(W (γ + 1))) := normalSpace_of_isClosed hWsucc_cl
        have hncp : ¬ CountablyParacompactSpace (↥(W (γ + 1))) := not_cp_of_witness hwit
        exact ⟨⟨hWsucc_cl, isDowkerSpace_of_isClosed_of_not_cp hZ_dk hWsucc_cl hncp, hwit⟩, hsub_all⟩
      · have hpos : 0 < α := Ordinal.pos_iff_ne_zero.mpr h0
        have hlim : ∀ β : Ordinal.{u}, β < α → β + 1 < α := by
          intro β hβ
          have hle : β + 1 ≤ α := by
            rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hβ
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact hlt
          · exact absurd ⟨β, hEq.symm⟩ hs
        have hWα_eq : W α = ⋂ (β : Ordinal.{u}) (_ : β < α), W β := hW_lim α hpos hlim
        have hWα_cl : IsClosed (W α) := by
          rw [hWα_eq]
          exact isClosed_biInter fun β hβ => (ih β hβ (lt_trans hβ hα_lt)).1.1
        have hsub_all : ∀ β : Ordinal.{u}, β < α → W α ⊆ W β := by
          intro β hβ x hx
          rw [hWα_eq, Set.mem_iInter₂] at hx
          exact hx β hβ
        have hWα_sub_W0 : W α ⊆ W0 := by rw [← hW_zero]; exact hsub_all 0 hpos
        haveI : NormalSpace (↥W0) := normalSpace_of_isClosed hW0_cl
        haveI : Countable (Set.Iio α) :=
          Set.countable_coe_iff.mpr (countable_Iio_of_lt_aleph_one_ord α hα_lt)
        haveI : Nonempty (Set.Iio α × ℕ) := ⟨⟨⟨0, hpos⟩, 0⟩⟩
        obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α × ℕ)
        let M0 : Set (↥W0) := (Subtype.val : ↥W0 → Z) ⁻¹' W α
        let M' : ℕ → Set (↥W0) := fun k =>
          (Subtype.val : ↥W0 → Z) ⁻¹' (closure (O (e k).1.1 (e k).2) ∩ W (e k).1.1)
        have hM0_cl : IsClosed M0 := hWα_cl.preimage continuous_subtype_val
        have hM'_cl : ∀ k : ℕ, IsClosed (M' k) := fun k =>
          (isClosed_closure.inter (ih (e k).1.1 (e k).1.2 (lt_trans (e k).1.2 hα_lt)).1.1).preimage
            continuous_subtype_val
        have hM'_cp : ∀ k : ℕ, CountablyParacompactSpace (↥(M' k)) := by
          intro k
          let γ := (e k).1.1
          let n := (e k).2
          have hγ_lt : γ < α := (e k).1.2
          have hWγ_D := (ih γ hγ_lt (lt_trans hγ_lt hα_lt)).1
          have hOγ := Classical.choose_spec (hΦ_ex (W γ)) hWγ_D
          have hWγ_sub_W0 : W γ ⊆ W0 := by
            by_cases hγ0 : γ = 0
            · rw [hγ0, hW_zero]; exact Set.Subset.rfl
            · rw [← hW_zero]
              exact (ih γ hγ_lt (lt_trans hγ_lt hα_lt)).2 0 (Ordinal.pos_iff_ne_zero.mpr hγ0)
          haveI : NormalSpace (↥(closure (O γ n) ∩ W γ)) :=
            normalSpace_of_isClosed (isClosed_closure.inter hWγ_D.1)
          haveI : NormalSpace (↥(M' k)) := normalSpace_of_isClosed (hM'_cl k)
          let ek : (↥(M' k)) ≃ₜ (↥(closure (O γ n) ∩ W γ)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hWγ_sub_W0 y.2.2⟩, y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              continuous_toFun :=
                (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => x.2)
              continuous_invFun :=
                (continuous_subtype_val.subtype_mk (fun y => hWγ_sub_W0 y.2.2)).subtype_mk
                  (fun y => y.2) }
          exact cp_of_homeomorph ek (hOγ.2.2.2.2 n)
        have hcov : M0ᶜ ⊆ ⋃ k : ℕ, M' k := by
          rintro ⟨x, hxW0⟩ hxnα
          change x ∉ W α at hxnα
          let Bad : Set Ordinal.{u} := { β : Ordinal.{u} | β < α ∧ x ∉ W β }
          have hBad_ne : Bad.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have hxα : x ∈ W α := by
              rw [hWα_eq, Set.mem_iInter₂]
              intro β hβ
              by_contra hxnβ
              have : β ∈ Bad := ⟨hβ, hxnβ⟩
              rw [hemp] at this
              exact this
            exact hxnα hxα
          obtain ⟨β, ⟨hβ_lt, hxnβ⟩, hβ_min⟩ :=
            (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).has_min Bad hBad_ne
          have hmin_in : ∀ δ : Ordinal.{u}, δ < β → x ∈ W δ := by
            intro δ hδ
            by_contra hxnδ
            exact hβ_min δ ⟨lt_trans hδ hβ_lt, hxnδ⟩ hδ
          have hβ_ne0 : β ≠ 0 := by
            intro hβ0; subst hβ0; rw [hW_zero] at hxnβ; exact hxnβ hxW0
          have hβ_succ : ∃ γ : Ordinal.{u}, β = γ + 1 := by
            by_contra hns
            have hβ_pos : 0 < β := Ordinal.pos_iff_ne_zero.mpr hβ_ne0
            have hβ_lim : ∀ δ : Ordinal.{u}, δ < β → δ + 1 < β := by
              intro δ hδ
              have hle : δ + 1 ≤ β := by
                rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hδ
              rcases lt_or_eq_of_le hle with hlt | hEq
              · exact hlt
              · exact absurd ⟨δ, hEq.symm⟩ hns
            have hxβ : x ∈ W β := by
              rw [hW_lim β hβ_pos hβ_lim, Set.mem_iInter₂]; exact hmin_in
            exact hxnβ hxβ
          obtain ⟨γ, rfl⟩ := hβ_succ
          have hγ_lt_β : γ < γ + 1 := by
            rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ
          have hγ_lt_α : γ < α := lt_trans hγ_lt_β hβ_lt
          have hxWγ : x ∈ W γ := hmin_in γ hγ_lt_β
          rw [hW_succ γ] at hxnβ
          have hxU : x ∈ ⋃ n : ℕ, O γ n := by by_contra h; exact hxnβ ⟨hxWγ, h⟩
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
          obtain ⟨k, hk⟩ := he (⟨γ, hγ_lt_α⟩, n)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          change x ∈ closure (O (e k).1.1 (e k).2) ∩ W (e k).1.1
          rw [hk]
          exact ⟨subset_closure hxn, hxWγ⟩
        have hwit0 := witness_restrict_of_countable_cover
          (fun n => (Subtype.val : ↥W0 → Z) ⁻¹' F n) hW0_wit M0 hM0_cl M' hM'_cl hM'_cp hcov
        let e0 : (↥(W α)) ≃ₜ (↥M0) :=
          { toFun := fun x => ⟨⟨x.1, hWα_sub_W0 x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            continuous_toFun :=
              (continuous_subtype_val.subtype_mk (fun x => hWα_sub_W0 x.2)).subtype_mk (fun x => x.2)
            continuous_invFun :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun y => y.2) }
        have hwit : L0271.IsDowkerWitnessSeq (↥(W α))
            (fun n : ℕ => (Subtype.val : ↥(W α) → Z) ⁻¹' F n) := by
          refine ⟨fun n => (hwit0.1 n).preimage e0.continuous,
            fun n x hx => hwit0.2.1 n (show e0 x ∈ _ from hx), ?_, ?_⟩
          · ext x
            simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
            have hx : e0 x ∉ ⋂ n : ℕ, (Subtype.val : ↥M0 → ↥W0) ⁻¹'
                ((Subtype.val : ↥W0 → Z) ⁻¹' F n) := by
              rw [hwit0.2.2.1]; exact Set.not_mem_empty _
            simpa [Set.mem_iInter] using hx
          · intro U hUo hFU
            have hV := hwit0.2.2.2 (fun n => e0.symm ⁻¹' U n)
              (fun n => (hUo n).preimage e0.symm.continuous)
              (fun n y hy => hFU n (by simpa using hy))
            obtain ⟨y, hy⟩ := hV
            exact ⟨e0.symm y, by simpa [Set.mem_iInter] using hy⟩
        haveI : NormalSpace (↥(W α)) := normalSpace_of_isClosed hWα_cl
        have hncp : ¬ CountablyParacompactSpace (↥(W α)) := not_cp_of_witness hwit
        exact ⟨⟨hWα_cl, isDowkerSpace_of_isClosed_of_not_cp hZ_dk hWα_cl hncp, hwit⟩, hsub_all⟩
  let S : Set Ordinal.{u} :=
    { α : Ordinal.{u} | α < (Cardinal.aleph.{u} 1).ord ∧ (T ∩ (W α \ W (α + 1))).Nonempty }
  have hS_cnt : S.Countable := by
    let f : S → T := fun x => ⟨Classical.choose x.2.2, (Classical.choose_spec x.2.2).1⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hval : Classical.choose x.2.2 = Classical.choose y.2.2 := congrArg Subtype.val hxy
      have hx := (Classical.choose_spec x.2.2).2
      have hy := (Classical.choose_spec y.2.2).2
      apply Subtype.ext
      rcases lt_trichotomy x.1 y.1 with hlt | hEq | hgt
      · exfalso
        have hle : x.1 + 1 ≤ y.1 := by
          rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlt
        have hsub : W y.1 ⊆ W (x.1 + 1) := by
          rcases lt_or_eq_of_le hle with hlt2 | hEq2
          · exact (hmain y.1 y.2.1).2 (x.1 + 1) hlt2
          · rw [hEq2]
        exact hx.2 (hval ▸ hsub hy.1)
      · exact hEq
      · exfalso
        have hle : y.1 + 1 ≤ x.1 := by
          rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt
        have hsub : W x.1 ⊆ W (y.1 + 1) := by
          rcases lt_or_eq_of_le hle with hlt2 | hEq2
          · exact (hmain x.1 x.2.1).2 (y.1 + 1) hlt2
          · rw [hEq2]
        exact hy.2 (hval.symm ▸ hsub hx.1)
    haveI : Countable T := Set.countable_coe_iff.mpr hT_cnt
    exact Set.countable_coe_iff.mp (Function.Injective.countable hf)
  obtain ⟨α0, hα0_lt, hα0_bd⟩ := exists_bound_lt_aleph_one_ord S (fun _ h => h.1) hS_cnt
  have hT_diff_emp : ∀ α : Ordinal.{u}, α0 ≤ α → α < (Cardinal.aleph.{u} 1).ord →
      T ∩ (W α \ W (α + 1)) = ∅ := by
    intro α hα0 hα_lt
    by_contra hne
    exact not_lt_of_ge hα0 (hα0_bd α ⟨hα_lt, Set.nonempty_iff_ne_empty.mpr hne⟩)
  have hT_eq : ∀ α : Ordinal.{u}, α0 ≤ α → α < (Cardinal.aleph.{u} 1).ord →
      T ∩ W α = T ∩ W α0 := by
    intro α
    refine @WellFounded.induction (Ordinal.{u}) (· < ·) wellFounded_lt
      (fun α : Ordinal.{u} => α0 ≤ α → α < (Cardinal.aleph.{u} 1).ord →
        T ∩ W α = T ∩ W α0)
      α ?_
    intro α ih hα0 hα_lt
    rcases lt_or_eq_of_le hα0 with hgt | rfl
    · by_cases hs : ∃ γ : Ordinal.{u}, α = γ + 1
      · obtain ⟨γ, rfl⟩ := hs
        have hα0_le_γ : α0 ≤ γ := by
          rw [← Order.succ_eq_add_one] at hgt; exact Order.lt_succ_iff.mp hgt
        have hγ_lt_succ : γ < γ + 1 := by
          rw [← Order.succ_eq_add_one]; exact Order.lt_succ γ
        have hγ_lt : γ < (Cardinal.aleph.{u} 1).ord := lt_trans hγ_lt_succ hα_lt
        have hstep : T ∩ W (γ + 1) = T ∩ W γ := by
          ext x
          constructor
          · rintro ⟨hxT, hxW⟩
            exact ⟨hxT, (hmain (γ + 1) hα_lt).2 γ hγ_lt_succ hxW⟩
          · rintro ⟨hxT, hxW⟩
            refine ⟨hxT, ?_⟩
            by_contra hxn
            have : x ∈ T ∩ (W γ \ W (γ + 1)) := ⟨hxT, hxW, hxn⟩
            rw [hT_diff_emp γ hα0_le_γ hγ_lt] at this
            exact this
        rw [hstep, ih γ hγ_lt_succ hα0_le_γ hγ_lt]
      · have hpos : 0 < α := lt_of_le_of_lt (Ordinal.zero_le α0) hgt
        have hlim : ∀ β : Ordinal.{u}, β < α → β + 1 < α := by
          intro β hβ
          have hle : β + 1 ≤ α := by
            rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hβ
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact hlt
          · exact absurd ⟨β, hEq.symm⟩ hs
        ext x
        constructor
        · rintro ⟨hxT, hxW⟩
          exact ⟨hxT, (hmain α hα_lt).2 α0 hgt hxW⟩
        · rintro ⟨hxT, hxW0⟩
          refine ⟨hxT, ?_⟩
          rw [hW_lim α hpos hlim, Set.mem_iInter₂]
          intro β hβ
          by_cases hβα : β < α0
          · exact (hmain α0 hα0_lt).2 β hβα hxW0
          · have hβ_ge : α0 ≤ β := le_of_not_lt hβα
            have hEq := ih β hβ hβ_ge (lt_trans hβ hα_lt)
            have hxβ : x ∈ T ∩ W β := by rw [hEq]; exact ⟨hxT, hxW0⟩
            exact hxβ.2
    · rfl
  refine ⟨W, O, α0, hα0_lt,
    fun α hα => ⟨(hmain α hα).1.1, (hmain α hα).1.2.1⟩,
    ⟨hW_zero, fun α β hαβ hβ => (hmain β hβ).2 α hαβ⟩,
    fun lam hpos hlim _ => hW_lim lam hpos hlim,
    ?_,
    fun α hα => (hmain α hα).1.2.2,
    fun α hα0 hα => ⟨hT_diff_emp α hα0 hα, hT_eq α hα0 hα⟩⟩
  intro α hα
  have hOα := Classical.choose_spec (hΦ_ex (W α)) (hmain α hα).1
  have hmk_diff : Cardinal.mk (↥(W α \ W (α + 1))) = Cardinal.aleph.{u} 1 := by
    have hle : Cardinal.mk (↥(W α \ W (α + 1))) ≤ Cardinal.aleph.{u} 1 := by
      rw [← hZ_mk]
      exact Cardinal.mk_le_of_injective Subtype.val_injective
    have hge : Cardinal.aleph.{u} 1 ≤ Cardinal.mk (↥(W α \ W (α + 1))) := by
      rw [← hOα.2.2.2.1 0]
      let ι : (↥(O α 0 ∩ W α)) → (↥(W α \ W (α + 1))) := fun x =>
        ⟨x.1, x.2.2, by
          rw [hW_succ α]
          intro h
          exact h.2 (Set.mem_iUnion.mpr ⟨0, x.2.1⟩)⟩
      have hι : Function.Injective ι := fun _ _ h =>
        Subtype.ext (congrArg (fun y : ↥(W α \ W (α + 1)) => y.1) h)
      exact Cardinal.mk_le_of_injective hι
    exact le_antisymm hle hge
  exact ⟨hW_succ α, hOα.1, hOα.2.1, hOα.2.2.1, hOα.2.2.2.1, hOα.2.2.2.2, hmk_diff⟩

end dowker_space
