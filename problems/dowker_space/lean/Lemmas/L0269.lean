import Mathlib.Topology.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph
import Mathlib.SetTheory.Cardinal.Aleph
import dowker_space.Defs
import dowker_space.Statements.L0269
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0261
import dowker_space.Lemmas.L0267
import dowker_space.Lemmas.L0268

set_option autoImplicit false

namespace dowker_space

universe u

/-! ### 補助補題：基数・同相輸送・閉部分空間 -/

private lemma eq_aleph_one_of_le_of_not_le_aleph0 {c : Cardinal.{u}}
    (hle : c ≤ Cardinal.aleph 1) (hgt : ¬ c ≤ Cardinal.aleph0) :
    c = Cardinal.aleph 1 := by
  have h1 : Cardinal.aleph (1 : Ordinal.{u}) = Order.succ (Cardinal.aleph0 : Cardinal.{u}) := by
    have hs : (1 : Ordinal.{u}) = Order.succ (0 : Ordinal.{u}) := (Ordinal.succ_zero).symm
    rw [hs, Cardinal.aleph_succ, Cardinal.aleph_zero]
  by_contra hne
  have hlt : c < Cardinal.aleph 1 := lt_of_le_of_ne hle hne
  rw [h1, Order.lt_succ_iff] at hlt
  exact hgt hlt

private lemma antitone_le {X : Type u} {F : ℕ → Set X}
    (hanti : ∀ n : ℕ, F (n + 1) ⊆ F n) {m n : ℕ} (h : m ≤ n) :
    F n ⊆ F m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact Set.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Set.Subset.rfl
    · exact (hanti k).trans (ih (Nat.le_of_lt_succ hlt))

private def subtypePreimageHomeomorph {X : Type u} [TopologicalSpace X]
    (B A : Set X) (hAB : A ⊆ B) :
    ↥((Subtype.val : ↥B → X) ⁻¹' A) ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hAB y.2⟩, y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def subtypeImageHomeomorph {X : Type u} [TopologicalSpace X]
    (B : Set X) (t : Set ↥B) :
    ↥t ≃ₜ ↥((Subtype.val : ↥B → X) '' t) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨⟨y.1, by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2⟩,
     by
       rcases y.2 with ⟨z, hz1, hz2⟩
       have hz : (⟨y.1, hz2 ▸ z.2⟩ : ↥B) = z := Subtype.ext hz2.symm
       rw [hz]
       exact hz1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x => ⟨x.1, x.2, rfl⟩)
  continuous_invFun := by
    have hB : Continuous (fun y : ↥((Subtype.val : ↥B → X) '' t) =>
        (⟨y.1, by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2⟩ : ↥B)) :=
      continuous_subtype_val.subtype_mk
        (fun y => by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2)
    exact hB.subtype_mk (fun y => by
      rcases y.2 with ⟨z, hz1, hz2⟩
      have hz : (⟨y.1, hz2 ▸ z.2⟩ : ↥B) = z := Subtype.ext hz2.symm
      rw [hz]
      exact hz1)

private lemma isClosed_image_subtypeVal {X : Type u} [TopologicalSpace X]
    {K : Set X} {S : Set ↥K} (hKclosed : IsClosed K) (hSclosed : IsClosed S) :
    IsClosed ((Subtype.val : ↥K → X) '' S) := by
  rcases isClosed_induced_iff.mp hSclosed with ⟨F, hFclosed, hFeq⟩
  have h : (Subtype.val : ↥K → X) '' S = K ∩ F := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rw [← hFeq] at hy
      exact hy
    · rintro ⟨hxK, hxF⟩
      exact ⟨⟨x, hxK⟩, by rw [← hFeq]; exact hxF, rfl⟩
  rw [h]
  exact hKclosed.inter hFclosed

private theorem isOpen_singleton_iff_discrete {X : Type u} [TopologicalSpace X] :
    (∀ a : X, IsOpen ({a} : Set X)) ↔ DiscreteTopology X := by
  constructor
  · intro h
    refine ⟨TopologicalSpace.ext_iff.mpr fun s => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    have hs : s = ⋃ a ∈ s, ({a} : Set X) := by ext x; simp
    rw [hs]
    exact isOpen_biUnion fun a _ => h a
  · intro h a
    exact (TopologicalSpace.ext_iff.mp h.eq_bot {a}).mpr trivial

private lemma discreteTopology_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : DiscreteTopology X) : DiscreteTopology Y := by
  rw [← isOpen_singleton_iff_discrete] at hX
  rw [← isOpen_singleton_iff_discrete]
  intro y
  have h : e '' {e.symm y} = {y} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_singleton_iff.mp hw]
      exact e.apply_symm_apply y
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨e.symm y, Set.mem_singleton _, e.apply_symm_apply y⟩
  rw [← h]
  exact e.isOpenMap _ (hX (e.symm y))

private lemma t1Space_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [T1Space X] : T1Space Y :=
  ⟨fun y => by
    have h : e '' {e.symm y} = {y} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Set.mem_singleton_iff.mp hw]
        exact e.apply_symm_apply y
      · intro hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨e.symm y, Set.mem_singleton _, e.apply_symm_apply y⟩
    rw [← h]
    exact e.isClosedMap _ isClosed_singleton⟩

private lemma normalSpace_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [NormalSpace X] : NormalSpace Y := by
  refine ⟨fun s t hs ht hst => ?_⟩
  have hdisj : Disjoint (e ⁻¹' s) (e ⁻¹' t) := hst.preimage e
  rcases normal_separation (hs.preimage e.continuous) (ht.preimage e.continuous) hdisj with
    ⟨u, v, hu, hv, hsu, htv, huv⟩
  refine ⟨e '' u, e '' v, e.isOpenMap _ hu, e.isOpenMap _ hv, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨e.symm y, hsu (by show e (e.symm y) ∈ s; rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩
  · intro y hy
    exact ⟨e.symm y, htv (by show e (e.symm y) ∈ t; rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩
  · rw [Set.disjoint_left] at huv ⊢
    intro y hy1 hy2
    rcases hy1 with ⟨x1, hx1, rfl⟩
    rcases hy2 with ⟨x2, hx2, hx2eq⟩
    exact huv hx1 (e.injective hx2eq ▸ hx2)

private lemma t4Space_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [T4Space X] : T4Space Y := by
  haveI : T1Space Y := t1Space_of_homeomorph e
  haveI : NormalSpace Y := normalSpace_of_homeomorph e
  exact ⟨⟩

private lemma countablyParacompactSpace_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : CountablyParacompactSpace X) : CountablyParacompactSpace Y := by
  intro V hVopen hVuniv
  have hpre_univ : (⋃ n : ℕ, e ⁻¹' V n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : e x ∈ ⋃ n : ℕ, V n := by rw [hVuniv]; exact Set.mem_univ _
    exact Set.mem_iUnion.mp hx
  rcases hX (fun n => e ⁻¹' V n) (fun n => (hVopen n).preimage e.continuous) hpre_univ with
    ⟨β, W, hWopen, hWuniv, hWlf, hWref⟩
  refine ⟨β, fun b => e '' W b,
    fun b => e.isOpenMap _ (hWopen b), ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hy : e.symm y ∈ ⋃ b : β, W b := by rw [hWuniv]; exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hy with ⟨b, hb⟩
    exact ⟨b, e.symm y, hb, e.apply_symm_apply y⟩
  · intro y
    rcases hWlf (e.symm y) with ⟨T, hTnhds, hTfin⟩
    refine ⟨e '' T, ?_, ?_⟩
    · rw [mem_nhds_iff] at hTnhds ⊢
      rcases hTnhds with ⟨O, hOT, hOopen, hOmem⟩
      exact ⟨e '' O, Set.image_mono hOT, e.isOpenMap _ hOopen,
        ⟨e.symm y, hOmem, e.apply_symm_apply y⟩⟩
    · refine hTfin.subset ?_
      intro b hb
      rcases hb with ⟨z, hzW, hzT⟩
      rcases hzW with ⟨w1, hw1, rfl⟩
      rcases hzT with ⟨w2, hw2, hw⟩
      exact ⟨w1, hw1, (e.injective hw) ▸ hw2⟩
  · intro b
    rcases hWref b with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hn hx

private lemma isDowkerSpace_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : IsDowkerSpace X) : IsDowkerSpace Y := by
  rcases hX with ⟨hT4, hNCP⟩
  haveI : T4Space X := hT4
  refine ⟨t4Space_of_homeomorph e, ?_⟩
  intro hYcp
  exact hNCP (countablyParacompactSpace_of_homeomorph e.symm hYcp)

private lemma isFirstCountableSpace_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : L0269.IsFirstCountableSpace X) : L0269.IsFirstCountableSpace Y := by
  intro y
  rcases hX (e.symm y) with ⟨B, hBopen, hBbase⟩
  refine ⟨fun j => e '' B j, ?_, ?_⟩
  · intro j
    exact ⟨e.isOpenMap _ (hBopen j).1, ⟨e.symm y, (hBopen j).2, e.apply_symm_apply y⟩⟩
  · intro V hVopen hyV
    have hpre_open : IsOpen (e ⁻¹' V) := hVopen.preimage e.continuous
    have hpre_mem : e.symm y ∈ e ⁻¹' V := by
      show e (e.symm y) ∈ V
      rwa [e.apply_symm_apply]
    rcases hBbase (e ⁻¹' V) hpre_open hpre_mem with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    exact hj hw

private lemma isFirstCountableSpace_of_subset {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) (hB : L0269.IsFirstCountableSpace ↥B) :
    L0269.IsFirstCountableSpace ↥A := by
  intro a
  rcases hB ⟨a.1, hAB a.2⟩ with ⟨C, hCopen, hCbase⟩
  let incl : ↥A → ↥B := fun x => ⟨x.1, hAB x.2⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨fun j => incl ⁻¹' C j, ?_, ?_⟩
  · intro j
    exact ⟨(hCopen j).1.preimage hincl, (hCopen j).2⟩
  · intro V hVopen haV
    rcases isOpen_induced_iff.mp hVopen with ⟨U, hUopen, hUeq⟩
    let VB : Set ↥B := (Subtype.val : ↥B → X) ⁻¹' U
    have hVBopen : IsOpen VB := hUopen.preimage continuous_subtype_val
    have haVB : (⟨a.1, hAB a.2⟩ : ↥B) ∈ VB := by
      change a.1 ∈ U
      have : a ∈ (Subtype.val : ↥A → X) ⁻¹' U := hUeq.symm ▸ haV
      exact this
    rcases hCbase VB hVBopen haVB with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    intro x hx
    rw [← hUeq]
    exact hj hx

private lemma isOmega1CwH_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : L0269.IsOmega1CwH X) : L0269.IsOmega1CwH Y := by
  intro D hDclosed hDdisc hDcard
  let D' : Set X := e ⁻¹' D
  have hD'closed : IsClosed D' := hDclosed.preimage e.continuous
  let eD : ↥D' ≃ₜ ↥D :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y =>
        ⟨e.symm y.1, by show e (e.symm y.1) ∈ D; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.2)
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun x => by
          show e (e.symm x.1) ∈ D
          rw [e.apply_symm_apply]
          exact x.2) }
  have hD'disc : DiscreteTopology ↥D' := discreteTopology_of_homeomorph eD.symm hDdisc
  have hD'card : Cardinal.mk ↥D' ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_congr eD.toEquiv]
    exact hDcard
  rcases hX D' hD'closed hD'disc hD'card with ⟨U, hU, hpair⟩
  refine ⟨fun y => e '' U (eD.symm y), ?_, ?_⟩
  · intro y
    refine ⟨e.isOpenMap _ (hU (eD.symm y)).1, ?_⟩
    exact ⟨(eD.symm y).1, (hU (eD.symm y)).2, e.apply_symm_apply y.1⟩
  · intro y1 y2 hne
    have hne' : eD.symm y1 ≠ eD.symm y2 := fun h => hne (eD.symm.injective h)
    have hdisj := hpair hne'
    dsimp only at hdisj ⊢
    rw [Set.disjoint_left] at hdisj ⊢
    intro z hz1 hz2
    rcases hz1 with ⟨x1, hx1, rfl⟩
    rcases hz2 with ⟨x2, hx2, hx2eq⟩
    exact hdisj hx1 (e.injective hx2eq ▸ hx2)

/-! ### S1–S2: 閉離散部分集合の遺伝性 -/

private lemma isClosed_and_discrete_of_subset {X : Type u} [TopologicalSpace X]
    {D S : Set X} (hDclosed : IsClosed D) (hDdisc : DiscreteTopology ↥D) (hSD : S ⊆ D) :
    IsClosed S ∧ DiscreteTopology ↥S := by
  have hDopen_sing : ∀ d : ↥D, IsOpen ({d} : Set ↥D) :=
    isOpen_singleton_iff_discrete.mpr hDdisc
  have hS_in_D_closed : IsClosed ((Subtype.val : ↥D → X) ⁻¹' S) := by
    have hcomp_open : IsOpen (((Subtype.val : ↥D → X) ⁻¹' S)ᶜ) := by
      rw [isOpen_iff_forall_mem_open]
      intro d hd
      exact ⟨{d}, fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]; exact hd, hDopen_sing d, Set.mem_singleton d⟩
    exact isOpen_compl_iff.mp hcomp_open
  have hSclosed : IsClosed S := by
    rcases isClosed_induced_iff.mp hS_in_D_closed with ⟨F, hFclosed, hFeq⟩
    have hSeq : S = D ∩ F := by
      ext x
      constructor
      · intro hx
        refine ⟨hSD hx, ?_⟩
        have : (⟨x, hSD hx⟩ : ↥D) ∈ (Subtype.val : ↥D → X) ⁻¹' S := hx
        rw [← hFeq] at this
        exact this
      · rintro ⟨hxD, hxF⟩
        have : (⟨x, hxD⟩ : ↥D) ∈ (Subtype.val : ↥D → X) ⁻¹' F := hxF
        rw [hFeq] at this
        exact this
    rw [hSeq]
    exact hDclosed.inter hFclosed
  have hSdisc : DiscreteTopology ↥S := by
    rw [← isOpen_singleton_iff_discrete]
    intro s
    have hd_open : IsOpen ({(⟨s.1, hSD s.2⟩ : ↥D)} : Set ↥D) := hDopen_sing ⟨s.1, hSD s.2⟩
    rcases isOpen_induced_iff.mp hd_open with ⟨U, hUopen, hUeq⟩
    rw [isOpen_induced_iff]
    refine ⟨U, hUopen, ?_⟩
    ext t
    have hmem : t.1 ∈ U ↔ (⟨t.1, hSD t.2⟩ : ↥D) ∈ (Subtype.val : ↥D → X) ⁻¹' U := Iff.rfl
    change t.1 ∈ U ↔ t = s
    rw [hmem, hUeq]
    constructor
    · intro h
      have h' : (⟨t.1, hSD t.2⟩ : ↥D) = ⟨s.1, hSD s.2⟩ := Set.mem_singleton_iff.mp h
      exact Subtype.ext (congrArg (Subtype.val : ↥D → X) h')
    · intro h
      subst h
      exact Set.mem_singleton _
  exact ⟨hSclosed, hSdisc⟩

/-! ### S3: T4 空間の可算閉離散部分集合の開分離 -/

private lemma separate_countable_closed_discrete {X : Type u} [TopologicalSpace X]
    [T4Space X] {C : Set X}
    (hCclosed : IsClosed C) (hCdisc : DiscreteTopology ↥C) (hCcnt : C.Countable) :
    ∃ U : ↥C → Set X,
      (∀ x : ↥C, IsOpen (U x) ∧ (x : X) ∈ U x) ∧
      Pairwise (fun x y => Disjoint (U x) (U y)) := by
  haveI : Countable ↥C := hCcnt.to_subtype
  rcases Countable.exists_injective_nat ↥C with ⟨f, hf⟩
  let A : ℕ → Set X := fun n => {x : X | ∃ c : ↥C, c.1 = x ∧ f c = n}
  let B : ℕ → Set X := fun n => {x : X | ∃ c : ↥C, c.1 = x ∧ n < f c}
  have hAclosed : ∀ n : ℕ, IsClosed (A n) := fun n =>
    (isClosed_and_discrete_of_subset hCclosed hCdisc (by
      rintro x ⟨c, rfl, _⟩; exact c.2)).1
  have hBclosed : ∀ n : ℕ, IsClosed (B n) := fun n =>
    (isClosed_and_discrete_of_subset hCclosed hCdisc (by
      rintro x ⟨c, rfl, _⟩; exact c.2)).1
  have hABdisj : ∀ n : ℕ, Disjoint (A n) (B n) := fun n => by
    rw [Set.disjoint_left]
    rintro x ⟨c1, hc1eq, hfc1⟩ ⟨c2, hc2eq, hfc2⟩
    have hc : c1 = c2 := Subtype.ext (hc1eq.trans hc2eq.symm)
    subst hc
    exact Nat.lt_irrefl n (hfc1 ▸ hfc2)
  have hsep : ∀ n : ℕ, ∃ (u v : Set X),
      IsOpen u ∧ IsOpen v ∧ A n ⊆ u ∧ B n ⊆ v ∧ Disjoint u v := fun n =>
    normal_separation (hAclosed n) (hBclosed n) (hABdisj n)
  let U' : ℕ → Set X := fun n => Classical.choose (hsep n)
  let V' : ℕ → Set X := fun n => Classical.choose (Classical.choose_spec (hsep n))
  have hspec : ∀ n : ℕ,
      IsOpen (U' n) ∧ IsOpen (V' n) ∧ A n ⊆ U' n ∧ B n ⊆ V' n ∧ Disjoint (U' n) (V' n) :=
    fun n => Classical.choose_spec (Classical.choose_spec (hsep n))
  let H : ℕ → Set X := Nat.rec Set.univ (fun n hn => V' n ∩ hn)
  have hHopen : ∀ n : ℕ, IsOpen (H n) := by
    intro n
    induction n with
    | zero => exact isOpen_univ
    | succ k ih => exact (hspec k).2.1.inter ih
  have hHanti : ∀ n : ℕ, H (n + 1) ⊆ H n := fun _ => Set.inter_subset_right
  have hHmem : ∀ (n : ℕ) (c : ↥C), n ≤ f c → c.1 ∈ H n := by
    intro n c
    induction n with
    | zero => intro _; exact Set.mem_univ _
    | succ k ih =>
      intro hk
      refine ⟨(hspec k).2.2.2.1 ⟨c, rfl, Nat.lt_of_succ_le hk⟩, ih (Nat.le_of_succ_le hk)⟩
  refine ⟨fun c => U' (f c) ∩ H (f c), ?_, ?_⟩
  · intro c
    refine ⟨(hspec (f c)).1.inter (hHopen (f c)), ?_⟩
    exact ⟨(hspec (f c)).2.2.1 ⟨c, rfl, rfl⟩, hHmem (f c) c (le_refl _)⟩
  · intro c1 c2 hne
    have hfne : f c1 ≠ f c2 := fun h => hne (hf h)
    rcases lt_or_gt_of_ne hfne with hlt | hgt
    · have hsub : H (f c2) ⊆ V' (f c1) :=
        (antitone_le hHanti (Nat.succ_le_of_lt hlt)).trans Set.inter_subset_left
      exact (hspec (f c1)).2.2.2.2.mono Set.inter_subset_left (Set.inter_subset_right.trans hsub)
    · have hsub : H (f c1) ⊆ V' (f c2) :=
        (antitone_le hHanti (Nat.succ_le_of_lt hgt)).trans Set.inter_subset_left
      exact ((hspec (f c2)).2.2.2.2.mono Set.inter_subset_left (Set.inter_subset_right.trans hsub)).symm

/-! ### S4–S6: 結論1（Concl1） -/

private lemma s4_closed_firstCountable_cp {M : Type u} [TopologicalSpace M]
    {Ms : ℕ → Set M} (hH : L0269.Hyp M Ms)
    {Z : Set M} (hZclosed : IsClosed Z) (hZfc : L0269.IsFirstCountableSpace ↥Z) :
    CountablyParacompactSpace ↥Z := by
  haveI : T4Space M := hH.1.1
  have hT4Z : T4Space ↥Z := (L0002.{u} M Z hZclosed).2.2 inferInstance
  by_contra hnotcp
  exact hH.2.2.2.1 Z hZclosed ⟨hT4Z, hnotcp⟩ hZfc

private lemma concl1_of_hyp {M : Type u} [TopologicalSpace M]
    {Ms : ℕ → Set M} (hH : L0269.Hyp M Ms) : L0269.Concl1 M Ms := by
  rcases hH with ⟨hDowker, hCard, hNotCwH, hNotFC, hMs0, hMsAnti, hMsClosed, hMsDowker, hMsInter, hLFC⟩
  have hHfull : L0269.Hyp M Ms :=
    ⟨hDowker, hCard, hNotCwH, hNotFC, hMs0, hMsAnti, hMsClosed, hMsDowker, hMsInter, hLFC⟩
  haveI : T4Space M := hDowker.1
  have hS5 : ∀ n : ℕ, ∀ K : Set M, IsClosed K → K ⊆ (Ms n)ᶜ → CountablyParacompactSpace ↥K := by
    intro n
    induction n with
    | zero =>
      intro K _ hKsub
      have hKempty : K = ∅ := by
        rw [hMs0, Set.compl_univ] at hKsub
        exact Set.subset_empty_iff.mp hKsub
      subst hKempty
      haveI : T4Space ↥(∅ : Set M) := (L0002.{u} M ∅ isClosed_empty).2.2 inferInstance
      haveI : Countable ↥(∅ : Set M) := Set.countable_empty.to_subtype
      exact L0261.{u} ↥(∅ : Set M) (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    | succ k ih =>
      intro K hKclosed hKsub
      haveI : NormalSpace ↥K := (L0002.{u} M K hKclosed).2.1 inferInstance
      let Z : Set ↥K := (Subtype.val : ↥K → M) ⁻¹' Ms k
      have hZclosed : IsClosed Z := (hMsClosed k).preimage continuous_subtype_val
      let ZM : Set M := K ∩ Ms k
      have hZMclosed : IsClosed ZM := hKclosed.inter (hMsClosed k)
      have hZMsubL : ZM ⊆ Ms k \ Ms (k + 1) := fun _ ⟨hxK, hxM⟩ => ⟨hxM, hKsub hxK⟩
      have hZMcp : CountablyParacompactSpace ↥ZM :=
        s4_closed_firstCountable_cp hHfull hZMclosed
          (isFirstCountableSpace_of_subset hZMsubL (hLFC k))
      have hZeq : Z = (Subtype.val : ↥K → M) ⁻¹' ZM := by
        ext x; exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
      have hZcp : CountablyParacompactSpace ↥Z := by
        rw [hZeq]
        exact countablyParacompactSpace_of_homeomorph
          (subtypePreimageHomeomorph K ZM Set.inter_subset_left).symm hZMcp
      have hcomp : ∀ K' : Set ↥K, IsClosed K' → Z ∩ K' = ∅ → CountablyParacompactSpace ↥K' := by
        intro K' hK'closed hdisj
        let K'M : Set M := (Subtype.val : ↥K → M) '' K'
        have hK'Msub : K'M ⊆ (Ms k)ᶜ := by
          rintro x ⟨y, hy, rfl⟩ hxM
          have hyin : y ∈ Z ∩ K' := ⟨hxM, hy⟩
          rw [hdisj] at hyin
          exact hyin
        exact countablyParacompactSpace_of_homeomorph
          (subtypeImageHomeomorph K K').symm
          (ih K'M (isClosed_image_subtypeVal hKclosed hK'closed) hK'Msub)
      exact (L0268.{u}).1 ↥K Z hZclosed hZcp hcomp
  refine ⟨hS5, hMsClosed, hMsAnti, hMsInter, ?_⟩
  intro U hUopen hUsub hinter
  let K : ℕ → Set M := fun n => (U n)ᶜ
  have hKclosed : ∀ n : ℕ, IsClosed (K n) := fun n => (hUopen n).isClosed_compl
  have hKuniv : (⋃ n : ℕ, K n) = Set.univ := by
    rw [← Set.compl_iInter, hinter, Set.compl_empty]
  have hKcp : ∀ n : ℕ, CountablyParacompactSpace ↥(K n) := fun n =>
    hS5 n (K n) (hKclosed n) (Set.compl_subset_compl.mpr (hUsub n))
  exact hDowker.2 ((L0267.{u}).1 M inferInstance K hKclosed hKuniv hKcp)

/-! ### S7: 尾部の仮定継承 -/

private lemma hyp_tail {M : Type u} [TopologicalSpace M]
    {Ms : ℕ → Set M} (hH : L0269.Hyp M Ms) (n0 : ℕ) :
    let M' := ↥(Ms n0)
    let Ms' : ℕ → Set M' := fun k => (Subtype.val : M' → M) ⁻¹' Ms (n0 + k)
    L0269.Hyp M' Ms' := by
  rcases hH with ⟨_, hCard, hNotCwH, hNotFC, _, hMsAnti, hMsClosed, hMsDowker, hMsInter, hLFC⟩
  intro M' Ms'
  have hM'D : IsDowkerSpace M' := hMsDowker n0
  have hM'card : Cardinal.mk M' = Cardinal.aleph 1 := by
    have hle : Cardinal.mk M' ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans hCard.le
    have hgt : ¬ Cardinal.mk M' ≤ Cardinal.aleph0 := by
      intro hle0
      haveI : T4Space M' := hM'D.1
      exact hM'D.2 (L0261.{u} M' hle0)
    exact eq_aleph_one_of_le_of_not_le_aleph0 hle hgt
  refine ⟨hM'D, hM'card, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hSclosed hSD hcwh
    let SM : Set M := (Subtype.val : M' → M) '' S
    let e : ↥S ≃ₜ ↥SM := subtypeImageHomeomorph (Ms n0) S
    exact hNotCwH SM (isClosed_image_subtypeVal (hMsClosed n0) hSclosed)
      (isDowkerSpace_of_homeomorph e hSD) (isOmega1CwH_of_homeomorph e hcwh)
  · intro S hSclosed hSD hfc
    let SM : Set M := (Subtype.val : M' → M) '' S
    let e : ↥S ≃ₜ ↥SM := subtypeImageHomeomorph (Ms n0) S
    exact hNotFC SM (isClosed_image_subtypeVal (hMsClosed n0) hSclosed)
      (isDowkerSpace_of_homeomorph e hSD) (isFirstCountableSpace_of_homeomorph e hfc)
  · ext x
    simp only [Ms', Nat.add_zero, Set.mem_preimage, Set.mem_univ, iff_true]
    exact x.2
  · intro k x hx; exact hMsAnti (n0 + k) hx
  · intro k; exact (hMsClosed (n0 + k)).preimage continuous_subtype_val
  · intro k
    have hsub : Ms (n0 + k) ⊆ Ms n0 := antitone_le hMsAnti (Nat.le_add_right n0 k)
    let e : ↥(Ms' k) ≃ₜ ↥(Ms (n0 + k)) := subtypePreimageHomeomorph (Ms n0) (Ms (n0 + k)) hsub
    exact isDowkerSpace_of_homeomorph e.symm (hMsDowker (n0 + k))
  · ext x
    simp only [Ms', Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hall
    push_neg at hall
    have hx_all : x.1 ∈ ⋂ n : ℕ, Ms n := by
      rw [Set.mem_iInter]
      intro n
      by_cases hle : n ≤ n0
      · exact antitone_le hMsAnti hle x.2
      · rw [(Nat.add_sub_of_le (Nat.le_of_not_le hle)).symm]
        exact hall (n - n0)
    rw [hMsInter] at hx_all
    exact hx_all
  · intro k
    have hsub : Ms (n0 + k) \ Ms (n0 + k + 1) ⊆ Ms n0 :=
      Set.diff_subset.trans (antitone_le hMsAnti (Nat.le_add_right n0 k))
    have heq : Ms' k \ Ms' (k + 1) =
        (Subtype.val : M' → M) ⁻¹' (Ms (n0 + k) \ Ms (n0 + k + 1)) := by
      ext x; simp [Ms', Nat.add_assoc]
    rw [heq]
    let e := subtypePreimageHomeomorph (Ms n0) (Ms (n0 + k) \ Ms (n0 + k + 1)) hsub
    exact isFirstCountableSpace_of_homeomorph e.symm (hLFC (n0 + k))

/-! ### S8–S13: 結論2（Concl2） -/

private lemma concl2_of_hyp {M : Type u} [TopologicalSpace M]
    {Ms : ℕ → Set M} (hH : L0269.Hyp M Ms) : L0269.Concl2 M Ms := by
  haveI : T4Space M := hH.1.1
  let L : ℕ → Set M := fun m => Ms m \ Ms (m + 1)
  let Ibad : Set ℕ :=
    {m : ℕ | ¬ L0269.IsGDeltaIn ↥(Ms m) ((Subtype.val : ↥(Ms m) → M) ⁻¹' Ms (m + 1))}
  let Fm : ℕ → Set (Set M) :=
    fun m => {S : Set M | ∃ U : Set M, IsOpen U ∧ Ms (m + 1) ⊆ U ∧ S = U ∩ L m}
  have hS8 : Ibad.Infinite := by
    intro hfin
    rcases hfin.bddAbove with ⟨N, hN⟩
    let n0 : ℕ := N + 1
    have hgd : ∀ r : ℕ, ∃ W : ℕ → Set M,
        (∀ j : ℕ, IsOpen (W j)) ∧
        (∀ j : ℕ, Ms (n0 + r + 1) ⊆ W j) ∧
        (∀ x : M, x ∈ Ms (n0 + r) → (∀ j : ℕ, x ∈ W j) → x ∈ Ms (n0 + r + 1)) := by
      intro r
      have hnot : n0 + r ∉ Ibad := fun hm =>
        Nat.not_succ_le_self N (le_trans (Nat.le_add_right (N + 1) r) (hN hm))
      have hG : L0269.IsGDeltaIn ↥(Ms (n0 + r))
          ((Subtype.val : ↥(Ms (n0 + r)) → M) ⁻¹' Ms (n0 + r + 1)) := by
        by_contra h; exact hnot h
      rcases hG with ⟨U, hUopen, hUeq⟩
      have hlift : ∀ j : ℕ, ∃ W : Set M, IsOpen W ∧ (Subtype.val : ↥(Ms (n0 + r)) → M) ⁻¹' W = U j :=
        fun j => isOpen_induced_iff.mp (hUopen j)
      let W : ℕ → Set M := fun j => Classical.choose (hlift j)
      have hWspec : ∀ j : ℕ, IsOpen (W j) ∧ (Subtype.val : ↥(Ms (n0 + r)) → M) ⁻¹' W j = U j :=
        fun j => Classical.choose_spec (hlift j)
      refine ⟨W, fun j => (hWspec j).1, ?_, ?_⟩
      · intro j x hx
        have hxM : x ∈ Ms (n0 + r) := hH.2.2.2.2.2.1 (n0 + r) hx
        have hmemj : (⟨x, hxM⟩ : ↥(Ms (n0 + r))) ∈ U j :=
          Set.mem_iInter.mp (hUeq ▸ hx) j
        rw [← (hWspec j).2] at hmemj
        exact hmemj
      · intro x hxM hxW
        have hmem : (⟨x, hxM⟩ : ↥(Ms (n0 + r))) ∈ ⋂ i : ℕ, U i := by
          rw [Set.mem_iInter]
          intro j; rw [← (hWspec j).2]; exact hxW j
        rw [← hUeq] at hmem
        exact hmem
    let W : ℕ → ℕ → Set M := fun r => Classical.choose (hgd r)
    have hWspec : ∀ r : ℕ,
        (∀ j : ℕ, IsOpen (W r j)) ∧
        (∀ j : ℕ, Ms (n0 + r + 1) ⊆ W r j) ∧
        (∀ x : M, x ∈ Ms (n0 + r) → (∀ j : ℕ, x ∈ W r j) → x ∈ Ms (n0 + r + 1)) :=
      fun r => Classical.choose_spec (hgd r)
    let M' := ↥(Ms n0)
    let Ms' : ℕ → Set M' := fun k => (Subtype.val : M' → M) ⁻¹' Ms (n0 + k)
    have hH' : L0269.Hyp M' Ms' := hyp_tail hH n0
    have hws' : L0269.IsDowkerWitnessSeq M' Ms' := (concl1_of_hyp hH').2
    let V : ℕ → Set M' :=
      fun k => ⋂ r : Fin k, ⋂ j : Fin k, (Subtype.val : M' → M) ⁻¹' W r.1 j.1
    have hVopen : ∀ k : ℕ, IsOpen (V k) := fun k =>
      isOpen_iInter_of_finite (fun r =>
        isOpen_iInter_of_finite (fun j =>
          ((hWspec r.1).1 j.1).preimage continuous_subtype_val))
    have hVsub : ∀ k : ℕ, Ms' k ⊆ V k := by
      intro k x hx
      rw [Set.mem_iInter]; intro r; rw [Set.mem_iInter]; intro j
      have hrle : n0 + r.1 + 1 ≤ n0 + k := Nat.add_le_add_left (Nat.succ_le_of_lt r.2) n0
      exact (hWspec r.1).2.1 j.1 (antitone_le hH.2.2.2.2.2.1 hrle hx)
    have hVinter : (⋂ k : ℕ, V k) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      by_contra hxall
      push_neg at hxall
      have hxin : ∀ r : ℕ, x.1 ∈ Ms (n0 + r) := by
        intro r
        induction r with
        | zero => simp only [Nat.add_zero]; exact x.2
        | succ r ih =>
          apply (hWspec r).2.2 x.1 ih
          intro j
          let k : ℕ := max r j + 1
          exact Set.mem_iInter.mp
            (Set.mem_iInter.mp (hxall k) ⟨r, Nat.lt_succ_of_le (le_max_left r j)⟩)
            ⟨j, Nat.lt_succ_of_le (le_max_right r j)⟩
      have hmem : x ∈ ⋂ r : ℕ, Ms' r := Set.mem_iInter.mpr hxin
      rw [hH'.2.2.2.2.2.2.2.2.1] at hmem
      exact hmem
    exact hws'.2.2.2 V hVopen hVsub hVinter
  have hS9 : ∀ m ∈ Ibad, (Ms (m + 1) ∩ closure (L m)).Nonempty := by
    intro m hm
    by_contra hempty
    have hne : Ms (m + 1) ∩ closure (L m) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have heq : (Subtype.val : ↥(Ms m) → M) ⁻¹' Ms (m + 1) =
        ⋂ _ : ℕ, (Subtype.val : ↥(Ms m) → M) ⁻¹' (closure (L m))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hx _ hcl
        have : x.1 ∈ Ms (m + 1) ∩ closure (L m) := ⟨hx, hcl⟩
        rw [hne] at this
        exact this
      · intro h
        by_contra hxnot
        exact h 0 (subset_closure ⟨x.2, hxnot⟩)
    exact hm ⟨fun _ => (Subtype.val : ↥(Ms m) → M) ⁻¹' (closure (L m))ᶜ,
      fun _ => isClosed_closure.isOpen_compl.preimage continuous_subtype_val, heq⟩
  refine ⟨hS8, ?_, ?_⟩
  · intro m hm
    have hneA := hS9 m hm
    have hFm_ne : (Fm m).Nonempty :=
      ⟨L m, Set.univ, isOpen_univ, Set.subset_univ _, by rw [Set.univ_inter]⟩
    have hnot_empty : ∅ ∉ Fm m := by
      rintro ⟨U, hUopen, hUsub, hUeq⟩
      rcases hneA with ⟨x, hxM, hxcl⟩
      have hnon : (U ∩ L m).Nonempty := mem_closure_iff.mp hxcl U hUopen (hUsub hxM)
      rw [← hUeq] at hnon
      exact Set.not_nonempty_empty hnon
    have hdir : ∀ S1 ∈ Fm m, ∀ S2 ∈ Fm m, ∃ S3 ∈ Fm m, S3 ⊆ S1 ∩ S2 := by
      rintro S1 ⟨U1, hU1, hsub1, rfl⟩ S2 ⟨U2, hU2, hsub2, rfl⟩
      exact ⟨(U1 ∩ U2) ∩ L m, ⟨U1 ∩ U2, hU1.inter hU2, Set.subset_inter hsub1 hsub2, rfl⟩,
        fun _ ⟨⟨h1, h2⟩, hL⟩ => ⟨⟨h1, hL⟩, ⟨h2, hL⟩⟩⟩
    have hcip : ∀ G : ℕ → Set M, (∀ j : ℕ, G j ∈ Fm m) → (⋂ j : ℕ, G j).Nonempty := by
      intro G hG
      by_contra hempty
      have hinter : (⋂ j : ℕ, G j) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      let U : ℕ → Set M := fun j => Classical.choose (hG j)
      have hUspec : ∀ j : ℕ, IsOpen (U j) ∧ Ms (m + 1) ⊆ U j ∧ G j = U j ∩ L m :=
        fun j => Classical.choose_spec (hG j)
      have heq : (Subtype.val : ↥(Ms m) → M) ⁻¹' Ms (m + 1) =
          ⋂ j : ℕ, (Subtype.val : ↥(Ms m) → M) ⁻¹' U j := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iInter]
        constructor
        · intro hx j; exact (hUspec j).2.1 hx
        · intro hx
          by_contra hxnot
          have hmem : x.1 ∈ ⋂ j : ℕ, G j :=
            Set.mem_iInter.mpr (fun j => (hUspec j).2.2.symm ▸ ⟨hx j, ⟨x.2, hxnot⟩⟩)
          rw [hinter] at hmem
          exact hmem
      exact hm ⟨fun j => (Subtype.val : ↥(Ms m) → M) ⁻¹' U j,
        fun j => (hUspec j).1.preimage continuous_subtype_val, heq⟩
    have hsinter : ⋂₀ Fm m = ∅ := by
      ext y
      simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
      by_contra hall
      push_neg at hall
      have hyL : y ∈ L m := hall (L m) ⟨Set.univ, isOpen_univ, Set.subset_univ _, by rw [Set.univ_inter]⟩
      have hUy_mem : ({y} : Set M)ᶜ ∩ L m ∈ Fm m :=
        ⟨({y} : Set M)ᶜ, isClosed_singleton.isOpen_compl,
         fun _ hz hzy => hyL.2 (Set.mem_singleton_iff.mp hzy ▸ hz), rfl⟩
      exact (hall _ hUy_mem).1 (Set.mem_singleton y)
    exact ⟨hneA, hFm_ne, hnot_empty, hdir, hcip, hsinter⟩
  · intro hct m _ x hx
    rcases hct (L m) x hx.2 with ⟨C, hCsub, hCcnt, hxC⟩
    refine ⟨C, hCsub, hCcnt, hxC, ?_⟩
    intro S hS
    rcases hS with ⟨U, hUopen, hUsub, rfl⟩
    have hSCcnt : ((U ∩ L m) ∩ C).Countable := hCcnt.mono Set.inter_subset_right
    have hSCinf : ((U ∩ L m) ∩ C).Infinite := by
      intro hSCfin
      have hVopen : IsOpen (U ∩ ((U ∩ L m) ∩ C)ᶜ) :=
        hUopen.inter hSCfin.isClosed.isOpen_compl
      have hxV : x ∈ U ∩ ((U ∩ L m) ∩ C)ᶜ :=
        ⟨hUsub hx.1, fun hmem => hmem.1.2.2 hx.1⟩
      rcases mem_closure_iff.mp hxC _ hVopen hxV with ⟨z, ⟨hzU, hznot⟩, hzC⟩
      exact hznot ⟨⟨hzU, hCsub hzC⟩, hzC⟩
    haveI : Countable ↥((U ∩ L m) ∩ C) := hSCcnt.to_subtype
    haveI : Infinite ↥((U ∩ L m) ∩ C) := hSCinf.to_subtype
    exact le_antisymm (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (Cardinal.aleph0_le_mk _)

/-! ### S14–S17: 結論3（Concl3） -/

private lemma concl3_of_hyp {M : Type u} [TopologicalSpace M]
    {Ms : ℕ → Set M} (hH : L0269.Hyp M Ms) : L0269.Concl3 M Ms := by
  rcases hH with ⟨hDowker, hCard, hNotCwH, hNotFC, hMs0, hMsAnti, hMsClosed, hMsDowker, hMsInter, hLFC⟩
  have hHfull : L0269.Hyp M Ms :=
    ⟨hDowker, hCard, hNotCwH, hNotFC, hMs0, hMsAnti, hMsClosed, hMsDowker, hMsInter, hLFC⟩
  haveI : T4Space M := hDowker.1
  have hS5 : ∀ n : ℕ, ∀ K : Set M, IsClosed K → K ⊆ (Ms n)ᶜ → CountablyParacompactSpace ↥K :=
    (concl1_of_hyp hHfull).1
  have hnot_cwh_M : ¬ L0269.IsOmega1CwH M := by
    intro hcwh
    have e : ↥(Set.univ : Set M) ≃ₜ M := Homeomorph.Set.univ M
    exact hNotCwH Set.univ isClosed_univ (isDowkerSpace_of_homeomorph e.symm hDowker)
      (isOmega1CwH_of_homeomorph e.symm hcwh)
  have hexD : ∃ D : Set M,
      IsClosed D ∧ DiscreteTopology ↥D ∧ Cardinal.mk ↥D ≤ Cardinal.aleph 1 ∧
      ¬ ∃ U : ↥D → Set M,
        (∀ x : ↥D, IsOpen (U x) ∧ (x : M) ∈ U x) ∧
        Pairwise (fun x y => Disjoint (U x) (U y)) := by
    by_contra hall; push_neg at hall; exact hnot_cwh_M hall
  rcases hexD with ⟨D, hDclosed, hDdisc, hDcard, hDnosep⟩
  let L : ℕ → Set M := fun n => Ms n \ Ms (n + 1)
  let Dn : ℕ → Set M := fun n => D ∩ L n
  have hDn_cd : ∀ n : ℕ, IsClosed (Dn n) ∧ DiscreteTopology ↥(Dn n) := fun n =>
    isClosed_and_discrete_of_subset hDclosed hDdisc Set.inter_subset_left
  have hpart : ∀ x : M, x ∈ D → ∃ n : ℕ, x ∈ Dn n := by
    intro x hxD
    have hex : ∃ m : ℕ, x ∉ Ms m := by
      by_contra hall; push_neg at hall
      have hmem : x ∈ ⋂ m : ℕ, Ms m := Set.mem_iInter.mpr hall
      rw [hMsInter] at hmem; exact hmem
    classical
    let m : ℕ := Nat.find hex
    have hm_not : x ∉ Ms m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, hMs0] at hm_not; exact hm_not (Set.mem_univ x)
    refine ⟨m - 1, hxD, ?_, ?_⟩
    · by_contra hnot
      exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos) hnot
    · rwa [Nat.sub_add_cancel hm_pos]
  have hstep : ∀ (n : ℕ) (G : Set M), IsOpen G → Ms n ⊆ G →
      ∃ (W G' : Set M),
        IsOpen W ∧ IsOpen G' ∧ Dn n ⊆ W ∧ Ms (n + 1) ⊆ G' ∧
        W ⊆ G ∧ G' ⊆ G ∧ Disjoint W G' := by
    intro n G hGopen hGsub
    have hdisj : Disjoint (Dn n) (Ms (n + 1)) := by
      rw [Set.disjoint_left]; intro x hxDn hxM; exact hxDn.2.2 hxM
    rcases normal_separation (hDn_cd n).1 (hMsClosed (n + 1)) hdisj with
      ⟨W0, G0', hW0, hG0', hDW0, hMG0', hdisj0⟩
    exact ⟨W0 ∩ G, G0' ∩ G, hW0.inter hGopen, hG0'.inter hGopen,
      fun _ hx => ⟨hDW0 hx, hGsub hx.2.1⟩,
      fun _ hx => ⟨hMG0' hx, hGsub (hMsAnti n hx)⟩,
      Set.inter_subset_right, Set.inter_subset_right,
      hdisj0.mono Set.inter_subset_left Set.inter_subset_left⟩
  let Gpair : (n : ℕ) → { G : Set M // IsOpen G ∧ Ms n ⊆ G } :=
    Nat.rec
      ⟨Set.univ, isOpen_univ, by rw [hMs0]⟩
      (fun n p =>
        let h := hstep n p.1 p.2.1 p.2.2
        let G' := Classical.choose (Classical.choose_spec h)
        let hs := Classical.choose_spec (Classical.choose_spec h)
        ⟨G', hs.2.1, hs.2.2.2.1⟩)
  let G : ℕ → Set M := fun n => (Gpair n).1
  let W : ℕ → Set M := fun n => Classical.choose (hstep n (Gpair n).1 (Gpair n).2.1 (Gpair n).2.2)
  have hWspec : ∀ n : ℕ,
      IsOpen (W n) ∧ IsOpen (G (n + 1)) ∧ Dn n ⊆ W n ∧ Ms (n + 1) ⊆ G (n + 1) ∧
      W n ⊆ G n ∧ G (n + 1) ⊆ G n ∧ Disjoint (W n) (G (n + 1)) :=
    fun n => Classical.choose_spec (Classical.choose_spec (hstep n (Gpair n).1 (Gpair n).2.1 (Gpair n).2.2))
  have hWpair : Pairwise (fun m n => Disjoint (W m) (W n)) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : W n ⊆ G (m + 1) :=
        (hWspec n).2.2.2.2.1.trans (antitone_le (fun k => (hWspec k).2.2.2.2.2.1) (Nat.succ_le_of_lt hlt))
      exact (hWspec m).2.2.2.2.2.2.mono Set.Subset.rfl hsub
    · have hsub : W m ⊆ G (n + 1) :=
        (hWspec m).2.2.2.2.1.trans (antitone_le (fun k => (hWspec k).2.2.2.2.2.1) (Nat.succ_le_of_lt hgt))
      exact ((hWspec n).2.2.2.2.2.2.mono Set.Subset.rfl hsub).symm
  have hWcl_sub : ∀ n : ℕ, closure (W n) ⊆ (Ms (n + 1))ᶜ := fun n =>
    (closure_minimal (hWspec n).2.2.2.2.2.2.subset_compl_right (hWspec n).2.1.isClosed_compl).trans
      (Set.compl_subset_compl.mpr (hWspec n).2.2.2.1)
  have hex_n0 : ∃ n0 : ℕ,
      ¬ ∃ U : ↥((Subtype.val : ↥(closure (W n0)) → M) ⁻¹' Dn n0) → Set ↥(closure (W n0)),
        (∀ x, IsOpen (U x) ∧ (x : ↥(closure (W n0))) ∈ U x) ∧
        Pairwise (fun x y => Disjoint (U x) (U y)) := by
    by_contra hall
    push_neg at hall
    have hO_n : ∀ n : ℕ, ∃ O : ↥(Dn n) → Set M,
        (∀ x, IsOpen (O x) ∧ (x : M) ∈ O x ∧ O x ⊆ W n) ∧
        Pairwise (fun x y => Disjoint (O x) (O y)) := by
      intro n
      rcases hall n with ⟨U, hU, hUpair⟩
      let eD : ↥(Dn n) ≃ₜ ↥((Subtype.val : ↥(closure (W n)) → M) ⁻¹' Dn n) :=
        (subtypePreimageHomeomorph (closure (W n)) (Dn n)
          ((hWspec n).2.2.1.trans subset_closure)).symm
      have hlift : ∀ x : ↥(Dn n), ∃ V : Set M, IsOpen V ∧
          (Subtype.val : ↥(closure (W n)) → M) ⁻¹' V = U (eD x) :=
        fun x => isOpen_induced_iff.mp (hU (eD x)).1
      let V : ↥(Dn n) → Set M := fun x => Classical.choose (hlift x)
      have hVspec : ∀ x : ↥(Dn n), IsOpen (V x) ∧
          (Subtype.val : ↥(closure (W n)) → M) ⁻¹' V x = U (eD x) :=
        fun x => Classical.choose_spec (hlift x)
      refine ⟨fun x => V x ∩ W n, ?_, ?_⟩
      · intro x
        refine ⟨(hVspec x).1.inter (hWspec n).1, ⟨?_, (hWspec n).2.2.1 x.2⟩, Set.inter_subset_right⟩
        have hmem := (hU (eD x)).2
        rw [← (hVspec x).2] at hmem; exact hmem
      · intro x y hne
        have hd := hUpair (fun h => hne (eD.injective h))
        dsimp only at hd ⊢
        rw [Set.disjoint_left] at hd ⊢
        intro z hz1 hz2
        have hz1' : (⟨z, subset_closure hz1.2⟩ : ↥(closure (W n))) ∈ U (eD x) := by
          rw [← (hVspec x).2]; exact hz1.1
        have hz2' : (⟨z, subset_closure hz1.2⟩ : ↥(closure (W n))) ∈ U (eD y) := by
          rw [← (hVspec y).2]; exact hz2.1
        exact hd hz1' hz2'
    let O : (n : ℕ) → ↥(Dn n) → Set M := fun n => Classical.choose (hO_n n)
    have hOspec : ∀ n : ℕ,
        (∀ x : ↥(Dn n), IsOpen (O n x) ∧ (x : M) ∈ O n x ∧ O n x ⊆ W n) ∧
        Pairwise (fun x y : ↥(Dn n) => Disjoint (O n x) (O n y)) :=
      fun n => Classical.choose_spec (hO_n n)
    let idx : ↥D → ℕ := fun d => Classical.choose (hpart d.1 d.2)
    have hidx : ∀ d : ↥D, d.1 ∈ Dn (idx d) := fun d => Classical.choose_spec (hpart d.1 d.2)
    apply hDnosep
    refine ⟨fun d => O (idx d) ⟨d.1, hidx d⟩,
      fun d => ⟨((hOspec (idx d)).1 ⟨d.1, hidx d⟩).1, ((hOspec (idx d)).1 ⟨d.1, hidx d⟩).2.1⟩, ?_⟩
    intro d1 d2 hne
    by_cases heq : idx d1 = idx d2
    · have hOeq : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (h1 : d1.1 ∈ Dn k1) (h2 : d2.1 ∈ Dn k2),
          Disjoint (O k1 ⟨d1.1, h1⟩) (O k2 ⟨d2.1, h2⟩) := by
        intro k1 k2 hk h1 h2
        subst hk
        exact (hOspec k1).2 (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↥(Dn k1) → M) h)))
      exact hOeq (idx d1) (idx d2) heq (hidx d1) (hidx d2)
    · exact (hWpair heq).mono
        ((hOspec (idx d1)).1 ⟨d1.1, hidx d1⟩).2.2
        ((hOspec (idx d2)).1 ⟨d2.1, hidx d2⟩).2.2
  rcases hex_n0 with ⟨n0, hnosep0⟩
  let Dcl : Set ↥(closure (W n0)) := (Subtype.val : ↥(closure (W n0)) → M) ⁻¹' Dn n0
  have hcl_cp : CountablyParacompactSpace ↥(closure (W n0)) :=
    hS5 (n0 + 1) (closure (W n0)) isClosed_closure (hWcl_sub n0)
  haveI : T4Space ↥(closure (W n0)) := (L0002.{u} M (closure (W n0)) isClosed_closure).2.2 inferInstance
  let eD : ↥Dcl ≃ₜ ↥(Dn n0) :=
    subtypePreimageHomeomorph (closure (W n0)) (Dn n0) ((hWspec n0).2.2.1.trans subset_closure)
  have hDcl_closed : IsClosed Dcl := (hDn_cd n0).1.preimage continuous_subtype_val
  have hDcl_disc : DiscreteTopology ↥Dcl := discreteTopology_of_homeomorph eD.symm (hDn_cd n0).2
  have hD0_le : Cardinal.mk ↥(Dn n0) ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_le_of_injective
      (f := fun x : ↥(Dn n0) => (⟨x.1, x.2.1⟩ : ↥D))
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥D → M) h))).trans hDcard
  have hDcl_le : Cardinal.mk ↥Dcl ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_congr eD.toEquiv]; exact hD0_le
  have hDcl_gt : ¬ Cardinal.mk ↥Dcl ≤ Cardinal.aleph0 := by
    intro hle0
    have hDcl_cnt : Dcl.Countable := Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle0)
    exact hnosep0 (separate_countable_closed_discrete hDcl_closed hDcl_disc hDcl_cnt)
  have hDcl_card : Cardinal.mk ↥Dcl = Cardinal.aleph 1 :=
    eq_aleph_one_of_le_of_not_le_aleph0 hDcl_le hDcl_gt
  have hD0_card : Cardinal.mk ↥(Dn n0) = Cardinal.aleph 1 := by
    rw [← Cardinal.mk_congr eD.toEquiv]; exact hDcl_card
  exact ⟨n0, W n0, Dn n0, (hWspec n0).1, hWcl_sub n0,
    Set.subset_inter (hWspec n0).2.2.1 Set.inter_subset_right,
    (hDn_cd n0).1, (hDn_cd n0).2, hD0_card,
    ⟨hDcl_closed, hDcl_disc, hDcl_card, hnosep0⟩,
    isClosed_closure, hcl_cp, fun hcwh => hnosep0 (hcwh Dcl hDcl_closed hDcl_disc hDcl_card.le)⟩

/-! ### S18: 主定理 -/

theorem L0269 : L0269.Stmt.{u} := by
  intro M _ Ms hH
  refine ⟨concl1_of_hyp hH, concl2_of_hyp hH, concl3_of_hyp hH, ?_⟩
  intro n0
  have hH' : L0269.Hyp ↥(Ms n0) (fun k => (Subtype.val : ↥(Ms n0) → M) ⁻¹' Ms (n0 + k)) :=
    hyp_tail hH n0
  exact ⟨hH', concl1_of_hyp hH', concl2_of_hyp hH', concl3_of_hyp hH'⟩

end dowker_space
