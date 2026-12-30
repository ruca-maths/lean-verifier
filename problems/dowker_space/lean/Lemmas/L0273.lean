import dowker_space.Statements.L0273
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0264
import dowker_space.Lemmas.L0267
import dowker_space.Lemmas.L0268
import Mathlib.Topology.Homeomorph

namespace dowker_space

universe u

namespace L0273Proof

/-! ### Basic properties of `CountablyParacompactSpace` and subspaces -/

private lemma cp_of_isEmpty (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] :
    CountablyParacompactSpace Y := by
  intro V _ _
  refine ⟨PEmpty.{u + 1}, PEmpty.elim, ?_, ?_, ?_, ?_⟩
  · intro b
    exact PEmpty.elim b
  · ext y
    exact isEmptyElim y
  · intro y
    exact isEmptyElim y
  · intro b
    exact PEmpty.elim b

private lemma cp_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : CountablyParacompactSpace X) : CountablyParacompactSpace Y := by
  intro V hVopen hVcov
  have hpre_open : ∀ n : ℕ, IsOpen (e ⁻¹' V n) := fun n => (hVopen n).preimage e.continuous
  have hpre_cov : (⋃ n : ℕ, e ⁻¹' V n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : e x ∈ (⋃ n : ℕ, V n) := by
      rw [hVcov]
      trivial
    exact Set.mem_iUnion.mp hx
  obtain ⟨β, W, hWopen, hWcov, hWlf, hWref⟩ := hX (fun n => e ⁻¹' V n) hpre_open hpre_cov
  refine ⟨β, fun b => e.symm ⁻¹' W b, ?_, ?_, ?_, ?_⟩
  · intro b
    exact (hWopen b).preimage e.symm.continuous
  · ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hy : e.symm y ∈ (⋃ b : β, W b) := by
      rw [hWcov]
      trivial
    exact Set.mem_iUnion.mp hy
  · intro y
    obtain ⟨U, hU_nhds, hU_fin⟩ := hWlf (e.symm y)
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
    refine hU_fin.subset ?_
    intro b hb
    rcases hb with ⟨z, hzW, hzU⟩
    exact ⟨e.symm z, hzW, hzU⟩
  · intro b
    obtain ⟨n, hn⟩ := hWref b
    refine ⟨n, ?_⟩
    intro y hy
    have hmem : e (e.symm y) ∈ V n := hn hy
    simpa only [Homeomorph.apply_symm_apply] using hmem

private lemma isClosed_subtype_val_image {X : Type u} [TopologicalSpace X] {W : Set X}
    (hW : IsClosed W) {K : Set ↥W} (hK : IsClosed K) :
    IsClosed ((Subtype.val : ↥W → X) '' K) := by
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.mp hK
  have heq : (Subtype.val : ↥W → X) '' (Subtype.val ⁻¹' C) = C ∩ W := by
    ext x
    constructor
    · rintro ⟨⟨y, hyW⟩, hyC, rfl⟩
      exact ⟨hyC, hyW⟩
    · rintro ⟨hxC, hxW⟩
      exact ⟨⟨x, hxW⟩, hxC, rfl⟩
  rw [heq]
  exact hC.inter hW

private lemma isOpen_subtype_val_image {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {G : Set ↥U} (hG : IsOpen G) :
    IsOpen ((Subtype.val : ↥U → X) '' G) := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hG
  have heq : (Subtype.val : ↥U → X) '' (Subtype.val ⁻¹' W) = W ∩ U := by
    ext x
    constructor
    · rintro ⟨⟨y, hyU⟩, hyW, rfl⟩
      exact ⟨hyW, hyU⟩
    · rintro ⟨hxW, hxU⟩
      exact ⟨⟨x, hxU⟩, hxW, rfl⟩
  rw [heq]
  exact hW.inter hU

private def homeomorphSubtypeImage {X : Type u} [TopologicalSpace X]
    (W : Set X) (K : Set ↥W) :
    ↥K ≃ₜ ↥((Subtype.val : ↥W → X) '' K) where
  toFun q := ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩
  invFun p :=
    let hy : ∃ y : ↥W, y ∈ K ∧ y.1 = p.1 := p.2
    ⟨⟨p.1, by
        rcases hy with ⟨⟨z, hzW⟩, _, hzp⟩
        exact hzp ▸ hzW⟩, by
      rcases hy with ⟨⟨z, hzW⟩, hzK, hzp⟩
      have heq : (⟨p.1, by exact hzp ▸ hzW⟩ : ↥W) = ⟨z, hzW⟩ := by
        apply Subtype.ext
        exact hzp.symm
      exact heq ▸ hzK⟩
  left_inv q := by
    ext
    rfl
  right_inv p := by
    ext
    rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

private lemma dense_preimage_of_subset_closure {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) (hB : B ⊆ closure A) :
    Dense ((Subtype.val : ↥B → X) ⁻¹' A) := by
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  obtain ⟨O, hOopen, rfl⟩ := isOpen_induced_iff.mp hVopen
  obtain ⟨⟨x, hxB⟩, hxO⟩ := hVne
  have hxcl : x ∈ closure A := hB hxB
  obtain ⟨y, hyO, hyA⟩ := (mem_closure_iff.mp hxcl) O hOopen hxO
  exact ⟨⟨y, hAB hyA⟩, hyO, hyA⟩

/-! ### Basic properties of `L0268.IsFirstCountableAt` and `L0268.nfDeriv` -/

private lemma isFirstCountableAt_subtype {X : Type u} [TopologicalSpace X] {A : Set X}
    {a : ↥A} (ha : L0268.IsFirstCountableAt X a.1) :
    L0268.IsFirstCountableAt ↥A a := by
  obtain ⟨B, hB, hBref⟩ := ha
  refine ⟨fun n => (Subtype.val : ↥A → X) ⁻¹' B n, ?_, ?_⟩
  · intro n
    exact ⟨(hB n).1.preimage continuous_subtype_val, (hB n).2⟩
  · intro V hVopen haV
    obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.mp hVopen
    obtain ⟨n, hn⟩ := hBref W hWopen haV
    exact ⟨n, Set.preimage_mono hn⟩

private lemma isFirstCountableAt_of_isOpen_subtype {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {a : ↥U} (ha : L0268.IsFirstCountableAt ↥U a) :
    L0268.IsFirstCountableAt X a.1 := by
  obtain ⟨B, hB, hBref⟩ := ha
  refine ⟨fun n => (Subtype.val : ↥U → X) '' B n, ?_, ?_⟩
  · intro n
    exact ⟨isOpen_subtype_val_image hU (hB n).1, ⟨a, (hB n).2, rfl⟩⟩
  · intro V hVopen haV
    obtain ⟨n, hn⟩ := hBref ((Subtype.val : ↥U → X) ⁻¹' V)
      (hVopen.preimage continuous_subtype_val) haV
    refine ⟨n, ?_⟩
    rintro _ ⟨y, hyB, rfl⟩
    exact hn hyB

private lemma isOpen_firstCountableOpenUnion (Y : Type u) [TopologicalSpace Y] :
    IsOpen (L0273.firstCountableOpenUnion Y) := by
  exact isOpen_sUnion (fun _ hU => hU.1)

private lemma isFirstCountableSpace_firstCountableOpenUnion (Y : Type u) [TopologicalSpace Y] :
    L0268.IsFirstCountableSpace ↥(L0273.firstCountableOpenUnion Y) := by
  intro y
  obtain ⟨U, ⟨hUopen, hUfc⟩, hyU⟩ := y.2
  have hy_fc_Y : L0268.IsFirstCountableAt Y y.1 :=
    isFirstCountableAt_of_isOpen_subtype hUopen (hUfc ⟨y.1, hyU⟩)
  exact isFirstCountableAt_subtype hy_fc_Y

private lemma nfDeriv_zero (X : Type u) [TopologicalSpace X] :
    L0268.nfDeriv X 0 = Set.univ := by
  unfold L0268.nfDeriv
  rw [Ordinal.limitRecOn_zero]

private lemma nfDeriv_succ (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    L0268.nfDeriv X (Order.succ α) =
      (Subtype.val : ↥(L0268.nfDeriv X α) → X) ''
        closure { y : ↥(L0268.nfDeriv X α) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv X α) y } := by
  unfold L0268.nfDeriv
  rw [Ordinal.limitRecOn_succ]

private lemma nfDeriv_limit (X : Type u) [TopologicalSpace X] {α : Ordinal.{u}}
    (hα : Ordinal.IsLimit α) :
    L0268.nfDeriv X α = ⋂ (β : Ordinal.{u}) (_ : β < α), L0268.nfDeriv X β := by
  unfold L0268.nfDeriv
  exact Ordinal.limitRecOn_limit α _ _ _ hα

private lemma nfDeriv_isClosed (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    IsClosed (L0268.nfDeriv X α) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [nfDeriv_zero]
    exact isClosed_univ
  · intro β ih
    rw [nfDeriv_succ]
    exact isClosed_subtype_val_image ih isClosed_closure
  · intro γ hlim ih
    rw [nfDeriv_limit X hlim]
    exact isClosed_iInter (fun β => isClosed_iInter (fun hβ => ih β hβ))

private lemma nfDeriv_one_eq_closure (Y : Type u) [TopologicalSpace Y] :
    L0268.nfDeriv Y 1 = closure { y : Y | ¬ L0268.IsFirstCountableAt Y y } := by
  have h1 : (1 : Ordinal.{u}) = Order.succ 0 := by
    rw [← Ordinal.add_one_eq_succ, zero_add]
  rw [h1, nfDeriv_succ]
  have h0 : L0268.nfDeriv Y 0 = Set.univ := nfDeriv_zero Y
  ext x
  constructor
  · rintro ⟨⟨y, hy0⟩, hycl, rfl⟩
    let e : ↥(L0268.nfDeriv Y 0) ≃ₜ Y :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, by rw [h0]; trivial⟩
        left_inv := fun z => by ext; rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id (fun z => by rw [h0]; exact Set.mem_univ z) }
    have hmap : e '' { z : ↥(L0268.nfDeriv Y 0) |
        ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv Y 0) z } ⊆
        { z : Y | ¬ L0268.IsFirstCountableAt Y z } := by
      rintro _ ⟨z, hz, rfl⟩
      intro hfc
      exact hz (isFirstCountableAt_subtype hfc)
    exact closure_mono hmap (image_closure_subset_closure_image e.continuous ⟨⟨y, hy0⟩, hycl, rfl⟩)
  · intro hxcl
    let e : Y ≃ₜ ↥(L0268.nfDeriv Y 0) :=
      { toFun := fun z => ⟨z, by rw [h0]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun z => by ext; rfl
        continuous_toFun := Continuous.subtype_mk continuous_id (fun z => by rw [h0]; exact Set.mem_univ z)
        continuous_invFun := continuous_subtype_val }
    refine ⟨e x, ?_, rfl⟩
    have hmap : e '' { z : Y | ¬ L0268.IsFirstCountableAt Y z } ⊆
        { z : ↥(L0268.nfDeriv Y 0) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv Y 0) z } := by
      rintro _ ⟨z, hz, rfl⟩
      intro hfc
      exact hz (isFirstCountableAt_of_isOpen_subtype (by rw [h0]; exact isOpen_univ) hfc)
    exact closure_mono hmap (image_closure_subset_closure_image e.continuous ⟨x, hxcl, rfl⟩)

private lemma firstCountableOpenUnion_eq_compl_nfDeriv_one (Y : Type u) [TopologicalSpace Y] :
    L0273.firstCountableOpenUnion Y = (L0268.nfDeriv Y 1)ᶜ := by
  rw [nfDeriv_one_eq_closure]
  ext y
  constructor
  · rintro ⟨U, ⟨hUopen, hUfc⟩, hyU⟩ hcl
    obtain ⟨z, hzU, hznotfc⟩ :=
      (mem_closure_iff.mp hcl) U hUopen hyU
    exact hznotfc (isFirstCountableAt_of_isOpen_subtype hUopen (hUfc ⟨z, hzU⟩))
  · intro hy
    refine ⟨(closure { z : Y | ¬ L0268.IsFirstCountableAt Y z })ᶜ, ⟨isClosed_closure.isOpen_compl, ?_⟩, hy⟩
    intro z
    have hz_not_mem : z.1 ∉ { w : Y | ¬ L0268.IsFirstCountableAt Y w } :=
      fun h => z.2 (subset_closure h)
    have hz_fc : L0268.IsFirstCountableAt Y z.1 := not_not.mp hz_not_mem
    exact isFirstCountableAt_subtype hz_fc

private lemma nfDeriv_succ_eq_image_one (Y : Type u) [TopologicalSpace Y] (α : Ordinal.{u}) :
    L0268.nfDeriv Y (Order.succ α) =
      (Subtype.val : ↥(L0268.nfDeriv Y α) → Y) '' L0268.nfDeriv ↥(L0268.nfDeriv Y α) 1 := by
  rw [nfDeriv_succ, nfDeriv_one_eq_closure]

private lemma nfDeriv_subtype_subset {X : Type u} [TopologicalSpace X] (W : Set X)
    (α : Ordinal.{u}) :
    (Subtype.val : ↥W → X) '' L0268.nfDeriv ↥W α ⊆ L0268.nfDeriv X α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [nfDeriv_zero, nfDeriv_zero]
    exact Set.subset_univ _
  · intro β ih
    rw [nfDeriv_succ, nfDeriv_succ]
    rintro _ ⟨_, ⟨y, hycl, rfl⟩, rfl⟩
    let g : ↥(L0268.nfDeriv ↥W β) → ↥(L0268.nfDeriv X β) :=
      fun z => ⟨z.1.1, ih ⟨z.1, z.2, rfl⟩⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hg_map :
        g '' { z : ↥(L0268.nfDeriv ↥W β) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W β) z } ⊆
        { z : ↥(L0268.nfDeriv X β) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv X β) z } := by
      rintro _ ⟨z, hz, rfl⟩
      intro hfc
      apply hz
      obtain ⟨B, hB, hBref⟩ := hfc
      refine ⟨fun n => g ⁻¹' B n, ?_, ?_⟩
      · intro n
        exact ⟨(hB n).1.preimage hg_cont, (hB n).2⟩
      · intro V hVopen hzV
        obtain ⟨V₁, hV₁open, rfl⟩ := isOpen_induced_iff.mp hVopen
        obtain ⟨V₂, hV₂open, rfl⟩ := isOpen_induced_iff.mp hV₁open
        obtain ⟨n, hn⟩ := hBref ((Subtype.val : ↥(L0268.nfDeriv X β) → X) ⁻¹' V₂)
          (hV₂open.preimage continuous_subtype_val) hzV
        exact ⟨n, fun w hw => hn hw⟩
    refine ⟨g y, ?_, rfl⟩
    exact closure_mono hg_map (image_closure_subset_closure_image hg_cont ⟨y, hycl, rfl⟩)
  · intro γ hlim ih
    rw [nfDeriv_limit ↥W hlim, nfDeriv_limit X hlim]
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_iInter] at hw ⊢
    intro β hβγ
    exact ih β hβγ ⟨w, hw β hβγ, rfl⟩

private lemma exists_succ_of_not_mem_nfDeriv (Y : Type u) [TopologicalSpace Y]
    {y : Y} {γ : Ordinal.{u}} :
    y ∉ L0268.nfDeriv Y γ →
    ∃ α : Ordinal.{u}, α < γ ∧ y ∈ L0268.nfDeriv Y α ∧ y ∉ L0268.nfDeriv Y (Order.succ α) := by
  refine Ordinal.limitRecOn γ ?_ ?_ ?_
  · intro hy
    exfalso
    exact hy (by rw [nfDeriv_zero]; trivial)
  · intro α ih hy
    by_cases hα : y ∈ L0268.nfDeriv Y α
    · exact ⟨α, Order.lt_succ α, hα, hy⟩
    · obtain ⟨β, hβα, hβin, hβout⟩ := ih hα
      exact ⟨β, lt_trans hβα (Order.lt_succ α), hβin, hβout⟩
  · intro α hlim ih hy
    by_contra hall
    apply hy
    rw [nfDeriv_limit Y hlim]
    simp only [Set.mem_iInter]
    intro β hβα
    by_contra hβ
    obtain ⟨δ, hδβ, hδin, hδout⟩ := ih β hβα hβ
    exact hall ⟨δ, lt_trans hδβ hβα, hδin, hδout⟩

/-! ### Cardinal and ordinal helpers -/

private lemma countable_Iio_of_lt_aleph_one_ord {γ : Ordinal.{u}}
    (hγ : γ < (Cardinal.aleph.{u} 1).ord) : Countable (Set.Iio γ) := by
  have hcard : γ.card < Cardinal.aleph.{u} 1 := Cardinal.lt_ord.mp hγ
  have hsucc : Cardinal.aleph.{u} 1 = Order.succ Cardinal.aleph0 := by
    rw [show (1 : Ordinal.{u}) = Order.succ 0 by rw [← Ordinal.add_one_eq_succ, zero_add],
      Cardinal.aleph_succ, Cardinal.aleph_zero]
  have hle : γ.card ≤ Cardinal.aleph0 := Order.lt_succ_iff.mp (hsucc ▸ hcard)
  have hcnt_of_le : ∀ o : Ordinal.{u}, o.card ≤ Cardinal.aleph0 → Countable (Set.Iio o) := by
    intro o
    refine Ordinal.inductionOn o ?_
    intro α r _ hle'
    rw [Ordinal.card_type] at hle'
    have hcnt : Countable α := Cardinal.mk_le_aleph0_iff.mp hle'
    obtain ⟨g, hg⟩ := hcnt.exists_injective_nat
    refine ⟨⟨fun x => g (Classical.choose (Ordinal.typein_surj r x.2)), ?_⟩⟩
    intro x y hxy
    have h1 : Classical.choose (Ordinal.typein_surj r x.2) =
        Classical.choose (Ordinal.typein_surj r y.2) := hg hxy
    have h2 : Ordinal.typein r (Classical.choose (Ordinal.typein_surj r x.2)) =
        Ordinal.typein r (Classical.choose (Ordinal.typein_surj r y.2)) :=
      congrArg (Ordinal.typein r) h1
    rw [Classical.choose_spec (Ordinal.typein_surj r x.2),
      Classical.choose_spec (Ordinal.typein_surj r y.2)] at h2
    exact Subtype.ext h2
  exact hcnt_of_le γ hle

private lemma aleph_one_lt_aleph_two : Cardinal.aleph.{u} 1 < Cardinal.aleph.{u} 2 := by
  have hsucc : Cardinal.aleph.{u} 2 = Order.succ (Cardinal.aleph.{u} 1) := by
    rw [show (2 : Ordinal.{u}) = Order.succ 1 by
      rw [← Ordinal.add_one_eq_succ, one_add_one_eq_two], Cardinal.aleph_succ]
  rw [hsucc]
  exact Order.lt_succ _

private lemma aleph_two_le_of_not_le_aleph_one {c : Cardinal.{u}}
    (h : ¬ c ≤ Cardinal.aleph.{u} 1) : Cardinal.aleph.{u} 2 ≤ c := by
  have hlt : Cardinal.aleph.{u} 1 < c := lt_of_not_ge h
  have hsucc : Cardinal.aleph.{u} 2 = Order.succ (Cardinal.aleph.{u} 1) := by
    rw [show (2 : Ordinal.{u}) = Order.succ 1 by
      rw [← Ordinal.add_one_eq_succ, one_add_one_eq_two], Cardinal.aleph_succ]
  rw [hsucc]
  exact Order.succ_le_iff.mpr hlt

/-! ### Character helpers -/

private lemma exists_nhdBasis_mk_eq_char (Y : Type u) [TopologicalSpace Y] (y : Y) :
    ∃ B : Set (Set Y), L0273.IsNhdBasis Y y B ∧ Cardinal.mk ↥B = L0273.char Y y := by
  have hne : { c : Cardinal.{u} |
      ∃ B : Set (Set Y), L0273.IsNhdBasis Y y B ∧ Cardinal.mk ↥B = c }.Nonempty := by
    refine ⟨Cardinal.mk ↥({ U : Set Y | IsOpen U ∧ y ∈ U }),
      { U : Set Y | IsOpen U ∧ y ∈ U }, ?_, rfl⟩
    exact ⟨fun _ h => h, fun V hV hyV => ⟨V, ⟨hV, hyV⟩, Set.Subset.rfl⟩⟩
  exact csInf_mem hne

private lemma char_subtype_le {X : Type u} [TopologicalSpace X] {Y : Set X} (y : ↥Y) :
    L0273.char ↥Y y ≤ L0273.char X y.1 := by
  obtain ⟨BX, hBX_basis, hBX_mk⟩ := exists_nhdBasis_mk_eq_char X y.1
  let f : ↥BX → Set ↥Y := fun U => (Subtype.val : ↥Y → X) ⁻¹' U.1
  let BY : Set (Set ↥Y) := Set.range f
  have hBY_basis : L0273.IsNhdBasis ↥Y y BY := by
    constructor
    · rintro _ ⟨U, rfl⟩
      exact ⟨(hBX_basis.1 U.1 U.2).1.preimage continuous_subtype_val,
        (hBX_basis.1 U.1 U.2).2⟩
    · intro V hVopen hyV
      obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.mp hVopen
      obtain ⟨U, hUBX, hUW⟩ := hBX_basis.2 W hWopen hyV
      exact ⟨f ⟨U, hUBX⟩, ⟨⟨U, hUBX⟩, rfl⟩, Set.preimage_mono hUW⟩
  have hle_mk : Cardinal.mk ↥BY ≤ Cardinal.mk ↥BX :=
    Cardinal.mk_le_of_surjective (f := fun U : ↥BX => (⟨f U, ⟨U, rfl⟩⟩ : ↥BY))
      (by rintro ⟨_, U, rfl⟩; exact ⟨U, rfl⟩)
  calc
    L0273.char ↥Y y ≤ Cardinal.mk ↥BY :=
      csInf_le (OrderBot.bddBelow _) ⟨BY, hBY_basis, rfl⟩
    _ ≤ Cardinal.mk ↥BX := hle_mk
    _ = L0273.char X y.1 := hBX_mk

private lemma char_le_char_subtype_of_mem_open {X : Type u} [TopologicalSpace X]
    {Z O : Set X} (hOopen : IsOpen O) (hOZ : O ⊆ Z) {x : ↥Z} (hxO : x.1 ∈ O) :
    L0273.char X x.1 ≤ L0273.char ↥Z x := by
  obtain ⟨BZ, hBZ_basis, hBZ_mk⟩ := exists_nhdBasis_mk_eq_char ↥Z x
  let f : ↥BZ → Set X :=
    fun U => (Subtype.val : ↥Z → X) '' (U.1 ∩ (Subtype.val : ↥Z → X) ⁻¹' O)
  let BX : Set (Set X) := Set.range f
  have hBX_basis : L0273.IsNhdBasis X x.1 BX := by
    constructor
    · rintro _ ⟨U, rfl⟩
      obtain ⟨G, hGopen, hGU⟩ := isOpen_induced_iff.mp (hBZ_basis.1 U.1 U.2).1
      have heq : f U = G ∩ O := by
        ext z
        constructor
        · rintro ⟨⟨w, hwZ⟩, ⟨hwU, hwO⟩, rfl⟩
          have hwG : w ∈ G := by
            rw [← hGU] at hwU
            exact hwU
          exact ⟨hwG, hwO⟩
        · rintro ⟨hzG, hzO⟩
          refine ⟨⟨z, hOZ hzO⟩, ⟨?_, hzO⟩, rfl⟩
          rw [← hGU]
          exact hzG
      refine ⟨?_, ⟨x, ⟨(hBZ_basis.1 U.1 U.2).2, hxO⟩, rfl⟩⟩
      rw [heq]
      exact hGopen.inter hOopen
    · intro V hVopen hxV
      obtain ⟨U, hUBZ, hUV⟩ := hBZ_basis.2 ((Subtype.val : ↥Z → X) ⁻¹' V)
        (hVopen.preimage continuous_subtype_val) hxV
      refine ⟨f ⟨U, hUBZ⟩, ⟨⟨U, hUBZ⟩, rfl⟩, ?_⟩
      rintro _ ⟨w, ⟨hwU, _⟩, rfl⟩
      exact hUV hwU
  have hle_mk : Cardinal.mk ↥BX ≤ Cardinal.mk ↥BZ :=
    Cardinal.mk_le_of_surjective (f := fun U : ↥BZ => (⟨f U, ⟨U, rfl⟩⟩ : ↥BX))
      (by rintro ⟨_, U, rfl⟩; exact ⟨U, rfl⟩)
  calc
    L0273.char X x.1 ≤ Cardinal.mk ↥BX :=
      csInf_le (OrderBot.bddBelow _) ⟨BX, hBX_basis, rfl⟩
    _ ≤ Cardinal.mk ↥BZ := hle_mk
    _ = L0273.char ↥Z x := hBZ_mk

private lemma homeomorph_isOpen_image {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} (hs : IsOpen s) : IsOpen (e '' s) := by
  have heq : e '' s = e.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  rw [heq]
  exact hs.preimage e.symm.continuous

/-! ### Part 1 and Part 2 -/

private lemma part1 (X : Type u) [TopologicalSpace X]
    (hX : IsDowkerSpace X)
    (lam : Ordinal.{u})
    (hlam_cp : CountablyParacompactSpace ↥(L0268.nfDeriv X lam))
    (hmin_lt : L0273.minProperDerivRank X lam < (Cardinal.aleph 1).ord) :
    ∃ W' : Set X,
      W' ∈ L0273.WCal X lam ∧
      Dense (L0273.firstCountableOpenUnion ↥W') ∧
      IsOpen (L0273.firstCountableOpenUnion ↥W') ∧
      L0268.IsFirstCountableSpace ↥(L0273.firstCountableOpenUnion ↥W') := by
  haveI : T4Space X := hX.1
  haveI : NormalSpace X := inferInstance
  -- Step 1: `WCal X lam` is nonempty via `L0268.1`.
  have hWCal_ne : (L0273.WCal X lam).Nonempty := by
    by_contra hemp
    have hall : ∀ K : Set X, IsClosed K → L0268.nfDeriv X lam ∩ K = ∅ →
        CountablyParacompactSpace ↥K := by
      intro K hKclosed hdisj
      by_contra hKnotcp
      have hKT4 : T4Space ↥K := ((L0002.{u} X K hKclosed).2.2) hX.1
      have hKdisj : K ∩ L0268.nfDeriv X lam = ∅ := by
        rw [Set.inter_comm]
        exact hdisj
      exact hemp ⟨K, hKclosed, ⟨hKT4, hKnotcp⟩, hKdisj⟩
    exact hX.2 ((L0268.{u}).1 X (L0268.nfDeriv X lam) (nfDeriv_isClosed X lam) hlam_cp hall)
  -- Step 2: Pick `W₀ ∈ WCal X lam` attaining `γ = minProperDerivRank X lam`.
  let γ : Ordinal.{u} := L0273.minProperDerivRank X lam
  have himg_ne : (L0273.properDerivRank X lam '' L0273.WCal X lam).Nonempty :=
    hWCal_ne.image _
  obtain ⟨W₀, hW₀_mem, hW₀_rank⟩ := csInf_mem himg_ne
  rcases hW₀_mem with ⟨hW₀_closed, hW₀_dowker, hW₀_disj⟩
  -- Step 3: `properDerivRank X lam W₀` belongs to its defining set.
  have hrank_set_ne : { α : Ordinal.{u} |
      α ≤ lam ∧ CountablyParacompactSpace ↥(L0268.nfDeriv ↥W₀ α) }.Nonempty := by
    refine ⟨lam, le_rfl, ?_⟩
    have hemp_lam : IsEmpty ↥(L0268.nfDeriv ↥W₀ lam) := by
      constructor
      rintro ⟨⟨x, hxW₀⟩, hxn⟩
      have hx_deriv : x ∈ L0268.nfDeriv X lam :=
        nfDeriv_subtype_subset W₀ lam ⟨⟨x, hxW₀⟩, hxn, rfl⟩
      have : x ∈ W₀ ∩ L0268.nfDeriv X lam := ⟨hxW₀, hx_deriv⟩
      rw [hW₀_disj] at this
      exact this
    exact cp_of_isEmpty _
  have hW₀_rank_eq : L0273.properDerivRank X lam W₀ = γ := hW₀_rank
  have hγ_cp : CountablyParacompactSpace ↥(L0268.nfDeriv ↥W₀ γ) := by
    have hmem : L0273.properDerivRank X lam W₀ ≤ lam ∧
        CountablyParacompactSpace ↥(L0268.nfDeriv ↥W₀ (L0273.properDerivRank X lam W₀)) :=
      csInf_mem hrank_set_ne
    rw [hW₀_rank_eq] at hmem
    exact hmem.2
  -- Step 4: `0 < γ`, so `Set.Iio γ` is nonempty and countable, yielding a surjection `ℕ → Set.Iio γ`.
  have hγ_pos : 0 < γ := by
    by_contra hnotpos
    have hγ0 : γ = 0 := le_antisymm (le_of_not_gt hnotpos) (Ordinal.zero_le γ)
    rw [hγ0] at hγ_cp
    have e0 : ↥(L0268.nfDeriv ↥W₀ 0) ≃ₜ ↥W₀ :=
      { toFun := Subtype.val
        invFun := fun y => ⟨y, by rw [nfDeriv_zero]; exact Set.mem_univ y⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id (fun y => by rw [nfDeriv_zero]; exact Set.mem_univ y) }
    exact hW₀_dowker.2 (cp_of_homeomorph e0 hγ_cp)
  have hIio_cnt : Countable ↥(Set.Iio γ) := countable_Iio_of_lt_aleph_one_ord hmin_lt
  obtain ⟨g, hg⟩ := hIio_cnt.exists_injective_nat
  classical
  let f : ℕ → ↥(Set.Iio γ) := fun n =>
    if h : ∃ x : ↥(Set.Iio γ), g x = n then Classical.choose h else ⟨0, hγ_pos⟩
  have hf_surj : Function.Surjective f := by
    intro x
    refine ⟨g x, ?_⟩
    have hex : ∃ y : ↥(Set.Iio γ), g y = g x := ⟨x, rfl⟩
    change (if h : ∃ y : ↥(Set.Iio γ), g y = g x then Classical.choose h else ⟨0, hγ_pos⟩) = x
    rw [dif_pos hex]
    exact hg (Classical.choose_spec hex)
  -- Step 5: Build the countable closed cover `K` of `↥W₀`.
  let C : Ordinal.{u} → Set ↥W₀ := fun α =>
    (Subtype.val : ↥(L0268.nfDeriv ↥W₀ α) → ↥W₀) ''
      closure (L0273.firstCountableOpenUnion ↥(L0268.nfDeriv ↥W₀ α))
  let Cstar : Set ↥W₀ := L0268.nfDeriv ↥W₀ γ
  let K : ℕ → Set ↥W₀ := fun n =>
    match n with
    | 0 => Cstar
    | m + 1 => C (f m).1
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := by
    intro n
    cases n with
    | zero => exact nfDeriv_isClosed ↥W₀ γ
    | succ m =>
      exact isClosed_subtype_val_image (nfDeriv_isClosed ↥W₀ (f m).1) isClosed_closure
  have hK_cov : (⋃ n : ℕ, K n) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ Cstar
    · exact ⟨0, hy⟩
    · obtain ⟨α, hαγ, hyα, hy_not_succ⟩ := exists_succ_of_not_mem_nfDeriv ↥W₀ hy
      obtain ⟨m, hm⟩ := hf_surj ⟨α, hαγ⟩
      have hm_eq : (f m).1 = α := congrArg Subtype.val hm
      refine ⟨m + 1, ?_⟩
      change y ∈ C (f m).1
      rw [hm_eq]
      have hnot_one : (⟨y, hyα⟩ : ↥(L0268.nfDeriv ↥W₀ α)) ∉
          L0268.nfDeriv ↥(L0268.nfDeriv ↥W₀ α) 1 := by
        intro hone
        apply hy_not_succ
        rw [nfDeriv_succ_eq_image_one]
        exact ⟨⟨y, hyα⟩, hone, rfl⟩
      have hmem_U : (⟨y, hyα⟩ : ↥(L0268.nfDeriv ↥W₀ α)) ∈
          L0273.firstCountableOpenUnion ↥(L0268.nfDeriv ↥W₀ α) := by
        rw [firstCountableOpenUnion_eq_compl_nfDeriv_one]
        exact hnot_one
      exact ⟨⟨y, hyα⟩, subset_closure hmem_U, rfl⟩
  -- Step 6: By `L0267.1`, some `K n` fails to be countably paracompact; it cannot be `K 0`.
  haveI : T4Space ↥W₀ := hW₀_dowker.1
  haveI : NormalSpace ↥W₀ := inferInstance
  have hnot_all_cp : ¬ ∀ n : ℕ, CountablyParacompactSpace ↥(K n) := by
    intro hall_cp
    exact hW₀_dowker.2 ((L0267.{u}).1 ↥W₀ inferInstance K hK_closed hK_cov hall_cp)
  obtain ⟨n, hn_not_cp⟩ : ∃ n : ℕ, ¬ CountablyParacompactSpace ↥(K n) :=
    Classical.not_forall.mp hnot_all_cp
  cases n with
  | zero =>
    exact absurd hγ_cp hn_not_cp
  | succ m =>
    let α : Ordinal.{u} := (f m).1
    let U : Set ↥(L0268.nfDeriv ↥W₀ α) :=
      L0273.firstCountableOpenUnion ↥(L0268.nfDeriv ↥W₀ α)
    let W' : Set X := (Subtype.val : ↥W₀ → X) '' C α
    have hW'_closed : IsClosed W' :=
      isClosed_subtype_val_image hW₀_closed (hK_closed (m + 1))
    have hW'_T4 : T4Space ↥W' := ((L0002.{u} X W' hW'_closed).2.2) hX.1
    have e1 : ↥(C α) ≃ₜ ↥W' := homeomorphSubtypeImage W₀ (C α)
    have hW'_not_cp : ¬ CountablyParacompactSpace ↥W' :=
      fun hcp => hn_not_cp (cp_of_homeomorph e1.symm hcp)
    have hW'_disj : W' ∩ L0268.nfDeriv X lam = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨y, _, rfl⟩, hxlam⟩
      have : y.1 ∈ W₀ ∩ L0268.nfDeriv X lam := ⟨y.2, hxlam⟩
      rw [hW₀_disj] at this
      exact this
    -- Step 7: Show `firstCountableOpenUnion ↥W'` is dense in `↥W'`.
    let e2 : ↥(closure U) ≃ₜ ↥(C α) :=
      homeomorphSubtypeImage (L0268.nfDeriv ↥W₀ α) (closure U)
    let e : ↥(closure U) ≃ₜ ↥W' := e2.trans e1
    let V : Set ↥(closure U) :=
      (Subtype.val : ↥(closure U) → ↥(L0268.nfDeriv ↥W₀ α)) ⁻¹' U
    have hV_dense : Dense V := dense_preimage_of_subset_closure subset_closure Set.Subset.rfl
    have heV_dense : Dense (e '' V) := by
      rw [dense_iff_inter_open]
      intro G hGopen hGne
      obtain ⟨p, hpG⟩ := hGne
      have hpre_open : IsOpen (e ⁻¹' G) := hGopen.preimage e.continuous
      have hpre_ne : (e ⁻¹' G).Nonempty :=
        ⟨e.symm p, by simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hpG⟩
      obtain ⟨q, hqG, hqV⟩ := (dense_iff_inter_open.mp hV_dense) (e ⁻¹' G) hpre_open hpre_ne
      exact ⟨e q, hqG, ⟨q, hqV, rfl⟩⟩
    have heV_sub : e '' V ⊆ L0273.firstCountableOpenUnion ↥W' := by
      have heV_open : IsOpen (e '' V) := by
        have hV_open : IsOpen V :=
          (isOpen_firstCountableOpenUnion _).preimage continuous_subtype_val
        exact homeomorph_isOpen_image e hV_open
      have heV_fc : L0268.IsFirstCountableSpace ↥(e '' V) := by
        intro p
        obtain ⟨q, hqV, hqp⟩ := p.2
        have hq_fc_cl : L0268.IsFirstCountableAt ↥(closure U) q := by
          have hq_fc_U : L0268.IsFirstCountableAt ↥U ⟨q.1, hqV⟩ :=
            isFirstCountableSpace_firstCountableOpenUnion _ ⟨q.1, hqV⟩
          have hq_fc_amb : L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W₀ α) q.1 :=
            isFirstCountableAt_of_isOpen_subtype (isOpen_firstCountableOpenUnion _) hq_fc_U
          exact isFirstCountableAt_subtype hq_fc_amb
        have hp_fc_W' : L0268.IsFirstCountableAt ↥W' p.1 := by
          obtain ⟨B, hB, hBref⟩ := hq_fc_cl
          refine ⟨fun n => e '' B n, ?_, ?_⟩
          · intro n
            exact ⟨homeomorph_isOpen_image e (hB n).1, ⟨q, (hB n).2, hqp⟩⟩
          · intro G hGopen hpG
            obtain ⟨n, hn⟩ := hBref (e ⁻¹' G) (hGopen.preimage e.continuous) (by
              change e q ∈ G
              rw [hqp]
              exact hpG)
            refine ⟨n, ?_⟩
            rintro _ ⟨r, hrB, rfl⟩
            exact hn hrB
        exact isFirstCountableAt_subtype hp_fc_W'
      intro p hp
      exact ⟨e '' V, ⟨heV_open, heV_fc⟩, hp⟩
    refine ⟨W', ⟨hW'_closed, ⟨hW'_T4, hW'_not_cp⟩, hW'_disj⟩, ?_, ?_, ?_⟩
    · exact Dense.mono heV_sub heV_dense
    · exact isOpen_firstCountableOpenUnion ↥W'
    · exact isFirstCountableSpace_firstCountableOpenUnion ↥W'

private lemma part2 (X : Type u) [TopologicalSpace X]
    (hX : IsDowkerSpace X)
    (hDense : ∀ W : Set X,
      IsClosed W →
      Dense { x : ↥W | L0273.char ↥W x ≤ Cardinal.aleph 1 } →
      CountablyParacompactSpace ↥W) :
    ∃ Z : Set X,
      IsClosed Z ∧
      IsDowkerSpace ↥Z ∧
      Dense { x : ↥Z | Cardinal.aleph 2 ≤ L0273.char ↥Z x } ∧
      ¬ ∃ V : Set ↥Z, IsOpen V ∧ V.Nonempty ∧
        ∀ x ∈ V, L0273.char ↥Z x ≤ Cardinal.aleph 1 := by
  haveI : T4Space X := hX.1
  haveI : NormalSpace X := inferInstance
  let A : Set X := { x : X | L0273.char X x ≤ Cardinal.aleph 1 }
  let B : Set X := closure A
  let Z : Set X := (interior B)ᶜ
  have hB_closed : IsClosed B := isClosed_closure
  have hZ_closed : IsClosed Z := isClosed_compl_iff.mpr isOpen_interior
  have hBZ_cov : B ∪ Z = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ B
    · exact Or.inl hx
    · exact Or.inr (fun hxint => hx (interior_subset hxint))
  -- `B` is countably paracompact by `hDense`.
  have hB_cp : CountablyParacompactSpace ↥B := by
    apply hDense B hB_closed
    have hA_dense_B : Dense ((Subtype.val : ↥B → X) ⁻¹' A) :=
      dense_preimage_of_subset_closure subset_closure Set.Subset.rfl
    refine hA_dense_B.mono ?_
    intro y hy
    exact le_trans (char_subtype_le y) hy
  -- `Z` is a closed Dowker subspace via `L0264` and `L0002`.
  have hZ_T4 : T4Space ↥Z := ((L0002.{u} X Z hZ_closed).2.2) hX.1
  have hZ_not_cp : ¬ CountablyParacompactSpace ↥Z := by
    intro hZ_cp
    exact hX.2 (L0264.{u} X B Z inferInstance hB_closed hZ_closed hBZ_cov hB_cp hZ_cp)
  -- `Bᶜ` is dense in `Z` and every point of `Bᶜ` has character `≥ ℵ₂` in `↥Z`.
  have hBc_sub_Z : Bᶜ ⊆ Z := fun x hx hxint => hx (interior_subset hxint)
  have hBc_dense_Z : Dense ((Subtype.val : ↥Z → X) ⁻¹' Bᶜ) := by
    rw [dense_iff_inter_open]
    intro V hVopen hVne
    obtain ⟨O, hOopen, rfl⟩ := isOpen_induced_iff.mp hVopen
    obtain ⟨⟨x, hxZ⟩, hxO⟩ := hVne
    have hO_not_sub : ¬ O ⊆ B := fun hsub => hxZ (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hOopen.mem_nhds hxO) hsub))
    obtain ⟨y, hyO, hyB⟩ := Set.not_subset.mp hO_not_sub
    exact ⟨⟨y, hBc_sub_Z hyB⟩, hyO, hyB⟩
  have hD_dense : Dense { x : ↥Z | Cardinal.aleph 2 ≤ L0273.char ↥Z x } := by
    refine hBc_dense_Z.mono ?_
    intro x hxBc
    have hx_not_A : ¬ L0273.char X x.1 ≤ Cardinal.aleph 1 :=
      fun hxA => hxBc (subset_closure hxA)
    have hchar_ge : Cardinal.aleph 2 ≤ L0273.char X x.1 :=
      aleph_two_le_of_not_le_aleph_one hx_not_A
    exact le_trans hchar_ge
      (char_le_char_subtype_of_mem_open hB_closed.isOpen_compl hBc_sub_Z hxBc)
  have hno_open : ¬ ∃ V : Set ↥Z, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, L0273.char ↥Z x ≤ Cardinal.aleph 1 := by
    rintro ⟨V, hVopen, hVne, hVle⟩
    obtain ⟨x, hxV, hxge⟩ :=
      (dense_iff_inter_open.mp hD_dense) V hVopen hVne
    exact not_lt_of_ge (le_trans hxge (hVle x hxV)) aleph_one_lt_aleph_two
  exact ⟨Z, hZ_closed, ⟨hZ_T4, hZ_not_cp⟩, hD_dense, hno_open⟩

end L0273Proof

theorem L0273 : L0273.Stmt.{u} :=
  ⟨L0273Proof.part1.{u}, L0273Proof.part2.{u}⟩

end dowker_space
