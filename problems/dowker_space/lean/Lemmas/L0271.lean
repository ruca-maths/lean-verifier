import Mathlib.Topology.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Aleph
import dowker_space.Defs
import dowker_space.Statements.L0271
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0265
import dowker_space.Lemmas.L0267

set_option autoImplicit false

namespace dowker_space

universe u

private noncomputable def homeomorphSubtypeImage
    {Z : Type u} [TopologicalSpace Z] {W : Set Z} (S : Set ↥W) :
    ↥S ≃ₜ ↥((Subtype.val : ↥W → Z) '' S) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec (show x.1.1 ∈ (Subtype.val : ↥W → Z) '' S from ⟨x.1, x.2, rfl⟩)).2
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec y.2).2
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hval : Continuous (fun y : ↥((Subtype.val : ↥W → Z) '' S) => (Classical.choose y.2).1) := by
      have heq : (fun y : ↥((Subtype.val : ↥W → Z) '' S) => (Classical.choose y.2).1) = Subtype.val := by
        funext y
        exact (Classical.choose_spec y.2).2
      rw [heq]
      exact continuous_subtype_val
    exact (hval.subtype_mk _).subtype_mk _

private def homeomorphSubtypePreimage
    {Z : Type u} [TopologicalSpace Z] {W A : Set Z} (hAW : A ⊆ W) :
    ↥((Subtype.val : ↥W → Z) ⁻¹' A) ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hAW y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma countablyParacompactSpace_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [NormalSpace X] [NormalSpace Y]
    (hX : CountablyParacompactSpace X) : CountablyParacompactSpace Y := by
  have hcharX := (L0001.{u} X).1.mp hX
  refine (L0001.{u} Y).1.mpr (fun F hF hAnti hEmpty => ?_)
  have hF' : ∀ n : ℕ, IsClosed (e ⁻¹' F n) := fun n => (hF n).preimage e.continuous
  have hAnti' : Antitone (fun n : ℕ => e ⁻¹' F n) := fun _ _ hmn _ hx => hAnti hmn hx
  have hEmpty' : (⋂ n : ℕ, e ⁻¹' F n) = ∅ := by
    rw [← Set.preimage_iInter, hEmpty, Set.preimage_empty]
  obtain ⟨U', hU'open, hU'sub, hU'empty⟩ := hcharX (fun n => e ⁻¹' F n) hF' hAnti' hEmpty'
  refine ⟨fun n => e.symm ⁻¹' U' n, fun n => (hU'open n).preimage e.symm.continuous, ?_, ?_⟩
  · intro n y hy
    have hy' : e.symm y ∈ e ⁻¹' F n := by
      show e (e.symm y) ∈ F n
      rwa [e.apply_symm_apply]
    exact hU'sub n hy'
  · rw [← Set.preimage_iInter, hU'empty, Set.preimage_empty]

private lemma hasP1_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : L0271.HasP1 X) : L0271.HasP1 Y := by
  intro A B hA hB hAB
  have hA' : IsClosed (e ⁻¹' A) := hA.preimage e.continuous
  have hB' : IsClosed (e ⁻¹' B) := hB.preimage e.continuous
  have hAB' : (e ⁻¹' A) ∩ (e ⁻¹' B) = ∅ := by
    rw [← Set.preimage_inter, hAB, Set.preimage_empty]
  rcases hX (e ⁻¹' A) (e ⁻¹' B) hA' hB' hAB' with hAc | hBc
  · left
    rw [(e.image_preimage A).symm]
    exact hAc.image e
  · right
    rw [(e.image_preimage B).symm]
    exact hBc.image e

private lemma isClosed_image_of_isClosed
    {Z : Type u} [TopologicalSpace Z] {W : Set Z} (hW : IsClosed W)
    {S : Set ↥W} (hS : IsClosed S) :
    IsClosed ((Subtype.val : ↥W → Z) '' S) := by
  rw [isClosed_induced_iff] at hS
  obtain ⟨C, hC, rfl⟩ := hS
  have heq : (Subtype.val : ↥W → Z) '' ((Subtype.val : ↥W → Z) ⁻¹' C) = C ∩ W := by
    ext z
    constructor
    · rintro ⟨⟨x, hxW⟩, hxC, rfl⟩
      exact ⟨hxC, hxW⟩
    · rintro ⟨hzC, hzW⟩
      exact ⟨⟨z, hzW⟩, hzC, rfl⟩
  rw [heq]
  exact hC.inter hW

theorem L0271 : L0271.Stmt.{u} := by
  intro Z _ hT4Z T hTcount hTdense W hWclosed hWdowker hWcard F hFsub hFwitness hnoP1
  haveI : T4Space Z := hT4Z
  -- S1-S2: No closed Dowker subspace of W satisfies P1; apply L0265 to W
  have hnoP1_W : ∀ Y : Set ↥W,
      IsClosed Y →
      IsDowkerSpace ↥Y →
      ¬ (∀ A B : Set ↥Y,
          IsClosed A → IsClosed B → Disjoint A B → A.Countable ∨ B.Countable) := by
    intro Y hYcl hYdowker hP1Y
    let V : Set Z := (Subtype.val : ↥W → Z) '' Y
    have hVsub : V ⊆ W := by
      rintro z ⟨x, _, rfl⟩
      exact x.2
    have hVcl : IsClosed V := isClosed_image_of_isClosed hWclosed hYcl
    let e : ↥Y ≃ₜ ↥V := homeomorphSubtypeImage Y
    have hT4V : T4Space ↥V := (L0002.{u} Z V hVcl).2.2 hT4Z
    haveI : T4Space ↥Y := hYdowker.1
    haveI : T4Space ↥V := hT4V
    have hVdowker : IsDowkerSpace ↥V :=
      ⟨hT4V, fun hCPV => hYdowker.2 (countablyParacompactSpace_of_homeomorph e.symm hCPV)⟩
    have hP1Y' : L0271.HasP1 ↥Y := fun A B hA hB hAB =>
      hP1Y A B hA hB (Set.disjoint_iff_inter_eq_empty.mpr hAB)
    exact hnoP1 V hVsub hVcl hVdowker (hasP1_of_homeomorph e hP1Y')
  obtain ⟨B_W, Y_W, V_W, hB_W_cl, hB_W_card, _hB_W_disj, hY_W_prop, _hY_W_zero, hY_W_anti,
      _hV_W_open, hB_W_sub, hV_W_cl_disj, _hV_W_pair⟩ :=
    L0265.{u} ↥W hWdowker hWcard hnoP1_W
  -- S3-S4: Push B_W, Y_W into Z
  let B : ℕ → Set Z := fun n => (Subtype.val : ↥W → Z) '' B_W n
  let Y : ℕ → Set Z := fun n => (Subtype.val : ↥W → Z) '' Y_W n
  have hB_cl : ∀ n : ℕ, IsClosed (B n) := fun n => isClosed_image_of_isClosed hWclosed (hB_W_cl n)
  have hY_cl : ∀ n : ℕ, IsClosed (Y n) := fun n => isClosed_image_of_isClosed hWclosed (hY_W_prop n).1
  have hB_card : ∀ n : ℕ, Cardinal.mk ↥(B n) = Cardinal.aleph 1 := fun n => by
    rw [Cardinal.mk_congr (homeomorphSubtypeImage (B_W n)).symm.toEquiv]
    exact hB_W_card n
  have hB_sub_W : ∀ n : ℕ, B n ⊆ W := by
    rintro n z ⟨x, _, rfl⟩
    exact x.2
  have hB_sub_Y : ∀ n : ℕ, B n ⊆ Y n := by
    rintro n z ⟨x, hx, rfl⟩
    exact ⟨x, (hB_W_sub n hx).2, rfl⟩
  have hY_anti_succ : ∀ n : ℕ, Y (n + 1) ⊆ Y n := by
    rintro n z ⟨x, hx, rfl⟩
    exact ⟨x, hY_W_anti n hx, rfl⟩
  have hY_anti : Antitone Y := antitone_nat_of_succ_le hY_anti_succ
  have hB_disj_Y_succ : ∀ n : ℕ, Disjoint (B n) (Y (n + 1)) := by
    intro n
    rw [Set.disjoint_left]
    rintro z ⟨x, hxB, rfl⟩ ⟨y, hyY, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    rw [hxy] at hyY
    have hxV : x ∈ closure (V_W n) := subset_closure (hB_W_sub n hxB).1
    have hmem : x ∈ closure (V_W n) ∩ Y_W (n + 1) := ⟨hxV, hyY⟩
    rw [hV_W_cl_disj n] at hmem
    exact hmem
  -- S5-S9: Construct pairwise closure-disjoint open sets O n in Z separating B n from Y (n+1)
  let P : (k : ℕ) → (Fin k → Set Z) → Prop := fun k g =>
    (∀ i : Fin k, IsOpen (g i)) ∧
    (∀ i : Fin k, B i.1 ⊆ g i) ∧
    (∀ i : Fin k, closure (g i) ∩ Y (i.1 + 1) = ∅) ∧
    (∀ i j : Fin k, i ≠ j → closure (g i) ∩ closure (g j) = ∅)
  have hstep : ∀ (k : ℕ) (g : Fin k → Set Z), P k g →
      ∃ g' : Fin (k + 1) → Set Z,
        P (k + 1) g' ∧
        (∀ i : Fin k, g' ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ = g i) := by
    intro k g hg
    let Ck : Set Z := Y (k + 1) ∪ ⋃ i : Fin k, closure (g i)
    have hCk_cl : IsClosed Ck :=
      (hY_cl (k + 1)).union (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    have hBk_disj_Ck : Disjoint (B k) Ck := by
      rw [Set.disjoint_left]
      rintro z hzB (hzY | hzU)
      · exact Set.disjoint_left.mp (hB_disj_Y_succ k) hzB hzY
      · obtain ⟨i, hzg⟩ := Set.mem_iUnion.mp hzU
        have hi_le : i.1 + 1 ≤ k := Nat.succ_le_of_lt i.2
        have hzY_isucc : z ∈ Y (i.1 + 1) := hY_anti hi_le (hB_sub_Y k hzB)
        have hmem : z ∈ closure (g i) ∩ Y (i.1 + 1) := ⟨hzg, hzY_isucc⟩
        rw [hg.2.2.1 i] at hmem
        exact hmem
    obtain ⟨U, V, hU_open, hV_open, hBU, hCkV, hUV_disj⟩ :=
      normal_separation (hB_cl k) hCk_cl hBk_disj_Ck
    have hUcl_disj_Ck : closure U ∩ Ck = ∅ := by
      have hU_sub_Vc : U ⊆ Vᶜ := fun x hxU hxV => Set.disjoint_left.mp hUV_disj hxU hxV
      have hUcl_sub_Vc : closure U ⊆ Vᶜ := closure_minimal hU_sub_Vc hV_open.isClosed_compl
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzUcl, hzCk⟩
      exact hUcl_sub_Vc hzUcl (hCkV hzCk)
    let g' : Fin (k + 1) → Set Z := fun i =>
      if h : i.1 < k then g ⟨i.1, h⟩ else U
    refine ⟨g', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i.1 < k
      · simp only [g', dif_pos h]
        exact hg.1 ⟨i.1, h⟩
      · simp only [g', dif_neg h]
        exact hU_open
    · intro i
      by_cases h : i.1 < k
      · simp only [g', dif_pos h]
        exact hg.2.1 ⟨i.1, h⟩
      · have hik : i.1 = k := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt h)
        simp only [g', dif_neg h]
        rw [hik]
        exact hBU
    · intro i
      by_cases h : i.1 < k
      · simp only [g', dif_pos h]
        exact hg.2.2.1 ⟨i.1, h⟩
      · have hik : i.1 = k := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt h)
        simp only [g', dif_neg h]
        rw [hik]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hzUcl, hzY⟩
        have hmem : z ∈ closure U ∩ Ck := ⟨hzUcl, Or.inl hzY⟩
        rw [hUcl_disj_Ck] at hmem
        exact hmem
    · intro i j hij
      by_cases hi : i.1 < k
      · by_cases hj : j.1 < k
        · simp only [g', dif_pos hi, dif_pos hj]
          exact hg.2.2.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun heq => hij (Fin.ext (congrArg (fun x : Fin k => x.1) heq)))
        · simp only [g', dif_pos hi, dif_neg hj]
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hzi, hzUcl⟩
          have hmem : z ∈ closure U ∩ Ck := ⟨hzUcl, Or.inr (Set.mem_iUnion.mpr ⟨⟨i.1, hi⟩, hzi⟩)⟩
          rw [hUcl_disj_Ck] at hmem
          exact hmem
      · by_cases hj : j.1 < k
        · simp only [g', dif_neg hi, dif_pos hj]
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hzUcl, hzj⟩
          have hmem : z ∈ closure U ∩ Ck := ⟨hzUcl, Or.inr (Set.mem_iUnion.mpr ⟨⟨j.1, hj⟩, hzj⟩)⟩
          rw [hUcl_disj_Ck] at hmem
          exact hmem
        · exfalso
          apply hij
          apply Fin.ext
          have hik : i.1 = k := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt hi)
          have hjk : j.1 = k := Nat.le_antisymm (Nat.le_of_lt_succ j.2) (Nat.le_of_not_lt hj)
          rw [hik, hjk]
    · intro i
      simp only [g', dif_pos i.2]
  let seq : (k : ℕ) → { g : Fin k → Set Z // P k g } := fun k =>
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      (fun k ih =>
        let h := hstep k ih.1 ih.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      k
  have hseq_step : ∀ (k : ℕ) (i : Fin k),
      (seq (k + 1)).1 ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ = (seq k).1 i := by
    intro k i
    exact (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).2 i
  have hseq_mono : ∀ {m k : ℕ} (hmk : m ≤ k) (i : Fin m),
      (seq k).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩ = (seq m).1 i := by
    intro m k hmk i
    induction hmk with
    | refl => rfl
    | @step k' hmk' ih =>
      rw [hseq_step k' ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk'⟩, ih]
  let O : ℕ → Set Z := fun n => (seq (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  have hO_lt : ∀ {i n : ℕ} (h : i < n),
      O i = (seq (n + 1)).1 ⟨i, Nat.lt_trans h (Nat.lt_succ_self n)⟩ := by
    intro i n h
    exact (hseq_mono (Nat.succ_le_succ (Nat.le_of_lt h)) ⟨i, Nat.lt_succ_self i⟩).symm
  have hO_open : ∀ n : ℕ, IsOpen (O n) := fun n => (seq (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩
  have hO_sub_B : ∀ n : ℕ, B n ⊆ O n := fun n => (seq (n + 1)).2.2.1 ⟨n, Nat.lt_succ_self n⟩
  have hO_cl_disj : ∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅ := by
    intro n m hnm
    rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
    · rw [hO_lt hlt]
      exact (seq (m + 1)).2.2.2.2 ⟨n, Nat.lt_trans hlt (Nat.lt_succ_self m)⟩ ⟨m, Nat.lt_succ_self m⟩
        (fun heq => hnm (congrArg (fun x : Fin (m + 1) => x.1) heq))
    · rw [Set.inter_comm, hO_lt hgt]
      exact (seq (n + 1)).2.2.2.2 ⟨m, Nat.lt_trans hgt (Nat.lt_succ_self n)⟩ ⟨n, Nat.lt_succ_self n⟩
        (fun heq => hnm (congrArg (fun x : Fin (n + 1) => x.1) heq).symm)
  have hO_disj : ∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅ := by
    intro n m hnm
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hzn, hzm⟩
    have hmem : z ∈ closure (O n) ∩ closure (O m) := ⟨subset_closure hzn, subset_closure hzm⟩
    rw [hO_cl_disj n m hnm] at hmem
    exact hmem
  -- S10: Cardinality of O n ∩ W
  have hO_card : ∀ n : ℕ, Cardinal.mk ↥(O n ∩ W) = Cardinal.aleph 1 := by
    intro n
    apply le_antisymm
    · calc
        Cardinal.mk ↥(O n ∩ W) ≤ Cardinal.mk ↥W := Cardinal.mk_le_mk_of_subset Set.inter_subset_right
        _ = Cardinal.aleph 1 := hWcard
    · calc
        Cardinal.aleph 1 = Cardinal.mk ↥(B n) := (hB_card n).symm
        _ ≤ Cardinal.mk ↥(O n ∩ W) :=
          Cardinal.mk_le_mk_of_subset (Set.subset_inter (hO_sub_B n) (hB_sub_W n))
  -- S11-S15: Define K, R, S and establish basic properties
  let K : ℕ → Set Z := fun n => closure (O n) ∩ W
  let R : Set Z := W \ ⋃ n : ℕ, O n
  let S : ℕ → Set Z := fun n => O n ∩ T
  have hK_cl : ∀ n : ℕ, IsClosed (K n) := fun n => isClosed_closure.inter hWclosed
  have hR_cl : IsClosed R := hWclosed.inter (isOpen_iUnion hO_open).isClosed_compl
  have hK_t4 : ∀ n : ℕ, T4Space ↥(K n) := fun n => (L0002.{u} Z (K n) (hK_cl n)).2.2 hT4Z
  have hR_t4 : T4Space ↥R := (L0002.{u} Z R hR_cl).2.2 hT4Z
  have hS_count : ∀ n : ℕ, (S n).Countable := fun n => hTcount.mono Set.inter_subset_right
  have hK_sub_clS : ∀ n : ℕ, K n ⊆ closure (S n) := by
    intro n x hxK
    rw [mem_closure_iff]
    intro U hU hxU
    have hxO : x ∈ closure (O n) := hxK.1
    rw [mem_closure_iff] at hxO
    obtain ⟨y, hyU, hyO⟩ := hxO U hU hxU
    have hyT : y ∈ closure T := by
      rw [hTdense]
      trivial
    rw [mem_closure_iff] at hyT
    obtain ⟨t, htUO, htT⟩ := hyT (U ∩ O n) (hU.inter (hO_open n)) ⟨hyU, hyO⟩
    exact ⟨t, htUO.1, htUO.2, htT⟩
  have hWR_card : Cardinal.mk ↥(W \ R) = Cardinal.aleph 1 := by
    apply le_antisymm
    · calc
        Cardinal.mk ↥(W \ R) ≤ Cardinal.mk ↥W := Cardinal.mk_le_mk_of_subset Set.diff_subset
        _ = Cardinal.aleph 1 := hWcard
    · calc
        Cardinal.aleph 1 = Cardinal.mk ↥(O 0 ∩ W) := (hO_card 0).symm
        _ ≤ Cardinal.mk ↥(W \ R) := by
          apply Cardinal.mk_le_mk_of_subset
          rintro z ⟨hzO, hzW⟩
          exact ⟨hzW, fun hzR => hzR.2 (Set.mem_iUnion.mpr ⟨0, hzO⟩)⟩
  have hW_cover : R ∪ ⋃ n : ℕ, K n = W := by
    ext z
    constructor
    · rintro (hzR | hzU)
      · exact hzR.1
      · obtain ⟨n, hzK⟩ := Set.mem_iUnion.mp hzU
        exact hzK.2
    · intro hzW
      by_cases hzO : z ∈ ⋃ n : ℕ, O n
      · obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp hzO
        exact Or.inr (Set.mem_iUnion.mpr ⟨n, subset_closure hzn, hzW⟩)
      · exact Or.inl ⟨hzW, hzO⟩
  -- S16-S28: Case split on whether some K n fails to be countably paracompact
  refine ⟨O, hO_open, hO_disj, hO_cl_disj, hO_card, ?_⟩
  by_cases hcase : ∃ n : ℕ, ¬ CountablyParacompactSpace ↥(K n)
  · -- Case 1
    left
    obtain ⟨n, hn⟩ := hcase
    refine ⟨⟨n, hK_cl n, ⟨hK_t4 n, hn⟩, hS_count n, hK_sub_clS n⟩, ?_⟩
    intro hC2
    exact hn (hC2.1 n)
  · -- Case 2
    right
    have hK_cp : ∀ n : ℕ, CountablyParacompactSpace ↥(K n) :=
      fun n => Classical.byContradiction (fun hn => hcase ⟨n, hn⟩)
    refine ⟨?_, ?_⟩
    · rintro ⟨n, _, hDowker_n, _, _⟩
      exact hDowker_n.2 (hK_cp n)
    · -- Subsets inside ↥W
      let R_W : Set ↥W := (Subtype.val : ↥W → Z) ⁻¹' R
      let K_W : ℕ → Set ↥W := fun n => (Subtype.val : ↥W → Z) ⁻¹' K n
      let O_W : ℕ → Set ↥W := fun n => (Subtype.val : ↥W → Z) ⁻¹' O n
      let F_W : ℕ → Set ↥W := fun n => (Subtype.val : ↥W → Z) ⁻¹' F n
      have hR_W_cl : IsClosed R_W := hR_cl.preimage continuous_subtype_val
      have hK_W_cl : ∀ n : ℕ, IsClosed (K_W n) := fun n => (hK_cl n).preimage continuous_subtype_val
      have hO_W_open : ∀ n : ℕ, IsOpen (O_W n) := fun n => (hO_open n).preimage continuous_subtype_val
      haveI : T4Space ↥W := hWdowker.1
      haveI : NormalSpace ↥W := inferInstance
      haveI : T4Space ↥R_W := (L0002.{u} ↥W R_W hR_W_cl).2.2 inferInstance
      haveI : NormalSpace ↥R_W := inferInstance
      haveI : T4Space ↥R := hR_t4
      haveI : NormalSpace ↥R := inferInstance
      have hK_W_cp : ∀ n : ℕ, CountablyParacompactSpace ↥(K_W n) := by
        intro n
        haveI : T4Space ↥(K_W n) := (L0002.{u} ↥W (K_W n) (hK_W_cl n)).2.2 inferInstance
        haveI : NormalSpace ↥(K_W n) := inferInstance
        haveI : T4Space ↥(K n) := hK_t4 n
        haveI : NormalSpace ↥(K n) := inferInstance
        exact countablyParacompactSpace_of_homeomorph
          (homeomorphSubtypePreimage (Set.inter_subset_right : K n ⊆ W)).symm (hK_cp n)
      -- S17-S18: R is not countably paracompact (by L0267), hence R is Dowker
      have hR_notCP : ¬ CountablyParacompactSpace ↥R := by
        intro hR_cp
        have hR_W_cp : CountablyParacompactSpace ↥R_W :=
          countablyParacompactSpace_of_homeomorph
            (homeomorphSubtypePreimage (Set.diff_subset : R ⊆ W)).symm hR_cp
        let C_cov : ℕ → Set ↥W := fun n =>
          match n with
          | 0 => R_W
          | k + 1 => K_W k
        have hC_cov_cl : ∀ n : ℕ, IsClosed (C_cov n) := by
          intro n
          cases n with
          | zero => exact hR_W_cl
          | succ k => exact hK_W_cl k
        have hC_cov_cp : ∀ n : ℕ, CountablyParacompactSpace ↥(C_cov n) := by
          intro n
          cases n with
          | zero => exact hR_W_cp
          | succ k => exact hK_W_cp k
        have hC_cov_univ : (⋃ n : ℕ, C_cov n) = Set.univ := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          have hxW : x.1 ∈ R ∪ ⋃ n : ℕ, K n := by
            rw [hW_cover]
            exact x.2
          rcases hxW with hxR | hxU
          · exact ⟨0, hxR⟩
          · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
            exact ⟨k + 1, hxk⟩
        have hW_cp : CountablyParacompactSpace ↥W :=
          (L0267.{u}).1 ↥W inferInstance C_cov hC_cov_cl hC_cov_univ hC_cov_cp
        exact hWdowker.2 hW_cp
      -- S19-S27: {F n ∩ R} is a Dowker witness sequence for R
      have hFR_witness : L0271.IsDowkerWitnessSeq ↥R (fun n : ℕ => (Subtype.val : ↥R → Z) ⁻¹' F n) := by
        let ι : ↥R → ↥W := fun x => ⟨x.1, x.2.1⟩
        have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
        have hFR_cl : ∀ n : ℕ, IsClosed ((Subtype.val : ↥R → Z) ⁻¹' F n) :=
          fun n => (hFwitness.1 n).preimage hι_cont
        have hFR_anti : ∀ n : ℕ,
            (Subtype.val : ↥R → Z) ⁻¹' F (n + 1) ⊆ (Subtype.val : ↥R → Z) ⁻¹' F n :=
          fun n x hx => hFwitness.2.1 n (show ι x ∈ F_W (n + 1) from hx)
        have hFR_empty : (⋂ n : ℕ, (Subtype.val : ↥R → Z) ⁻¹' F n) = ∅ := by
          ext x
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hx
          have hmem : ι x ∈ ⋂ n : ℕ, F_W n := Set.mem_iInter.mpr hx
          rw [hFwitness.2.2.1] at hmem
          exact hmem
        refine ⟨hFR_cl, hFR_anti, hFR_empty, ?_⟩
        intro U hU_open hFR_sub_U
        by_contra hU_not_nonempty
        have hU_empty : (⋂ n : ℕ, U n) = ∅ := Set.not_nonempty_iff_eq_empty.mp hU_not_nonempty
        -- S21: Lift each open set U n in R to an open set A_W n in W
        have hA_ex : ∀ n : ℕ, ∃ A : Set ↥W, IsOpen A ∧ ι ⁻¹' A = U n := by
          intro n
          have hUn := hU_open n
          rw [isOpen_induced_iff] at hUn
          obtain ⟨UZ, hUZ_open, hUZ_eq⟩ := hUn
          refine ⟨(Subtype.val : ↥W → Z) ⁻¹' UZ, hUZ_open.preimage continuous_subtype_val, ?_⟩
          exact hUZ_eq
        let A_W : ℕ → Set ↥W := fun n => Classical.choose (hA_ex n)
        have hA_W_open : ∀ n : ℕ, IsOpen (A_W n) := fun n => (Classical.choose_spec (hA_ex n)).1
        have hA_W_eq : ∀ n : ℕ, ι ⁻¹' A_W n = U n := fun n => (Classical.choose_spec (hA_ex n)).2
        -- S22: For each m, use L0001 on K_W m to get a decreasing open sequence H m
        have hF_W_antitone : Antitone F_W := antitone_nat_of_succ_le hFwitness.2.1
        have hH'_ex : ∀ m : ℕ, ∃ H' : ℕ → Set ↥(K_W m),
            (∀ n : ℕ, IsOpen (H' n)) ∧
            (∀ n : ℕ, (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n ⊆ H' n) ∧
            (⋂ n : ℕ, H' n) = ∅ := by
          intro m
          haveI : T4Space ↥(K_W m) := (L0002.{u} ↥W (K_W m) (hK_W_cl m)).2.2 inferInstance
          haveI : NormalSpace ↥(K_W m) := inferInstance
          have hchar := (L0001.{u} ↥(K_W m)).1.mp (hK_W_cp m)
          have hFK_cl : ∀ n : ℕ, IsClosed ((Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n) :=
            fun n => (hFwitness.1 n).preimage continuous_subtype_val
          have hFK_anti : Antitone (fun n : ℕ => (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n) :=
            fun _ _ hle _ hx => hF_W_antitone hle hx
          have hFK_empty : (⋂ n : ℕ, (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n) = ∅ := by
            rw [← Set.preimage_iInter, hFwitness.2.2.1, Set.preimage_empty]
          exact hchar (fun n => (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n) hFK_cl hFK_anti hFK_empty
        let H' : (m : ℕ) → ℕ → Set ↥(K_W m) := fun m => Classical.choose (hH'_ex m)
        have hH'_open : ∀ m n : ℕ, IsOpen (H' m n) := fun m => (Classical.choose_spec (hH'_ex m)).1
        have hH'_sub : ∀ m n : ℕ, (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n ⊆ H' m n :=
          fun m => (Classical.choose_spec (hH'_ex m)).2.1
        have hH'_empty : ∀ m : ℕ, (⋂ n : ℕ, H' m n) = ∅ :=
          fun m => (Classical.choose_spec (hH'_ex m)).2.2
        let H : (m : ℕ) → ℕ → Set ↥(K_W m) :=
          fun m n => ⋂ i ∈ Finset.range (n + 1), H' m i
        have hH_open : ∀ m n : ℕ, IsOpen (H m n) :=
          fun m n => isOpen_biInter_finset (fun i _ => hH'_open m i)
        have hH_anti : ∀ m : ℕ, Antitone (H m) := by
          intro m a b hab x hx
          rw [Set.mem_iInter] at hx ⊢
          intro i
          have hxi := hx i
          rw [Set.mem_iInter] at hxi ⊢
          intro hi
          exact hxi (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ hab)))
        have hH_sub : ∀ m n : ℕ, (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' F_W n ⊆ H m n := by
          intro m n x hx
          rw [Set.mem_iInter]
          intro i
          rw [Set.mem_iInter]
          intro hi
          have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          exact hH'_sub m i (hF_W_antitone hle hx)
        have hH_empty : ∀ m : ℕ, (⋂ n : ℕ, H m n) = ∅ := by
          intro m
          ext x
          simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
          intro hx
          have hmem : x ∈ ⋂ n : ℕ, H' m n := by
            rw [Set.mem_iInter]
            intro n
            have hn := hx n
            rw [Set.mem_iInter] at hn
            have hn' := hn n
            rw [Set.mem_iInter] at hn'
            exact hn' (Finset.mem_range.mpr (Nat.lt_succ_self n))
          rw [hH'_empty m] at hmem
          exact hmem
        -- S23: Lift each H m n to an open set G m n in ↥W and construct W_open
        have hG_ex : ∀ m n : ℕ, ∃ G : Set ↥W, IsOpen G ∧ (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' G = H m n := by
          intro m n
          have hHmn := hH_open m n
          rw [isOpen_induced_iff] at hHmn
          exact hHmn
        let G : ℕ → ℕ → Set ↥W := fun m n => Classical.choose (hG_ex m n)
        have hG_open : ∀ m n : ℕ, IsOpen (G m n) := fun m n => (Classical.choose_spec (hG_ex m n)).1
        have hG_eq : ∀ m n : ℕ, (Subtype.val : ↥(K_W m) → ↥W) ⁻¹' G m n = H m n :=
          fun m n => (Classical.choose_spec (hG_ex m n)).2
        let C : ℕ → Set ↥W := fun n => ⋃ m ∈ Finset.range n, (K_W m ∩ (G m n)ᶜ)
        have hC_cl : ∀ n : ℕ, IsClosed (C n) :=
          fun n => isClosed_biUnion_finset (fun m _ => (hK_W_cl m).inter (hG_open m n).isClosed_compl)
        let W_open : ℕ → Set ↥W := fun n => (A_W n ∩ (C n)ᶜ) ∪ ⋃ m : ℕ, (G m n ∩ O_W m)
        have hW_open_open : ∀ n : ℕ, IsOpen (W_open n) :=
          fun n =>
            ((hA_W_open n).inter (hC_cl n).isOpen_compl).union
              (isOpen_iUnion (fun m => (hG_open m n).inter (hO_W_open m)))
        -- S24: F_W n ⊆ W_open n
        have hF_sub_W_open : ∀ n : ℕ, F_W n ⊆ W_open n := by
          intro n x hxF
          by_cases hxO : ∃ m : ℕ, x ∈ O_W m
          · obtain ⟨m, hxm⟩ := hxO
            have hxKm : x ∈ K_W m := ⟨subset_closure hxm, x.2⟩
            have hxH : (⟨x, hxKm⟩ : ↥(K_W m)) ∈ H m n := hH_sub m n hxF
            rw [← hG_eq m n] at hxH
            exact Or.inr (Set.mem_iUnion.mpr ⟨m, hxH, hxm⟩)
          · have hxR : x.1 ∈ R := ⟨x.2, fun hmem => by
              obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hmem
              exact hxO ⟨m, hxm⟩⟩
            have hxU : (⟨x.1, hxR⟩ : ↥R) ∈ U n := hFR_sub_U n hxF
            rw [← hA_W_eq n] at hxU
            have hxnotC : x ∉ C n := by
              intro hxC
              rw [Set.mem_iUnion] at hxC
              obtain ⟨m, hxC'⟩ := hxC
              rw [Set.mem_iUnion] at hxC'
              obtain ⟨_, hxKm, hxnotG⟩ := hxC'
              have hxH : (⟨x, hxKm⟩ : ↥(K_W m)) ∈ H m n := hH_sub m n hxF
              rw [← hG_eq m n] at hxH
              exact hxnotG hxH
            exact Or.inl ⟨hxU, hxnotC⟩
        -- S25-S26: ⋂ n, W_open n = ∅, contradicting hFwitness
        obtain ⟨x, hxAll⟩ := hFwitness.2.2.2 W_open hW_open_open hF_sub_W_open
        rw [Set.mem_iInter] at hxAll
        by_cases hxR : x.1 ∈ R
        · have hxUall : (⟨x.1, hxR⟩ : ↥R) ∈ ⋂ n : ℕ, U n := by
            rw [Set.mem_iInter]
            intro n
            rw [← hA_W_eq n]
            rcases hxAll n with ⟨hxA, _⟩ | hxU
            · exact hxA
            · obtain ⟨m, _, hxm⟩ := Set.mem_iUnion.mp hxU
              exact False.elim (hxR.2 (Set.mem_iUnion.mpr ⟨m, hxm⟩))
          rw [hU_empty] at hxUall
          exact hxUall
        · have hxO : x.1 ∈ ⋃ m : ℕ, O m :=
            Classical.byContradiction (fun h => hxR ⟨x.2, h⟩)
          obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxO
          have hxKm : x ∈ K_W m := ⟨subset_closure hxm, x.2⟩
          have hxnotHall : ∃ n0 : ℕ, (⟨x, hxKm⟩ : ↥(K_W m)) ∉ H m n0 := by
            by_contra hall
            have hmem : (⟨x, hxKm⟩ : ↥(K_W m)) ∈ ⋂ n : ℕ, H m n :=
              Set.mem_iInter.mpr (fun n => Classical.byContradiction (fun hn => hall ⟨n, hn⟩))
            rw [hH_empty m] at hmem
            exact hmem
          obtain ⟨n0, hn0⟩ := hxnotHall
          let n : ℕ := max n0 (m + 1)
          have hxnotH : (⟨x, hxKm⟩ : ↥(K_W m)) ∉ H m n :=
            fun hxH => hn0 (hH_anti m (Nat.le_max_left n0 (m + 1)) hxH)
          rw [← hG_eq m n] at hxnotH
          have hxC : x ∈ C n := by
            rw [Set.mem_iUnion]
            refine ⟨m, ?_⟩
            rw [Set.mem_iUnion]
            refine ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right n0 (m + 1))), ?_⟩
            exact ⟨hxKm, hxnotH⟩
          rcases hxAll n with ⟨_, hxnotC⟩ | hxU
          · exact hxnotC hxC
          · obtain ⟨m', hxGm', hxm'⟩ := Set.mem_iUnion.mp hxU
            by_cases hmm : m' = m
            · subst hmm
              exact hxnotH hxGm'
            · have hmem : x.1 ∈ O m ∩ O m' := ⟨hxm, hxm'⟩
              rw [hO_disj m m' (Ne.symm hmm)] at hmem
              exact hmem
      exact ⟨hK_cp, hR_cl, ⟨hR_t4, hR_notCP⟩, hWR_card, hFR_witness⟩

end dowker_space
