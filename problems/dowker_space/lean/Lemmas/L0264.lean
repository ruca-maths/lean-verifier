import dowker_space.Statements.L0264
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002

namespace dowker_space

universe u

theorem L0264 : L0264.Stmt.{u} := by
  -- S1: 仮定の導入
  intro Y _ Y₁ Y₂ hNorm hY₁ hY₂ hUnion hCP₁ hCP₂
  haveI : NormalSpace Y := hNorm
  -- S2-S3: 閉部分空間 Y₁, Y₂ の正規性
  have hNorm₁ : NormalSpace (Subtype Y₁) := (L0002.{u} Y Y₁ hY₁).2.1 hNorm
  have hNorm₂ : NormalSpace (Subtype Y₂) := (L0002.{u} Y Y₂ hY₂).2.1 hNorm
  haveI : NormalSpace (Subtype Y₁) := hNorm₁
  haveI : NormalSpace (Subtype Y₂) := hNorm₂
  -- S4-S5: L0001 の第1成分 (mpr) で特徴付けに帰着
  exact (L0001.{u} Y).1.mpr (fun (F : ℕ → Set Y)
      (hF_closed : ∀ n : ℕ, IsClosed (F n))
      (hF_anti : Antitone F)
      (hF_empty : (⋂ n : ℕ, F n) = ∅) => by
    -- S6-S9: F を Y₁, Y₂ へ引き戻した閉集合減少列（共通部分は空）
    let F₁ : ℕ → Set (Subtype Y₁) := fun n => Subtype.val ⁻¹' (F n)
    let F₂ : ℕ → Set (Subtype Y₂) := fun n => Subtype.val ⁻¹' (F n)
    have hF₁_closed : ∀ n : ℕ, IsClosed (F₁ n) :=
      fun n => (hF_closed n).preimage continuous_subtype_val
    have hF₂_closed : ∀ n : ℕ, IsClosed (F₂ n) :=
      fun n => (hF_closed n).preimage continuous_subtype_val
    have hF₁_anti : Antitone F₁ :=
      fun _ _ hmn _ hx => hF_anti hmn hx
    have hF₂_anti : Antitone F₂ :=
      fun _ _ hmn _ hx => hF_anti hmn hx
    have hF₁_empty : (⋂ n : ℕ, F₁ n) = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' : x.val ∈ ⋂ n : ℕ, F n :=
          Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hx n)
        rw [hF_empty] at hx'
        exact hx'
      · intro hx
        exact False.elim hx
    have hF₂_empty : (⋂ n : ℕ, F₂ n) = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' : x.val ∈ ⋂ n : ℕ, F n :=
          Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hx n)
        rw [hF_empty] at hx'
        exact hx'
      · intro hx
        exact False.elim hx
    -- S10-S12: 各閉部分空間に対する L0001 の第1成分 (mp)
    obtain ⟨U₁, hU₁_open, hF₁_sub, hU₁_empty⟩ :=
      (L0001.{u} (Subtype Y₁)).1.mp hCP₁ F₁ hF₁_closed hF₁_anti hF₁_empty
    obtain ⟨U₂, hU₂_open, hF₂_sub, hU₂_empty⟩ :=
      (L0001.{u} (Subtype Y₂)).1.mp hCP₂ F₂ hF₂_closed hF₂_anti hF₂_empty
    -- S13-S15: Y 上の開集合 W₁, W₂ へ持ち上げ、閉集合 K₁, K₂ を構成
    let W₁ : ℕ → Set Y :=
      fun n => Classical.choose (isOpen_induced_iff.mp (hU₁_open n))
    have hW₁_spec : ∀ n : ℕ, IsOpen (W₁ n) ∧ Subtype.val ⁻¹' (W₁ n) = U₁ n :=
      fun n => Classical.choose_spec (isOpen_induced_iff.mp (hU₁_open n))
    have hW₁_open : ∀ n : ℕ, IsOpen (W₁ n) := fun n => (hW₁_spec n).1
    have hW₁_eq : ∀ n : ℕ, Subtype.val ⁻¹' (W₁ n) = U₁ n := fun n => (hW₁_spec n).2
    let W₂ : ℕ → Set Y :=
      fun n => Classical.choose (isOpen_induced_iff.mp (hU₂_open n))
    have hW₂_spec : ∀ n : ℕ, IsOpen (W₂ n) ∧ Subtype.val ⁻¹' (W₂ n) = U₂ n :=
      fun n => Classical.choose_spec (isOpen_induced_iff.mp (hU₂_open n))
    have hW₂_open : ∀ n : ℕ, IsOpen (W₂ n) := fun n => (hW₂_spec n).1
    have hW₂_eq : ∀ n : ℕ, Subtype.val ⁻¹' (W₂ n) = U₂ n := fun n => (hW₂_spec n).2
    let K₁ : ℕ → Set Y := fun n => Y₁ ∩ (W₁ n)ᶜ
    let K₂ : ℕ → Set Y := fun n => Y₂ ∩ (W₂ n)ᶜ
    have hK₁_closed : ∀ n : ℕ, IsClosed (K₁ n) :=
      fun n => hY₁.inter (hW₁_open n).isClosed_compl
    have hK₂_closed : ∀ n : ℕ, IsClosed (K₂ n) :=
      fun n => hY₂.inter (hW₂_open n).isClosed_compl
    -- S16-S17: U n := (K₁ n ∪ K₂ n)ᶜ とその開性
    let U : ℕ → Set Y := fun n => (K₁ n ∪ K₂ n)ᶜ
    have hU_open : ∀ n : ℕ, IsOpen (U n) :=
      fun n => ((hK₁_closed n).union (hK₂_closed n)).isOpen_compl
    -- S18: F n ⊆ U n
    have hF_sub : ∀ n : ℕ, F n ⊆ U n := by
      intro n y hy hyK
      rcases hyK with ⟨hy₁, hyW₁⟩ | ⟨hy₂, hyW₂⟩
      · have hmemF₁ : (⟨y, hy₁⟩ : Subtype Y₁) ∈ F₁ n := hy
        have hmemU₁ : (⟨y, hy₁⟩ : Subtype Y₁) ∈ U₁ n := hF₁_sub n hmemF₁
        rw [← hW₁_eq n] at hmemU₁
        exact hyW₁ hmemU₁
      · have hmemF₂ : (⟨y, hy₂⟩ : Subtype Y₂) ∈ F₂ n := hy
        have hmemU₂ : (⟨y, hy₂⟩ : Subtype Y₂) ∈ U₂ n := hF₂_sub n hmemF₂
        rw [← hW₂_eq n] at hmemU₂
        exact hyW₂ hmemU₂
    -- S19: (⋂ n, U n) = ∅
    have hU_empty : (⋂ n : ℕ, U n) = ∅ := by
      ext y
      constructor
      · intro hy
        have hy_union : y ∈ Y₁ ∪ Y₂ := by
          rw [hUnion]
          exact Set.mem_univ y
        rcases hy_union with hy₁ | hy₂
        · have hnot : (⟨y, hy₁⟩ : Subtype Y₁) ∉ ⋂ n : ℕ, U₁ n := by
            rw [hU₁_empty]
            exact fun h => h
          rw [Set.mem_iInter] at hnot
          have ⟨n, hn⟩ : ∃ n : ℕ, (⟨y, hy₁⟩ : Subtype Y₁) ∉ U₁ n := by
            by_contra hall
            apply hnot
            intro n
            by_contra h
            exact hall ⟨n, h⟩
          have hyn : y ∈ U n := Set.mem_iInter.mp hy n
          have hnyW₁ : y ∉ W₁ n := by
            intro hyW₁
            apply hn
            rw [← hW₁_eq n]
            exact hyW₁
          exact hyn (Or.inl ⟨hy₁, hnyW₁⟩)
        · have hnot : (⟨y, hy₂⟩ : Subtype Y₂) ∉ ⋂ n : ℕ, U₂ n := by
            rw [hU₂_empty]
            exact fun h => h
          rw [Set.mem_iInter] at hnot
          have ⟨n, hn⟩ : ∃ n : ℕ, (⟨y, hy₂⟩ : Subtype Y₂) ∉ U₂ n := by
            by_contra hall
            apply hnot
            intro n
            by_contra h
            exact hall ⟨n, h⟩
          have hyn : y ∈ U n := Set.mem_iInter.mp hy n
          have hnyW₂ : y ∉ W₂ n := by
            intro hyW₂
            apply hn
            rw [← hW₂_eq n]
            exact hyW₂
          exact hyn (Or.inr ⟨hy₂, hnyW₂⟩)
      · intro hy
        exact False.elim hy
    -- S20-S21: 結論
    exact ⟨U, hU_open, hF_sub, hU_empty⟩)

end dowker_space
