import Mathlib.Topology.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.LocallyFinite
import Mathlib.SetTheory.Cardinal.Aleph
import dowker_space.Defs

set_option autoImplicit false

namespace dowker_space

universe u

def L0269.IsFirstCountableAt {Y : Type u} [TopologicalSpace Y] (y : Y) : Prop :=
  ∃ B : ℕ → Set Y,
    (∀ j : ℕ, IsOpen (B j) ∧ y ∈ B j) ∧
    ∀ V : Set Y, IsOpen V → y ∈ V → ∃ j : ℕ, B j ⊆ V

def L0269.IsFirstCountableSpace (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, L0269.IsFirstCountableAt y

def L0269.IsOmega1CwH (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ D : Set Y,
    IsClosed D →
    DiscreteTopology ↥D →
    Cardinal.mk ↥D ≤ Cardinal.aleph 1 →
    ∃ U : ↥D → Set Y,
      (∀ x : ↥D, IsOpen (U x) ∧ (x : Y) ∈ U x) ∧
      Pairwise (fun x y => Disjoint (U x) (U y))

def L0269.IsCountablyTight (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ (A : Set Y) (y : Y),
    y ∈ closure A →
    ∃ T : Set Y, T ⊆ A ∧ T.Countable ∧ y ∈ closure T

def L0269.IsGDeltaIn (Y : Type u) [TopologicalSpace Y] (A : Set Y) : Prop :=
  ∃ U : ℕ → Set Y, (∀ j : ℕ, IsOpen (U j)) ∧ A = ⋂ j : ℕ, U j

def L0269.IsDowkerWitnessSeq (Y : Type u) [TopologicalSpace Y] (F : ℕ → Set Y) : Prop :=
  (∀ n : ℕ, IsClosed (F n)) ∧
  (∀ n : ℕ, F (n + 1) ⊆ F n) ∧
  (⋂ n : ℕ, F n) = ∅ ∧
  ∀ U : ℕ → Set Y,
    (∀ n : ℕ, IsOpen (U n)) →
    (∀ n : ℕ, F n ⊆ U n) →
    (⋂ n : ℕ, U n) ≠ ∅

def L0269.Hyp (M : Type u) [TopologicalSpace M] (Ms : ℕ → Set M) : Prop :=
  IsDowkerSpace M ∧
  Cardinal.mk M = Cardinal.aleph 1 ∧
  (∀ S : Set M, IsClosed S → IsDowkerSpace ↥S → ¬ L0269.IsOmega1CwH ↥S) ∧
  (∀ S : Set M, IsClosed S → IsDowkerSpace ↥S → ¬ L0269.IsFirstCountableSpace ↥S) ∧
  Ms 0 = Set.univ ∧
  (∀ n : ℕ, Ms (n + 1) ⊆ Ms n) ∧
  (∀ n : ℕ, IsClosed (Ms n)) ∧
  (∀ n : ℕ, IsDowkerSpace ↥(Ms n)) ∧
  (⋂ n : ℕ, Ms n) = ∅ ∧
  (∀ n : ℕ, L0269.IsFirstCountableSpace ↥(Ms n \ Ms (n + 1)))

def L0269.Concl1 (M : Type u) [TopologicalSpace M] (Ms : ℕ → Set M) : Prop :=
  (∀ n : ℕ, ∀ K : Set M, IsClosed K → K ⊆ (Ms n)ᶜ → CountablyParacompactSpace ↥K) ∧
  L0269.IsDowkerWitnessSeq M Ms

def L0269.Concl2 (M : Type u) [TopologicalSpace M] (Ms : ℕ → Set M) : Prop :=
  let L : ℕ → Set M := fun m => Ms m \ Ms (m + 1)
  let Ibad : Set ℕ :=
    {m : ℕ | ¬ L0269.IsGDeltaIn ↥(Ms m) ((Subtype.val : ↥(Ms m) → M) ⁻¹' Ms (m + 1))}
  let Fm : ℕ → Set (Set M) :=
    fun m => {S : Set M | ∃ U : Set M, IsOpen U ∧ Ms (m + 1) ⊆ U ∧ S = U ∩ L m}
  Ibad.Infinite ∧
  (∀ m ∈ Ibad,
    (Ms (m + 1) ∩ closure (L m)).Nonempty ∧
    (Fm m).Nonempty ∧
    ∅ ∉ Fm m ∧
    (∀ S1 ∈ Fm m, ∀ S2 ∈ Fm m, ∃ S3 ∈ Fm m, S3 ⊆ S1 ∩ S2) ∧
    (∀ G : ℕ → Set M, (∀ j : ℕ, G j ∈ Fm m) → (⋂ j : ℕ, G j).Nonempty) ∧
    ⋂₀ Fm m = ∅) ∧
  (L0269.IsCountablyTight M →
    ∀ m ∈ Ibad, ∀ x ∈ Ms (m + 1) ∩ closure (L m),
      ∃ C : Set M,
        C ⊆ L m ∧
        C.Countable ∧
        x ∈ closure C ∧
        ∀ S ∈ Fm m, Cardinal.mk ↥(S ∩ C) = Cardinal.aleph0)

def L0269.Concl3 (M : Type u) [TopologicalSpace M] (Ms : ℕ → Set M) : Prop :=
  ∃ (n0 : ℕ) (W : Set M) (D : Set M),
    IsOpen W ∧
    closure W ⊆ (Ms (n0 + 1))ᶜ ∧
    D ⊆ W ∩ (Ms n0 \ Ms (n0 + 1)) ∧
    IsClosed D ∧
    DiscreteTopology ↥D ∧
    Cardinal.mk ↥D = Cardinal.aleph 1 ∧
    (let Dcl : Set ↥(closure W) := (Subtype.val : ↥(closure W) → M) ⁻¹' D;
     IsClosed Dcl ∧
     DiscreteTopology ↥Dcl ∧
     Cardinal.mk ↥Dcl = Cardinal.aleph 1 ∧
     ¬ ∃ U : ↥Dcl → Set ↥(closure W),
       (∀ x : ↥Dcl, IsOpen (U x) ∧ (x : ↥(closure W)) ∈ U x) ∧
       Pairwise (fun x y => Disjoint (U x) (U y))) ∧
    IsClosed (closure W) ∧
    CountablyParacompactSpace ↥(closure W) ∧
    ¬ L0269.IsOmega1CwH ↥(closure W)

def L0269.Stmt : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] (Ms : ℕ → Set M),
    L0269.Hyp M Ms →
      L0269.Concl1 M Ms ∧
      L0269.Concl2 M Ms ∧
      L0269.Concl3 M Ms ∧
      ∀ n0 : ℕ,
        let M' := ↥(Ms n0)
        let Ms' : ℕ → Set M' := fun k => (Subtype.val : M' → M) ⁻¹' Ms (n0 + k)
        L0269.Hyp M' Ms' ∧
        L0269.Concl1 M' Ms' ∧
        L0269.Concl2 M' Ms' ∧
        L0269.Concl3 M' Ms'

end dowker_space
