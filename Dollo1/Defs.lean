module

public import Mathlib.Data.Finset.Card

/-! Complete-data 1-Dollo (persistent perfect phylogeny) in clade-difference form.
A support is realized when it is empty, a clade, or a clade minus a nested clade
(gain on the edge above `G`, loss on the edge above `D ⊆ G`). No complexity result here. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

def Compatible (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def IsLaminar (L : Finset (Finset α)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, Compatible A B

def Overlap (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

/-- One gain (clade `G`) and at most one later loss (nested clade `D ⊆ G`). -/
def DolloCover (L : Finset (Finset α)) (S : Finset α) : Prop :=
  S = ∅ ∨ S ∈ L ∨ ∃ G ∈ L, ∃ D ∈ L, D ⊆ G ∧ S = G \ D

def Realizes (U : Finset α) (supports : Finset (Finset α))
    (L : Finset (Finset α)) : Prop :=
  IsLaminar L ∧ (∀ A ∈ L, A.Nonempty ∧ A ⊆ U) ∧
    (∀ x ∈ U, ({x} : Finset α) ∈ L) ∧ (U.Nonempty → U ∈ L) ∧
    ∀ S ∈ supports, DolloCover L S

omit [DecidableEq α] in
theorem compatible_symm {A B : Finset α} (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

end Dollo1
