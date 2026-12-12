module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Dollo1.Defs

/-! Every laminar family containing all singletons admits a binary refinement. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- Every clade of size at least two is the disjoint union of two nonempty clades. -/
def Binary (C : Finset (Finset α)) : Prop :=
  ∀ A ∈ C, 2 ≤ A.card → ∃ B₁ ∈ C, ∃ B₂ ∈ C, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A ∧
    B₁.Nonempty ∧ B₂.Nonempty

open Classical in
/-- A maximum-size laminar extension is binary. -/
theorem binary_of_maximal (U : Finset α) (C : Finset (Finset α))
    (hL : IsLaminar C) (hU : ∀ A ∈ C, A ⊆ U) (hs : ∀ x ∈ U, ({x} : Finset α) ∈ C)
    (hmax : ∀ D : Finset (Finset α), C ⊆ D → IsLaminar D → (∀ A ∈ D, A ⊆ U) → D.card ≤ C.card) :
    Binary C := by
  intro A hA h2
  -- proper sub-clades of A
  set P := C.filter (fun B => B ⊂ A) with hP
  have hne : P.Nonempty := by
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨{x}, Finset.mem_filter.mpr ⟨hs x (hU A hA hx), ?_⟩⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    intro h; rw [← h] at h2; simp at h2
  obtain ⟨B₁, hB₁, hmaxB⟩ := P.exists_max_image Finset.card hne
  obtain ⟨hB₁C, hB₁A⟩ := Finset.mem_filter.mp hB₁
  -- the complement of B₁ in A is laminar with everything
  have hlam : IsLaminar (insert (A \ B₁) C) := by
    have key : ∀ D ∈ C, Disjoint D (A \ B₁) ∨ D ⊆ A \ B₁ ∨ A \ B₁ ⊆ D := by
      intro D hD
      rcases hL D hD A hA with h | h | h
      · exact Or.inl (Finset.disjoint_of_subset_right Finset.sdiff_subset h)
      · rcases hL D hD B₁ hB₁C with h' | h' | h'
        · exact Or.inr (Or.inl (Finset.subset_sdiff.mpr ⟨h, h'⟩))
        · exact Or.inl (Finset.disjoint_of_subset_left h' Finset.disjoint_sdiff)
        · by_cases hDA : D = A
          · subst hDA; exact Or.inr (Or.inr Finset.sdiff_subset)
          · have hDP : D ∈ P := Finset.mem_filter.mpr ⟨hD, Finset.ssubset_iff_subset_ne.mpr ⟨h, hDA⟩⟩
            have hc := hmaxB D hDP
            rcases eq_or_lt_of_le (show B₁ ≤ D from h') with heq | hlt
            · subst heq; exact Or.inl (Finset.disjoint_sdiff)
            · exact absurd (Finset.card_lt_card hlt) (by omega)
      · exact Or.inr (Or.inr (Finset.sdiff_subset.trans h))
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hX <;> rcases Finset.mem_insert.mp hY with rfl | hY
    · exact Or.inr (Or.inl (Finset.Subset.refl _))
    · rcases key Y hY with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact key X hX
    · exact hL X hX Y hY
  have hmem : A \ B₁ ∈ C := by
    by_contra hnot
    have := hmax (insert (A \ B₁) C) (Finset.subset_insert _ _) hlam (by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact Finset.sdiff_subset.trans (hU A hA)
      · exact hU X hX)
    rw [Finset.card_insert_of_notMem hnot] at this; omega
  have hB₁ne : B₁.Nonempty := by
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hxP : ({x} : Finset α) ∈ P := Finset.mem_filter.mpr ⟨hs x (hU A hA hx),
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx,
        by intro h; rw [← h] at h2; simp at h2⟩⟩
    have := hmaxB _ hxP
    rw [Finset.card_singleton] at this
    exact Finset.card_pos.mp (by omega)
  refine ⟨B₁, hB₁C, A \ B₁, hmem, Finset.disjoint_sdiff, ?_, hB₁ne, ?_⟩
  · exact Finset.union_sdiff_of_subset hB₁A.subset
  · exact Finset.sdiff_nonempty.mpr (fun h => hB₁A.ne (le_antisymm hB₁A.subset h))

open Classical in
/-- Binarization: a laminar family with all singletons extends to a binary laminar family. -/
theorem exists_binary_refinement (U : Finset α) (C : Finset (Finset α))
    (hL : IsLaminar C) (hU : ∀ A ∈ C, A ⊆ U) (hs : ∀ x ∈ U, ({x} : Finset α) ∈ C) :
    ∃ C' : Finset (Finset α), C ⊆ C' ∧ IsLaminar C' ∧ (∀ A ∈ C', A ⊆ U) ∧ Binary C' := by
  set F := (U.powerset.powerset).filter (fun D => C ⊆ D ∧ IsLaminar D) with hF
  have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun A hA => Finset.mem_powerset.mpr (hU A hA)), Finset.Subset.refl C, hL⟩
  obtain ⟨C', hC'F, hmax⟩ := F.exists_max_image Finset.card ⟨C, hCF⟩
  obtain ⟨hpow, hsub, hlam⟩ := Finset.mem_filter.mp hC'F
  have hU' : ∀ A ∈ C', A ⊆ U := fun A hA => Finset.mem_powerset.mp (Finset.mem_powerset.mp hpow hA)
  refine ⟨C', hsub, hlam, hU', binary_of_maximal U C' hlam hU' (fun x hx => hsub (hs x hx)) ?_⟩
  intro D hD hDL hDU
  exact hmax D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun A hA => Finset.mem_powerset.mpr (hDU A hA)), hsub.trans hD, hDL⟩)

end Dollo1
