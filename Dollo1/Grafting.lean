module

public import Dollo1.Defs

/-! Algebraic clade grafting: collapse a set to a representative, then expand it. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

def outer (F : Finset α) (r : α) (A : Finset α) : Finset α :=
  (A \ F) ∪ if r ∈ A then F else ∅

theorem mem_outer (F : Finset α) (r x : α) (A : Finset α) :
    x ∈ outer F r A ↔ (x ∈ A ∧ x ∉ F) ∨ (r ∈ A ∧ x ∈ F) := by
  by_cases h : r ∈ A
  · simp [outer, h]
    tauto
  · simp [outer, h]

theorem outer_mono (F : Finset α) (r : α) {A B : Finset α} (h : A ⊆ B) :
    outer F r A ⊆ outer F r B := by
  intro x hx
  simp only [mem_outer] at hx ⊢
  rcases hx with ⟨ha, hf⟩ | ⟨hr, hf⟩
  · exact Or.inl ⟨h ha, hf⟩
  · exact Or.inr ⟨h hr, hf⟩

theorem outer_union (F : Finset α) (r : α) (A B : Finset α) :
    outer F r (A ∪ B) = outer F r A ∪ outer F r B := by
  ext x
  simp only [mem_outer, Finset.mem_union]
  tauto

theorem outer_disjoint (F : Finset α) (r : α)
    {A B : Finset α} (h : Disjoint A B) : Disjoint (outer F r A) (outer F r B) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hy
  simp only [mem_outer] at hx hy
  rcases hx with ⟨ha, hf⟩ | ⟨ha, hf⟩ <;> rcases hy with ⟨hb, hg⟩ | ⟨hb, hg⟩
  · exact h ha hb
  · exact hf hg
  · exact hg hf
  · exact h ha hb

theorem outer_compatible (F : Finset α) (r : α)
    {A B : Finset α} (h : Compatible A B) : Compatible (outer F r A) (outer F r B) := by
  rcases h with hd | hab | hba
  · exact Or.inl (outer_disjoint F r hd)
  · exact Or.inr (Or.inl (outer_mono F r hab))
  · exact Or.inr (Or.inr (outer_mono F r hba))

theorem inner_outer_compatible (F : Finset α) (r : α) (A B : Finset α) :
    Compatible (outer F r A) (B ∩ F) := by
  by_cases hr : r ∈ A
  · right; right
    intro x hx
    simp only [outer, hr, ite_true, Finset.mem_union]
    exact Or.inr (Finset.mem_inter.mp hx).2
  · left
    simp only [outer, hr, ite_false, Finset.union_empty]
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2

theorem inner_compatible (F : Finset α) {A B : Finset α} (h : Compatible A B) :
    Compatible (A ∩ F) (B ∩ F) := by
  rcases h with hd | hab | hba
  · exact Or.inl (hd.mono Finset.inter_subset_left Finset.inter_subset_left)
  · right; left
    exact Finset.inter_subset_inter_right hab
  · right; right
    exact Finset.inter_subset_inter_right hba

def graft (L : Finset (Finset α)) (F : Finset α) (r : α) : Finset (Finset α) :=
  L.image (outer F r) ∪ L.image (fun A => A ∩ F)

theorem graft_laminar {L : Finset (Finset α)} (hL : IsLaminar L) (F : Finset α) (r : α) :
    IsLaminar (graft L F r) := by
  intro A hA B hB
  rcases Finset.mem_union.mp hA with ha | ha <;>
    rcases Finset.mem_union.mp hB with hb | hb
  · obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hb
    exact outer_compatible F r (hL A hAL B hBL)
  · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hb
    exact inner_outer_compatible F r A B
  · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hb
    exact compatible_symm (inner_outer_compatible F r B A)
  · obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hb
    exact inner_compatible F (hL A hAL B hBL)

theorem outer_fixed_disjoint (F : Finset α) (r : α) (hr : r ∈ F)
    {A : Finset α} (h : Disjoint A F) : outer F r A = A := by
  have hra : r ∉ A := fun ha => Finset.disjoint_left.mp h ha hr
  simp only [outer, hra, ite_false, Finset.union_empty]
  ext x
  simp only [Finset.mem_sdiff]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hf => Finset.disjoint_left.mp h hx hf⟩⟩

theorem outer_fixed_contains (F : Finset α) (r : α) (hr : r ∈ F)
    {A : Finset α} (h : F ⊆ A) : outer F r A = A := by
  ext x
  rw [mem_outer]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, hf⟩)
    · exact ha
    · exact h hf
  · intro ha
    by_cases hf : x ∈ F
    · exact Or.inr ⟨h hr, hf⟩
    · exact Or.inl ⟨ha, hf⟩

theorem graft_retains {L : Finset (Finset α)} {A F : Finset α} {r : α}
    (hr : r ∈ F) (hA : A ∈ L) (hcompat : Compatible A F) : A ∈ graft L F r := by
  rcases hcompat with hd | haf | hfa
  · apply Finset.mem_union_left
    exact outer_fixed_disjoint F r hr hd ▸ Finset.mem_image_of_mem (outer F r) hA
  · apply Finset.mem_union_right
    exact Finset.inter_eq_left.mpr haf ▸ Finset.mem_image_of_mem (fun B => B ∩ F) hA
  · apply Finset.mem_union_left
    exact outer_fixed_contains F r hr hfa ▸ Finset.mem_image_of_mem (outer F r) hA


/-- The collapse map commutes with set difference unconditionally. -/
theorem outer_sdiff (F : Finset α) (r : α) (A B : Finset α) :
    outer F r (A \ B) = outer F r A \ outer F r B := by
  ext x
  simp only [mem_outer, Finset.mem_sdiff]
  tauto

theorem inner_sdiff (F A B : Finset α) : (A \ B) ∩ F = (A ∩ F) \ (B ∩ F) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Grafting preserves every clade-difference cover of a support compatible with `F`. -/
theorem graft_covers {L : Finset (Finset α)} {S F : Finset α} {r : α}
    (hr : r ∈ F) (hS : DolloCover L S) (hcompat : Compatible S F) :
    DolloCover (graft L F r) S := by
  rcases hS with h0 | hSL | ⟨G, hG, D, hD, hDG, hS⟩
  · exact Or.inl h0
  · right; left
    rcases hcompat with hd | hsf | hfs
    · apply Finset.mem_union_left
      exact outer_fixed_disjoint F r hr hd ▸ Finset.mem_image_of_mem (outer F r) hSL
    · apply Finset.mem_union_right
      exact Finset.inter_eq_left.mpr hsf ▸ Finset.mem_image_of_mem (fun B => B ∩ F) hSL
    · apply Finset.mem_union_left
      exact outer_fixed_contains F r hr hfs ▸ Finset.mem_image_of_mem (outer F r) hSL
  · right; right
    rcases hcompat with hd | hsf | hfs
    · refine ⟨outer F r G, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hG),
        outer F r D, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hD),
        outer_mono F r hDG, ?_⟩
      rw [← outer_sdiff, ← hS, outer_fixed_disjoint F r hr hd]
    · refine ⟨G ∩ F, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hG),
        D ∩ F, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hD),
        Finset.inter_subset_inter_right hDG, ?_⟩
      rw [← inner_sdiff, ← hS, Finset.inter_eq_left.mpr hsf]
    · refine ⟨outer F r G, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hG),
        outer F r D, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hD),
        outer_mono F r hDG, ?_⟩
      rw [← outer_sdiff, ← hS, outer_fixed_contains F r hr hfs]

end Dollo1
