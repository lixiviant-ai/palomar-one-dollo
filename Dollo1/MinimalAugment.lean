module

public import Dollo1.BinaryExtension

/-! A minimum new nonempty clade in a binary refinement merges two old clades. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem cover_of_nonempty_members {C H : Finset (Finset α)} {S : Finset α}
    (hmem : ∀ A ∈ C, A.Nonempty → A ∈ H) (hcov : DolloCover C S) :
    DolloCover H S := by
  rcases hcov with h0 | hSC | ⟨G, hG, D, hD, hDG, hS⟩
  · exact Or.inl h0
  · by_cases hs : S.Nonempty
    · exact Or.inr (Or.inl (hmem S hSC hs))
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hs)
  · by_cases hg : G.Nonempty
    · by_cases hd : D.Nonempty
      · exact Or.inr (Or.inr ⟨G, hmem G hG hg, D, hmem D hD hd, hDG, hS⟩)
      · have hd0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hd
        have hs : S = G := by rw [hS, hd0, Finset.sdiff_empty]
        exact Or.inr (Or.inl (hs ▸ hmem G hG hg))
    · have hg0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
      left
      rw [hS, hg0, Finset.empty_sdiff]

theorem exists_new_nonempty {C H supports : Finset (Finset α)}
    (hcov : CoversAll C supports) (hnot : ¬ CoversAll H supports) :
    ∃ B ∈ C, B.Nonempty ∧ B ∉ H := by
  by_contra h
  push Not at h
  exact hnot (fun S hS => cover_of_nonempty_members h (hcov S hS))

theorem minimal_new_merge {U : Finset α} {C H : Finset (Finset α)}
    (hCU : Bounded U C) (hbin : Binary C) (hs : HasSingletons U H)
    (hnew : ∃ B ∈ C, B.Nonempty ∧ B ∉ H) :
    ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      A ∪ B ∈ C ∧ A ∪ B ∉ H := by
  classical
  let new := C.filter (fun B => B.Nonempty ∧ B ∉ H)
  have hn : new.Nonempty := by
    obtain ⟨B, hB, hne, hnot⟩ := hnew
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, hne, hnot⟩⟩
  obtain ⟨D, hD, hmin⟩ := new.exists_min_image Finset.card hn
  obtain ⟨hDC, hDne, hDH⟩ := Finset.mem_filter.mp hD
  have hD2 : 2 ≤ D.card := by
    by_contra hsmall
    have hcard : D.card = 1 := by have := hDne.card_pos; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    apply hDH
    rw [hx]
    exact hs x (hCU D hDC (hx.symm ▸ Finset.mem_singleton_self x))
  obtain ⟨A, hAC, B, hBC, hd, hAB, ha, hb⟩ := hbin D hDC hD2
  have hc : D.card = A.card + B.card := by rw [← hAB, Finset.card_union_of_disjoint hd]
  have old : ∀ E ∈ C, E.Nonempty → E.card < D.card → E ∈ H := by
    intro E hEC hEne hlt
    by_contra hEH
    have := hmin E (Finset.mem_filter.mpr ⟨hEC, hEne, hEH⟩)
    omega
  have hAH : A ∈ H := old A hAC ha (by have := hb.card_pos; omega)
  have hBH : B ∈ H := old B hBC hb (by have := ha.card_pos; omega)
  exact ⟨A, hAH, B, hBH, hd, ha, hb, hAB.symm ▸ hDC, hAB.symm ▸ hDH⟩

end Dollo1
