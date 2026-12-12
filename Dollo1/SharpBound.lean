module

public import Dollo1.LaminarBound

/-! A sharp bound on the number of distinct clades, including singletons and the root. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- Split at a largest proper clade. Every other proper clade lies on one side
of the split, so the two inductive bounds leave room for exactly one root. -/
theorem laminar_card_sharp {U : Finset α} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    H.card ≤ 2 * U.card - 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing H with
  | _ U ih =>
    let P := H.erase U
    have hsize : H.card - 1 ≤ P.card := Finset.pred_card_le_card_erase
    by_cases hp : P.Nonempty
    · obtain ⟨A, hA, hmax⟩ := P.exists_max_image Finset.card hp
      obtain ⟨hneU, hAH⟩ := Finset.mem_erase.mp hA
      have hAU := Finset.ssubset_iff_subset_ne.mpr ⟨hHU A hAH, hneU⟩
      have ha := Finset.card_pos.mpr (hne A hAH)
      have hlt := Finset.card_lt_card hAU
      have hdiff := Finset.card_sdiff_of_subset hAU.subset
      have hcomp : U \ A ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => by
          rw [he] at hdiff
          omega⟩
      have bound (K : Finset (Finset α)) (hk : K ⊆ P) (V : Finset α) (hv : V ⊂ U)
          (hb : Bounded V K) : K.card ≤ 2 * V.card - 1 := by
        have hkH : K ⊆ H := hk.trans (Finset.erase_subset _ _)
        exact ih V hv (fun X hx Y hy => hH X (hkH hx) Y (hkH hy))
          (fun X hx => hne X (hkH hx)) hb
      have left := bound (P.filter fun B => B ⊆ A) (Finset.filter_subset _ _) A hAU
        (fun _ hb => (Finset.mem_filter.mp hb).2)
      have right := bound (P.filter fun B => ¬ B ⊆ A) (Finset.filter_subset _ _) (U \ A) hcomp
        (by
          intro B hb
          obtain ⟨hBP, hBA⟩ := Finset.mem_filter.mp hb
          have hBH := (Finset.mem_erase.mp hBP).2
          refine Finset.subset_sdiff.mpr ⟨hHU B hBH, ?_⟩
          rcases hH B hBH A hAH with hd | h | h
          · exact hd
          · exact False.elim (hBA h)
          · exact False.elim (hBA (Finset.eq_of_subset_of_card_le h (hmax B hBP)).symm.subset))
      have hsum := Finset.card_filter_add_card_filter_not (s := P) (fun B => B ⊆ A)
      omega
    · have hempty : P.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hp)
      by_cases h : H.Nonempty
      · obtain ⟨A, hA⟩ := h
        have := Finset.card_pos.mpr ((hne A hA).mono (hHU A hA))
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
        exact Nat.zero_le _

end Dollo1
