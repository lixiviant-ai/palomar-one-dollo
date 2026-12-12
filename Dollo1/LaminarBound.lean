module

public import Dollo1.BinaryExtension
public import Mathlib.Data.Finset.Prod

/-! A deliberately conservative polynomial bound, avoiding a separate tree-count lemma. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- Encode a nonempty clade by a chosen member and its cardinality. Equal codes
force equal clades by laminarity. The sharp bound is 2n-1; this n(n+1) bound suffices. -/
theorem laminar_card_bound {U : Finset α} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    H.card ≤ U.card * (U.card + 1) := by
  classical
  let f : {A // A ∈ H} → α × ℕ := fun A => ((hne A.1 A.2).choose, A.1.card)
  have hf : Function.Injective f := by
    intro A B heq
    have hx : (hne A.1 A.2).choose = (hne B.1 B.2).choose := congrArg Prod.fst heq
    have hc : A.1.card = B.1.card := congrArg Prod.snd heq
    have ha : (hne A.1 A.2).choose ∈ A.1 := (hne A.1 A.2).choose_spec
    have hb : (hne A.1 A.2).choose ∈ B.1 := hx ▸ (hne B.1 B.2).choose_spec
    apply Subtype.ext
    rcases hH A.1 A.2 B.1 B.2 with hd | hab | hba
    · exact False.elim (Finset.disjoint_left.mp hd ha hb)
    · exact Finset.eq_of_subset_of_card_le hab (by omega)
    · exact (Finset.eq_of_subset_of_card_le hba (by omega)).symm
  have hm : H.attach.image f ⊆ U ×ˢ Finset.range (U.card + 1) := by
    intro p hp
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_product.mpr
    constructor
    · exact hHU A.1 A.2 (hne A.1 A.2).choose_spec
    · apply Finset.mem_range.mpr
      have := Finset.card_le_card (hHU A.1 A.2)
      change A.1.card < U.card + 1
      omega
  have hc := Finset.card_le_card hm
  simpa only [Finset.card_image_of_injective _ hf, Finset.card_attach,
    Finset.card_product, Finset.card_range] using hc

end Dollo1
