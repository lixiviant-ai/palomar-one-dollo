module

public import Dollo1.Defs

/-! Hasse-sibling restriction of the candidate list.
If `A ∪ B` (disjoint, `A` nonempty) is a clade of a laminar `C` and `B, P ∈ C` with `A ⊂ P`, then
`A ∪ B ⊆ P`. Applied to a minimal new merge `A ∪ B` with `A, B` old clades, every old clade strictly
above `A` (or `B`) contains `A ∪ B`, so `A` and `B` have the same parent in the Hasse tree of `H`:
only sibling pairs need to be tested. Only laminarity is used. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem merge_part_sibling {C : Finset (Finset α)} {A B P : Finset α}
    (hC : IsLaminar C) (hB : B ∈ C) (hP : P ∈ C) (hAB : A ∪ B ∈ C)
    (hd : Disjoint A B) (ha : A.Nonempty) (hAP : A ⊂ P) : A ∪ B ⊆ P := by
  rcases hC P hP (A ∪ B) hAB with hdis | hPD | hDP
  · obtain ⟨x, hx⟩ := ha
    exact False.elim (Finset.disjoint_left.mp hdis (hAP.subset hx) (Finset.mem_union_left B hx))
  · obtain ⟨x, hxP, hxA⟩ := Finset.exists_of_ssubset hAP
    have hxB : x ∈ B := by
      rcases Finset.mem_union.mp (hPD hxP) with h | h
      · exact False.elim (hxA h)
      · exact h
    rcases hC P hP B hB with hdis' | hPB | hBP
    · exact False.elim (Finset.disjoint_left.mp hdis' hxP hxB)
    · obtain ⟨y, hy⟩ := ha
      exact False.elim (Finset.disjoint_left.mp hd hy (hPB (hAP.subset hy)))
    · exact Finset.union_subset hAP.subset hBP
  · exact hDP

/-- Both parts of a merge have exactly the same strict upper bounds among old clades. -/
theorem merge_parts_are_siblings {C H : Finset (Finset α)} {A B : Finset α}
    (hC : IsLaminar C) (hHC : H ⊆ C) (hA : A ∈ H) (hB : B ∈ H) (hAB : A ∪ B ∈ C)
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∀ P ∈ H, (A ⊂ P → A ∪ B ⊆ P) ∧ (B ⊂ P → A ∪ B ⊆ P) := by
  intro P hP
  refine ⟨merge_part_sibling hC (hHC hB) (hHC hP) hAB hd ha, fun hBP => ?_⟩
  have h := merge_part_sibling hC (hHC hA) (hHC hP) (Finset.union_comm A B ▸ hAB) hd.symm hb hBP
  exact Finset.union_comm B A ▸ h

end Dollo1
