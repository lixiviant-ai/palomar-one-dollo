module

public import Dollo1.Normalization

/-! Exact crossed-support forcing for one gain and one loss; no search or numerics.
If a realization contains a clade `F` and a support `S` crosses `F`, then the gain clade
of `S` is exactly `S ∪ F` and its loss clade is exactly `F \ S`. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem overlap_of_not_compatible {A B : Finset α} (h : ¬ Compatible A B) :
    Overlap A B := by
  have hnd : ¬ Disjoint A B := fun hd => h (Or.inl hd)
  obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hnd
  exact ⟨⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩,
    Finset.sdiff_nonempty.mpr (fun hab => h (Or.inr (Or.inl hab))),
    Finset.sdiff_nonempty.mpr (fun hba => h (Or.inr (Or.inr hba)))⟩

/-- Any proposed pair of event clades equals the forced pair. -/
theorem crossed_events_unique {C : Finset (Finset α)} {S F G D : Finset α}
    (hC : IsLaminar C) (hF : F ∈ C) (hG : G ∈ C) (hD : D ∈ C)
    (hSeq : S = G \ D) (hcross : ¬ Compatible S F) :
    S ∪ F = G ∧ F \ S = D := by
  have ho := overlap_of_not_compatible hcross
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := ho
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb hc
  have hSG : ∀ x, x ∈ S ↔ x ∈ G ∧ x ∉ D := by
    intro x; rw [hSeq, Finset.mem_sdiff]
  rcases hC G hG F hF with hdis | hGF | hFG
  · exact False.elim (Finset.disjoint_left.mp hdis ((hSG a).mp ha.1).1 ha.2)
  · exact False.elim (hb.2 (hGF ((hSG b).mp hb.1).1))
  rcases hC D hD F hF with hdis | hDF | hFD
  · exact False.elim (hc.2 ((hSG c).mpr ⟨hFG hc.1, fun hcD =>
      Finset.disjoint_left.mp hdis hcD hc.1⟩))
  · have hDeq : F \ S = D := by
      ext x
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨hxF, hxS⟩
        by_contra hxD
        exact hxS ((hSG x).mpr ⟨hFG hxF, hxD⟩)
      · intro hxD
        exact ⟨hDF hxD, fun hxS => ((hSG x).mp hxS).2 hxD⟩
    have hGeq : S ∪ F = G := by
      ext x
      rw [Finset.mem_union]
      constructor
      · rintro (hxS | hxF)
        · exact ((hSG x).mp hxS).1
        · exact hFG hxF
      · intro hxG
        by_cases hxD : x ∈ D
        · exact Or.inr (hDF hxD)
        · exact Or.inl ((hSG x).mpr ⟨hxG, hxD⟩)
    exact ⟨hGeq, hDeq⟩
  · exact False.elim (((hSG a).mp ha.1).2 (hFD ha.2))

/-- The Dollo forcing lemma: a crossing pins both event clades. -/
theorem crossed_support_forces {C : Finset (Finset α)} {S F : Finset α}
    (hC : IsLaminar C) (hF : F ∈ C) (hS : DolloCover C S)
    (hcross : ¬ Compatible S F) : S ∪ F ∈ C ∧ F \ S ∈ C := by
  rcases hS with h0 | hSC | ⟨G, hG, D, hD, hDG, hSeq⟩
  · subst S
    exact False.elim (hcross (Or.inl (by simp)))
  · exact False.elim (hcross (hC S hSC F hF))
  obtain ⟨hg,hd⟩ := crossed_events_unique hC hF hG hD hSeq hcross
  exact ⟨hg ▸ hG, hd ▸ hD⟩

def forceSet (H : Finset (Finset α)) (S F : Finset α) : Finset (Finset α) :=
  insert (S ∪ F) (insert (F \ S) H)

theorem forceSet_subset_model {C H supports : Finset (Finset α)} {S F : Finset α}
    (hC : IsLaminar C) (hHC : H ⊆ C) (hcov : CoversAll C supports)
    (hS : S ∈ supports) (hF : F ∈ H) (hcross : ¬ Compatible S F) :
    forceSet H S F ⊆ C := by
  have hp := crossed_support_forces hC (hHC hF) (hcov S hS) hcross
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · exact hp.1
  rcases Finset.mem_insert.mp hA' with rfl | hAH
  · exact hp.2
  · exact hHC hAH

theorem forceSet_nonempty {H : Finset (Finset α)} {S F : Finset α}
    (hne : ∀ A ∈ H, A.Nonempty) (hcross : ¬ Compatible S F) :
    ∀ A ∈ forceSet H S F, A.Nonempty := by
  have ho := overlap_of_not_compatible hcross
  intro A hA
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · exact ho.1.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
  rcases Finset.mem_insert.mp hA' with rfl | hAH
  · exact ho.2.2
  · exact hne A hAH

end Dollo1
