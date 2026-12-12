module

public import Dollo1.Normalization
public import Dollo1.Binarization

/-! Refine a closed-family extension to a binary hierarchy on the taxon set. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

def Bounded (U : Finset α) (L : Finset (Finset α)) : Prop := ∀ A ∈ L, A ⊆ U

def HasSingletons (U : Finset α) (L : Finset (Finset α)) : Prop :=
  ∀ x ∈ U, ({x} : Finset α) ∈ L

theorem restrict_laminar {L : Finset (Finset α)} (hL : IsLaminar L) (U : Finset α) :
    IsLaminar (L.image (fun A => A ∩ U)) := by
  intro A hA B hB
  obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hB
  exact inner_compatible U (hL A hAL B hBL)

theorem restrict_cover {L : Finset (Finset α)} {S U : Finset α}
    (hSU : S ⊆ U) (hcov : DolloCover L S) :
    DolloCover (L.image (fun A => A ∩ U)) S := by
  rcases hcov with h0 | hSL | ⟨G, hG, D, hD, hDG, hS⟩
  · exact Or.inl h0
  · right; left
    exact Finset.inter_eq_left.mpr hSU ▸ Finset.mem_image_of_mem (fun A => A ∩ U) hSL
  · right; right
    refine ⟨G ∩ U, Finset.mem_image_of_mem _ hG, D ∩ U, Finset.mem_image_of_mem _ hD,
      Finset.inter_subset_inter_right hDG, ?_⟩
    rw [← inner_sdiff, ← hS, Finset.inter_eq_left.mpr hSU]

theorem binary_closed_extension {U : Finset α} {supports H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hs : HasSingletons U H) (hSU : Bounded U supports)
    (hclosed : ClosedFor supports H) (hfeas : Feasible supports) :
    ∃ C : Finset (Finset α), IsLaminar C ∧ H ⊆ C ∧ Bounded U C ∧
      Binary C ∧ CoversAll C supports := by
  obtain ⟨L, hL, hHL, hcov⟩ := closed_family_safe hH hne hclosed hfeas
  let K := L.image (fun A => A ∩ U)
  have hK : IsLaminar K := restrict_laminar hL U
  have hKU : Bounded U K := by
    intro A hA
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.inter_subset_right
  have hHK : H ⊆ K := by
    intro A hA
    exact Finset.inter_eq_left.mpr (hHU A hA) ▸
      Finset.mem_image_of_mem (fun B => B ∩ U) (hHL hA)
  obtain ⟨C, hKC, hC, hCU, hbin⟩ := exists_binary_refinement U K hK hKU
    (fun x hx => hHK (hs x hx))
  refine ⟨C, ?_, hHK.trans hKC, hCU, hbin, ?_⟩
  · exact hC
  · intro S hS
    exact cover_mono hKC (restrict_cover (hSU S hS) (hcov S hS))

end Dollo1
