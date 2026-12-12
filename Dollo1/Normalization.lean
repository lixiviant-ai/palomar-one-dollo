module

public import Dollo1.Grafting

/-! Simultaneous insertion of a laminar family compatible with every support. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

def CoversAll (L supports : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, DolloCover L S

def Feasible (supports : Finset (Finset α)) : Prop :=
  ∃ L : Finset (Finset α), IsLaminar L ∧ CoversAll L supports

theorem cover_mono {L K : Finset (Finset α)} {S : Finset α}
    (hLK : L ⊆ K) (hS : DolloCover L S) : DolloCover K S := by
  rcases hS with h0 | hSL | ⟨G, hG, D, hD, hDG, hS⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (hLK hSL))
  · exact Or.inr (Or.inr ⟨G, hLK hG, D, hLK hD, hDG, hS⟩)

theorem graft_compatible_new (L : Finset (Finset α)) (F : Finset α) (r : α)
    {A : Finset α} (hA : A ∈ graft L F r) : Compatible A F := by
  rcases Finset.mem_union.mp hA with h | h
  · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h
    by_cases hr : r ∈ B
    · right; right
      intro x hx
      exact (mem_outer F r x B).mpr (Or.inr ⟨hr, hx⟩)
    · left
      simp only [outer, hr, ite_false, Finset.union_empty]
      exact Finset.disjoint_left.mpr fun _ hx hf => (Finset.mem_sdiff.mp hx).2 hf
  · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (Or.inl Finset.inter_subset_right)

theorem laminar_insert {L : Finset (Finset α)} (hL : IsLaminar L) {F : Finset α}
    (hF : ∀ A ∈ L, Compatible A F) : IsLaminar (insert F L) := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hAL <;>
    rcases Finset.mem_insert.mp hB with rfl | hBL
  · exact Or.inr (Or.inl (Finset.Subset.refl _))
  · exact compatible_symm (hF B hBL)
  · exact hF A hAL
  · exact hL A hAL B hBL

theorem adjoin_one {L H supports : Finset (Finset α)} {F : Finset α}
    (hL : IsLaminar L) (hH : H ⊆ L) (hS : CoversAll L supports) (hne : F.Nonempty)
    (hHF : ∀ A ∈ H, Compatible A F) (hSF : ∀ S ∈ supports, Compatible S F) :
    ∃ K : Finset (Finset α), IsLaminar K ∧ insert F H ⊆ K ∧ CoversAll K supports := by
  obtain ⟨r, hr⟩ := hne
  let K := insert F (graft L F r)
  refine ⟨K, laminar_insert (graft_laminar hL F r) (fun A hA =>
    graft_compatible_new L F r hA), ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (graft_retains hr (hH hA) (hHF A hA))
  · intro S hS'
    exact cover_mono (Finset.subset_insert _ _)
      (graft_covers hr (hS S hS') (hSF S hS'))

theorem adjoin_compatible_family (H : Finset (Finset α))
    {supports : Finset (Finset α)} (hH : IsLaminar H) (hne : ∀ F ∈ H, F.Nonempty)
    (hcompat : ∀ S ∈ supports, ∀ F ∈ H, Compatible S F) (hfeas : Feasible supports) :
    ∃ L : Finset (Finset α), IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports := by
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL, hS⟩ := hfeas
    exact ⟨L, hL, Finset.empty_subset _, hS⟩
  | @insert F H hnot ih =>
    have hsub : H ⊆ insert F H := Finset.subset_insert _ _
    obtain ⟨L, hL, hHL, hS⟩ := ih
      (fun A hA B hB => hH A (hsub hA) B (hsub hB))
      (fun A hA => hne A (hsub hA))
      (fun S hS A hA => hcompat S hS A (hsub hA))
    exact adjoin_one hL hHL hS (hne F (Finset.mem_insert_self _ _))
      (fun A hA => hH A (hsub hA) F (Finset.mem_insert_self _ _))
      (fun S hS => hcompat S hS F (Finset.mem_insert_self _ _))

def ClosedFor (supports H : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, DolloCover H S ∨ ∀ F ∈ H, Compatible S F

/-- The structural door: a consistent closed forced family is safe for every SAT instance. -/
theorem closed_family_safe {supports H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ F ∈ H, F.Nonempty) (hclosed : ClosedFor supports H)
    (hfeas : Feasible supports) :
    ∃ L : Finset (Finset α), IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports := by
  classical
  let unresolved := supports.filter (fun S => ¬ DolloCover H S)
  have hunres : Feasible unresolved := by
    obtain ⟨L, hL, hS⟩ := hfeas
    exact ⟨L, hL, fun S hS' => hS S (Finset.mem_filter.mp hS').1⟩
  have hcomp : ∀ S ∈ unresolved, ∀ F ∈ H, Compatible S F := by
    intro S hS
    obtain ⟨hS', hnot⟩ := Finset.mem_filter.mp hS
    exact (hclosed S hS').resolve_left hnot
  obtain ⟨L, hL, hHL, hS⟩ := adjoin_compatible_family H hH hne hcomp hunres
  refine ⟨L, hL, hHL, ?_⟩
  intro S hS'
  by_cases hcov : DolloCover H S
  · exact cover_mono hHL hcov
  · exact hS S (Finset.mem_filter.mpr ⟨hS', hcov⟩)

end Dollo1
