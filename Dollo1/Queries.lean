module

public import Dollo1.Main
public import Dollo1.Seeds

/-! Avoiding a loss and finding a deletion-minimal infeasible panel. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem loss_avoidance {U S : Finset α} {supports : Finset (Finset α)}
    (hSU : Bounded U supports) (hf : Feasible supports) (hs : S ∈ supports) (hne : S.Nonempty) :
    (∃ L, IsLaminar L ∧ S ∈ L ∧ CoversAll L supports) ↔
      ∃ K, saturate supports (U.card * (U.card + 1) + 1) {S} = some K := by
  have h := seed_extension_iff (H := {S}) hSU
    (by simpa using hne) (by simpa [Bounded] using hSU S hs)
  simpa only [Finset.singleton_subset_iff, hf, true_and] using h

noncomputable def trimPanel (U : Finset α) :
    List (Finset α) → Finset (Finset α) → Finset (Finset α)
  | [], A => A
  | x :: xs, A => trimPanel U xs (if decide U (A.erase x) then A else A.erase x)

theorem feasible_down {A B : Finset (Finset α)} (h : A ⊆ B) (hf : Feasible B) :
    Feasible A := by
  obtain ⟨L,hl,hc⟩ := hf
  exact ⟨L,hl,fun S hs => hc S (h hs)⟩

theorem trimPanel_spec (U : Finset α) (xs : List (Finset α)) (A : Finset (Finset α))
    (hu : Bounded U A) (hn : ¬ Feasible A) :
    trimPanel U xs A ⊆ A ∧ ¬ Feasible (trimPanel U xs A) ∧
      ∀ S ∈ xs, S ∈ trimPanel U xs A → Feasible ((trimPanel U xs A).erase S) := by
  induction xs generalizing A with
  | nil => exact ⟨Finset.Subset.refl _, hn, by simp⟩
  | cons x xs ih =>
    have he : Bounded U (A.erase x) := fun S hs => hu S (Finset.mem_erase.mp hs).2
    rw [trimPanel]
    by_cases h : decide U (A.erase x) = true
    · rw [ite_eq_left h]
      obtain ⟨hsub,hno,hmin⟩ := ih A hu hn
      refine ⟨hsub,hno,?_⟩
      intro S hs hm
      rcases List.mem_cons.mp hs with rfl | hs
      · exact feasible_down (Finset.erase_subset_erase _ hsub) ((decide_correct U _ he).mp h)
      exact hmin S hs hm
    · rw [ite_eq_right h]
      obtain ⟨hsub,hno,hmin⟩ := ih _ he (fun hf => h ((decide_correct U _ he).mpr hf))
      refine ⟨hsub.trans (Finset.erase_subset _ _),hno,?_⟩
      intro S hs hm
      rcases List.mem_cons.mp hs with rfl | hs
      · exact False.elim ((Finset.mem_erase.mp (hsub hm)).1 rfl)
      exact hmin S hs hm

theorem minimal_conflict (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (hn : ¬ Feasible supports) :
    ∃ K, K = trimPanel U supports.toList supports ∧ K ⊆ supports ∧
      ¬ Feasible K ∧ ∀ A ⊂ K, Feasible A := by
  obtain ⟨hs,hno,hm⟩ := trimPanel_spec U supports.toList supports hSU hn
  refine ⟨_,rfl,hs,hno,?_⟩
  intro A ha
  obtain ⟨S,hS,hout⟩ := Finset.exists_of_ssubset ha
  exact feasible_down (Finset.subset_erase.mpr ⟨ha.subset,hout⟩)
    (hm S (Finset.mem_toList.mpr (hs hS)) hS)

end Dollo1
