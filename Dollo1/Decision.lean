module

public import Dollo1.Augmentation

/-! Bounded greedy decision: every finite choice is safe; no exponential split domains. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

noncomputable def nextChoice (U : Finset α) (supports H : Finset (Finset α))
    (h : (choices U supports H).Nonempty) : Finset (Finset α) := h.choose

theorem nextChoice_mem (U : Finset α) (supports H : Finset (Finset α))
    (h : (choices U supports H).Nonempty) : nextChoice U supports H h ∈ choices U supports H :=
  h.choose_spec

noncomputable def decideFrom (U : Finset α) (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Bool
  | 0, _ => false
  | fuel + 1, H => by
    classical
    exact if CoversAll H supports then true
      else if h : (choices U supports H).Nonempty then
        decideFrom U supports fuel (nextChoice U supports H h)
      else false

theorem decideFrom_correct (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hstate : State U supports H) (hbudget : U.card * (U.card + 1) < H.card + fuel) :
    decideFrom U supports fuel H = true ↔ Feasible supports := by
  classical
  induction fuel generalizing H with
  | zero =>
    have := laminar_card_bound hstate.laminar hstate.nonempty hstate.bounded
    omega
  | succ fuel ih =>
    by_cases hcov : CoversAll H supports
    · simp only [decideFrom, hcov, ↓reduceIte, true_iff]
      exact ⟨H, hstate.laminar, hcov⟩
    · by_cases hn : (choices U supports H).Nonempty
      · let K := nextChoice U supports H hn
        have hk := choices_spec hstate hSU (nextChoice_mem U supports H hn)
        have hb : U.card * (U.card + 1) < K.card + fuel := by
          have hg : H.card < K.card := hk.2.2
          omega
        rw [decideFrom, ite_eq_right hcov, dite_eq_left hn]
        exact ih K hk.1 hb
      · have hnot : ¬ Feasible supports := fun hf => hn (choices_nonempty_of_feasible hstate hSU hf hcov)
        simpa only [decideFrom, ite_eq_right hcov, dite_eq_right hn, Bool.false_eq_true, false_iff] using hnot

theorem singleton_compatible (x : α) (A : Finset α) : Compatible ({x} : Finset α) A := by
  by_cases hx : x ∈ A
  · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
  · exact Or.inl (Finset.disjoint_singleton_left.mpr hx)

def initial (U : Finset α) : Finset (Finset α) :=
  (insert U (U.image (fun x => ({x} : Finset α)))).erase ∅

theorem initial_mem {U A : Finset α} (hA : A ∈ initial U) :
    A.Nonempty ∧ (A = U ∨ ∃ x ∈ U, A = {x}) := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hA
  refine ⟨Finset.nonempty_iff_ne_empty.mpr hne, ?_⟩
  rcases Finset.mem_insert.mp hm with h | h
  · exact Or.inl h
  · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨x, hx, heq.symm⟩

theorem initial_state (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) : State U supports (initial U) := by
  have hcompat : ∀ S ⊆ U, ∀ A ∈ initial U, Compatible S A := by
    intro S hS A hA
    rcases (initial_mem hA).2 with rfl | ⟨x, _, rfl⟩
    · exact Or.inr (Or.inl hS)
    · exact compatible_symm (singleton_compatible x S)
  have hbound : Bounded U (initial U) := by
    intro A hA
    rcases (initial_mem hA).2 with rfl | ⟨x, hx, rfl⟩
    · exact Finset.Subset.refl _
    · exact Finset.singleton_subset_iff.mpr hx
  refine ⟨?_, fun A hA => (initial_mem hA).1, hbound, ?_, ?_⟩
  · intro A hA B hB
    exact hcompat A (hbound A hA) B hB
  · intro x hx
    exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun y => ({y} : Finset α)) hx)⟩
  · intro S hS
    exact Or.inr (hcompat S (hSU S hS))

noncomputable def decide (U : Finset α) (supports : Finset (Finset α)) : Bool :=
  decideFrom U supports (U.card * (U.card + 1) + 1) (initial U)

/-- The bounded abstract greedy algorithm decides arbitrary finite complete-data 1-Dollo covers. -/
theorem decide_correct (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) : decide U supports = true ↔ Feasible supports := by
  apply decideFrom_correct U supports hSU _ _ (initial_state U supports hSU)
  omega

end Dollo1
