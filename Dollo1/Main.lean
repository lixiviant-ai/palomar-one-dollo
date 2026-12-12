module

public import Dollo1.Decision

/-! Unrestricted complete-data 1-Dollo (persistent perfect phylogeny): bounded greedy
forced-closure decision correctness.
The finite-choice loop is abstract; its direct finite scans and bitset implementation
have conventional polynomial operation bounds documented in the companion paper.
-/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem feasible_iff_realizes (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    Feasible supports ↔ ∃ L : Finset (Finset α), Realizes U supports L := by
  constructor
  · intro hf
    have hstate := initial_state U supports hSU
    obtain ⟨C, hC, hHC, hCU, _, hcov⟩ := binary_closed_extension hstate.laminar
      hstate.nonempty hstate.bounded hstate.singletons hSU hstate.closed hf
    let L := C.erase ∅
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB
      exact hC A (Finset.mem_erase.mp hA).2 B (Finset.mem_erase.mp hB).2
    · intro A hA
      exact ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1,
        hCU A (Finset.mem_erase.mp hA).2⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨by simp, hHC (hstate.singletons x hx)⟩
    · intro hU
      apply Finset.mem_erase.mpr
      refine ⟨hU.ne_empty, hHC ?_⟩
      exact Finset.mem_erase.mpr ⟨hU.ne_empty, Finset.mem_insert_self _ _⟩
    · intro S hS
      exact cover_of_nonempty_members (fun A hA hne =>
        Finset.mem_erase.mpr ⟨hne.ne_empty, hA⟩) (hcov S hS)
  · rintro ⟨L, hL⟩
    exact ⟨L, hL.1, hL.2.2.2.2⟩

/-- Headline correctness for every finite taxon set and every finite support family. -/
theorem one_dollo_decision (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    decide U supports = true ↔ ∃ L : Finset (Finset α), Realizes U supports L :=
  (decide_correct U supports hSU).trans (feasible_iff_realizes U supports hSU)

/-- Both the greedy loop and each candidate's saturation use this polynomial fuel. -/
theorem polynomial_fuel_bound (n : ℕ) : n * (n + 1) + 1 ≤ (n + 1) ^ 2 := by
  rw [pow_two, Nat.add_mul, one_mul]
  omega

/-- Every greedy iteration examines a polynomial-size finite candidate set. -/
theorem candidate_card_bound {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) :
    (candidatePairs H).card ≤ (U.card * (U.card + 1)) ^ 2 := by
  classical
  have hc := laminar_card_bound hstate.laminar hstate.nonempty hstate.bounded
  calc
    (candidatePairs H).card ≤ (H ×ˢ H).card := Finset.card_filter_le _ _
    _ = H.card * H.card := Finset.card_product _ _
    _ ≤ (U.card * (U.card + 1)) * (U.card * (U.card + 1)) := Nat.mul_le_mul hc hc
    _ = (U.card * (U.card + 1)) ^ 2 := (pow_two _).symm

end Dollo1
