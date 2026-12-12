module

public import Dollo1.Main
public import Mathlib.Data.Fintype.Basic

/-! Recover the hierarchy at the accepting step of the bounded search. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem buildFrom_spec (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hstate : State U supports H) (hroot : U.Nonempty → U ∈ H)
    (hbudget : U.card * (U.card + 1) < H.card + fuel) :
    match buildFrom U supports fuel H with
    | none => ¬ Feasible supports
    | some L => Realizes U supports L := by
  classical
  induction fuel generalizing H with
  | zero =>
    have := laminar_card_bound hstate.laminar hstate.nonempty hstate.bounded
    omega
  | succ fuel ih =>
    rw [buildFrom]
    by_cases hc : CoversAll H supports
    · rw [ite_eq_left hc]
      exact ⟨hstate.laminar, fun A ha => ⟨hstate.nonempty A ha, hstate.bounded A ha⟩,
        hstate.singletons, hroot, hc⟩
    · rw [ite_eq_right hc]
      by_cases hn : (choices U supports H).Nonempty
      · rw [dite_eq_left hn]
        have hk := choices_spec hstate hSU (nextChoice_mem U supports H hn)
        exact ih _ hk.1 (fun hu => hk.2.1 (hroot hu)) (by have := hk.2.2; omega)
      · rw [dite_eq_right hn]
        exact fun hf => hn (choices_nonempty_of_feasible hstate hSU hf hc)

theorem matrix_reconstruction {m n : ℕ} (M : Fin m → Fin n → Bool) :
    match reconstruct M with
    | none => ¬ ∃ L, Realizes Finset.univ (columns M) L
    | some L => Realizes Finset.univ (columns M) L := by
  let U : Finset (Fin m) := Finset.univ
  have hb : Bounded U (columns M) := fun _ _ => Finset.subset_univ _
  have hr : U.Nonempty → U ∈ initial U := fun hu =>
    Finset.mem_erase.mpr ⟨hu.ne_empty, Finset.mem_insert_self _ _⟩
  have h := buildFrom_spec U (columns M) hb (U.card * (U.card + 1) + 1) (initial U)
    (initial_state U (columns M) hb) hr (by omega)
  unfold reconstruct
  dsimp only
  cases he : buildFrom U (columns M) (U.card * (U.card + 1) + 1) (initial U) with
  | none =>
    rw [he] at h
    exact fun hw => h ((feasible_iff_realizes U (columns M) hb).mpr hw)
  | some L =>
    rw [he] at h
    exact h

end Dollo1
