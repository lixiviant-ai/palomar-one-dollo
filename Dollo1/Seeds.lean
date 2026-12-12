module

public import Dollo1.Closure

/-! A single saturation answers a constrained question once ordinary feasibility is known. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- A failed trial excludes every cover containing its seeds. A successful trial
suffices precisely when the unconstrained instance has some solution. -/
theorem seed_extension_iff {U : Finset α} {supports H : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    (∃ L, IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports) ↔
      Feasible supports ∧
        ∃ K, saturate supports (U.card * (U.card + 1) + 1) H = some K := by
  have hs := saturate_spec U supports hSU (U.card * (U.card + 1) + 1) H hne hHU (by omega)
  constructor
  · rintro ⟨L, hl, hsub, hcov⟩
    refine ⟨⟨L, hl, hcov⟩, ?_⟩
    cases he : saturate supports (U.card * (U.card + 1) + 1) H with
    | none =>
      rw [he] at hs
      exact False.elim (hs L ⟨hl, hsub, hcov⟩)
    | some K => exact ⟨K, rfl⟩
  · rintro ⟨hf, K, he⟩
    rw [he] at hs
    obtain ⟨hHK, hK, hn, _, hc⟩ := hs
    obtain ⟨L, hl, hsub, hcov⟩ := closed_family_safe hK hn hc hf
    exact ⟨L, hl, hHK.trans hsub, hcov⟩

end Dollo1
