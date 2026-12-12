module

public import Dollo1.Certificates
public import Dollo1.Tree
public import Mathlib.Data.Fintype.Card

/-! One matrix-level contract for the cached search, including negative evidence. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

theorem cached_phylogeny {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) :
    1 + (cached Finset.univ (columns M)).2.1 + (cached Finset.univ (columns M)).2.2 ≤
      1 + (2 * m) ^ 2 * (1 + (2 * m + 1) * (2 * m + (columns M).card)) ∧
    match (cached Finset.univ (columns M)).1 with
    | none => (¬ ∃ T : TaxonTree m, TreeExplains T M) ∧
        Refutation Finset.univ (columns M) (initial Finset.univ)
    | some L => ∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L := by
  let U : Finset (Fin m) := Finset.univ
  have hu : Bounded U (columns M) := fun _ _ => Finset.subset_univ _
  have st := initial_state U (columns M) hu
  obtain ⟨_,_,h⟩ := cached_recognition U (columns M) hu
  constructor
  · simpa only [U, Finset.card_univ, Fintype.card_fin] using cached_polynomial_bound U (columns M) hu
  cases he : (cached Finset.univ (columns M)).1 with
  | some L =>
    unfold U at h
    rw [he] at h
    exact (tree_clades_iff hm M L).mpr h
  | none =>
    unfold U at h
    rw [he] at h
    refine ⟨fun ht => h ((tree_iff_hierarchy hm M).mp ht), ?_⟩
    apply (refutation_iff hu st.nonempty st.bounded st.singletons).mpr
    rintro ⟨C,hC,_,hc⟩
    exact h ((feasible_iff_realizes U (columns M) hu).mp ⟨C,hC,hc⟩)

end Dollo1
