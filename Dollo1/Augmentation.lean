module

public import Dollo1.Closure
public import Dollo1.MinimalAugment

/-! Finite pair candidates and complete bounded closure of each candidate. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

structure State (U : Finset α) (supports H : Finset (Finset α)) : Prop where
  laminar : IsLaminar H
  nonempty : ∀ A ∈ H, A.Nonempty
  bounded : Bounded U H
  singletons : HasSingletons U H
  closed : ClosedFor supports H

noncomputable def candidatePairs (H : Finset (Finset α)) : Finset (Finset α × Finset α) := by
  classical
  exact (H ×ˢ H).filter (fun p => Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∪ p.2 ∉ H)

noncomputable def tryPair (U : Finset α) (supports H : Finset (Finset α))
    (p : Finset α × Finset α) : Option (Finset (Finset α)) :=
  saturate supports (U.card * (U.card + 1) + 1) (insert (p.1 ∪ p.2) H)

noncomputable def choices (U : Finset α) (supports H : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact (candidatePairs H).biUnion (fun p => match tryPair U supports H p with
    | none => ∅ | some K => {K})

theorem mem_choices {U : Finset α} {supports H K : Finset (Finset α)} :
    K ∈ choices U supports H ↔ ∃ p ∈ candidatePairs H, tryPair U supports H p = some K := by
  classical
  simp only [choices, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hk⟩
    cases heq : tryPair U supports H p with
    | none => simp [heq] at hk
    | some L =>
      have hkl : K = L := by simpa only [heq, Finset.mem_singleton] using hk
      exact ⟨p, hp, hkl ▸ heq⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨p, hp, by simp only [heq, Finset.mem_singleton]⟩

theorem tryPair_spec {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) (hSU : Bounded U supports)
    {p : Finset α × Finset α} (hp : p ∈ candidatePairs H) :
    match tryPair U supports H p with
    | none => ∀ C, ¬ Model supports (insert (p.1 ∪ p.2) H) C
    | some K => ClosureResult U supports (insert (p.1 ∪ p.2) H) K := by
  classical
  obtain ⟨hprod, _, hane, hbne, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  apply saturate_spec U supports hSU
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact hane.mono Finset.subset_union_left
    · exact hstate.nonempty A hAH
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact Finset.union_subset (hstate.bounded p.1 ha) (hstate.bounded p.2 hb)
    · exact hstate.bounded A hAH
  · omega

theorem choices_spec {U : Finset α} {supports H K : Finset (Finset α)}
    (hstate : State U supports H) (hSU : Bounded U supports) (hk : K ∈ choices U supports H) :
    State U supports K ∧ H ⊆ K ∧ H.card < K.card := by
  classical
  obtain ⟨p, hp, heq⟩ := mem_choices.mp hk
  have hs := tryPair_spec hstate hSU hp
  rw [heq] at hs
  obtain ⟨hprod, _, _, _, hnew⟩ := Finset.mem_filter.mp hp
  have hHK : H ⊆ K := (Finset.subset_insert _ _).trans hs.1
  refine ⟨⟨hs.2.1, hs.2.2.1, hs.2.2.2.1,
    fun x hx => hHK (hstate.singletons x hx), hs.2.2.2.2⟩, hHK, ?_⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hHK, ?_⟩
  intro hequal
  have hm : p.1 ∪ p.2 ∈ K := hs.1 (Finset.mem_insert_self _ _)
  exact hnew (hequal.symm ▸ hm)

theorem choices_nonempty_of_feasible {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) (hSU : Bounded U supports)
    (hfeas : Feasible supports) (hnot : ¬ CoversAll H supports) :
    (choices U supports H).Nonempty := by
  classical
  obtain ⟨C, hC, hHC, hCU, hbin, hcov⟩ := binary_closed_extension hstate.laminar
    hstate.nonempty hstate.bounded hstate.singletons hSU hstate.closed hfeas
  obtain ⟨A, hA, B, hB, hd, ha, hb, hAB, hnew⟩ := minimal_new_merge hCU hbin
    hstate.singletons (exists_new_nonempty hcov hnot)
  have hp : (A, B) ∈ candidatePairs H := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hd, ha, hb, hnew⟩
  have hs := tryPair_spec hstate hSU hp
  cases heq : tryPair U supports H (A, B) with
  | none =>
    rw [heq] at hs
    exact False.elim (hs C ⟨hC, Finset.insert_subset hAB hHC, hcov⟩)
  | some K =>
    exact ⟨K, mem_choices.mpr ⟨(A, B), hp, heq⟩⟩

end Dollo1
