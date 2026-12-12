module

public import Dollo1.Augmentation
public import Dollo1.SharpBound

/-! Worklist closure. The worklist is the difference of the discovered
and processed families. Charge a full compatibility scan even when an
incompatibility could be detected early. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

noncomputable def forcedBy (supports : Finset (Finset α)) (F : Finset α) :
    Finset (Finset α) := by
  classical
  exact (supports.filter fun S => ¬ Compatible S F).biUnion fun S => forceSet ∅ S F

noncomputable def worklist (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Finset (Finset α) → Option (Finset (Finset α)) × ℕ
  | 0, _, _ => (none, 0)
  | fuel + 1, H, K => by
    classical
    exact if h : (H \ K).Nonempty then
      let F := h.choose
      if ∀ A ∈ K, Compatible F A then
        let rest := worklist supports fuel (H ∪ forcedBy supports F) (insert F K)
        (rest.1, rest.2 + (K.card + supports.card))
      else (none, K.card)
    else (some K, 0)

theorem worklist_spec {U : Finset α} {supports : Finset (Finset α)}
    (hs : Bounded U supports) (fuel : ℕ) (H K : Finset (Finset α))
    (hne : ∀ A ∈ H, A.Nonempty) (hb : Bounded U H) (hl : IsLaminar K)
    (hk : K ⊆ H) (hd : ∀ F ∈ K, forcedBy supports F ⊆ H)
    (hbudget : 2 * U.card - 1 < K.card + fuel) :
    (worklist supports fuel H K).2 ≤ fuel * (2 * U.card - 1 + supports.card) ∧
    match (worklist supports fuel H K).1 with
    | none => ∀ C, ¬ Model supports H C
    | some L => ClosureResult U supports H L := by
  classical
  induction fuel generalizing H K with
  | zero =>
    have := laminar_card_sharp hl (fun A ha => hne A (hk ha)) (fun A ha => hb A (hk ha))
    omega
  | succ n ih =>
    have hc := laminar_card_sharp hl (fun A ha => hne A (hk ha)) (fun A ha => hb A (hk ha))
    rw [worklist, Nat.succ_mul]
    split
    · rename_i h
      let F := h.choose
      obtain ⟨hf, hnew⟩ := Finset.mem_sdiff.mp (show F ∈ H \ K from h.choose_spec)
      dsimp only
      split_ifs with hcompat
      · have hl' : IsLaminar (insert F K) := by
          intro A ha B hb'
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb'
          · exact Or.inr (Or.inl (Finset.Subset.refl _))
          · exact hcompat B hb'
          · exact compatible_symm (hcompat A ha)
          · exact hl A ha B hb'
        have hn' : ∀ A ∈ H ∪ forcedBy supports F, A.Nonempty := by
          intro A ha
          rcases Finset.mem_union.mp ha with hm | hm
          · exact hne A hm
          obtain ⟨S, hs', hm'⟩ := Finset.mem_biUnion.mp hm
          exact forceSet_nonempty (by simp) (Finset.mem_filter.mp hs').2 A hm'
        have hb' : Bounded U (H ∪ forcedBy supports F) := by
          intro A ha
          rcases Finset.mem_union.mp ha with hm | hm
          · exact hb A hm
          obtain ⟨S, hs', hm'⟩ := Finset.mem_biUnion.mp hm
          simp only [forceSet, Finset.mem_insert, Finset.notMem_empty, or_false] at hm'
          rcases hm' with rfl | rfl
          · exact Finset.union_subset (hs S (Finset.mem_filter.mp hs').1) (hb F hf)
          · exact Finset.sdiff_subset.trans (hb F hf)
        have hd' : ∀ A ∈ insert F K, forcedBy supports A ⊆ H ∪ forcedBy supports F := by
          intro A ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.subset_union_right
          · exact (hd A ha).trans Finset.subset_union_left
        obtain ⟨hcost, hresult⟩ := ih _ _ hn' hb' hl'
          ((Finset.insert_subset hf hk).trans Finset.subset_union_left) hd'
          (by rw [Finset.card_insert_of_notMem hnew]; omega)
        refine ⟨Nat.add_le_add hcost (Nat.add_le_add_right hc _), ?_⟩
        change (match (worklist supports n (H ∪ forcedBy supports F) (insert F K)).1 with
          | none => ∀ C, ¬ Model supports H C
          | some L => ClosureResult U supports H L)
        cases he : (worklist supports n (H ∪ forcedBy supports F) (insert F K)).1 <;>
          rw [he] at hresult
        · rintro C ⟨hlC, hsub, hcov⟩
          refine hresult C ⟨hlC, Finset.union_subset hsub ?_, hcov⟩
          intro A ha
          obtain ⟨S, hs', hm⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨hS, hcross⟩ := Finset.mem_filter.mp hs'
          obtain ⟨hu, hdif⟩ := crossed_support_forces hlC (hsub hf) (hcov S hS) hcross
          exact Finset.insert_subset hu (Finset.insert_subset hdif (Finset.empty_subset _)) hm
        · exact ⟨Finset.subset_union_left.trans hresult.1, hresult.2⟩
      · refine ⟨?_, ?_⟩
        · exact hc.trans (Nat.le_add_left_of_le (Nat.le_add_right _ _))
        · rintro C ⟨hlC, hsub, _⟩
          exact hcompat fun A ha => hlC F (hsub hf) A (hsub (hk ha))
    · rename_i h
      have he : H ⊆ K := fun {A} ha => by
        by_contra hn
        exact h ⟨A, Finset.mem_sdiff.mpr ⟨ha, hn⟩⟩
      refine ⟨Nat.zero_le _, he, hl, fun A ha => hne A (hk ha), fun A ha => hb A (hk ha), ?_⟩
      intro S hS
      by_cases hgood : ∀ F ∈ K, Compatible S F
      · exact Or.inr hgood
      push Not at hgood
      obtain ⟨F, hf, hcross⟩ := hgood
      have ht : forceSet ∅ S F ⊆ K := by
        intro A ha
        exact he (hd F hf (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hcross⟩, ha⟩))
      left; right; right
      refine ⟨S ∪ F, ht (Finset.mem_insert_self _ _), F \ S,
        ht (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        Finset.sdiff_subset.trans Finset.subset_union_right, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto

noncomputable def queueTrial (U : Finset α) (supports H : Finset (Finset α))
    (p : Finset α × Finset α) :=
  worklist supports (2 * U.card - 1 + 1) (insert (p.1 ∪ p.2) H) H

theorem queueTrial_spec {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) (hSU : Bounded U supports)
    {p : Finset α × Finset α} (hp : p ∈ candidatePairs H) :
    (queueTrial U supports H p).2 ≤ (2 * U.card - 1 + 1) * (2 * U.card - 1 + supports.card) ∧
    match (queueTrial U supports H p).1 with
    | none => ∀ C, ¬ Model supports (insert (p.1 ∪ p.2) H) C
    | some K => ClosureResult U supports (insert (p.1 ∪ p.2) H) K := by
  classical
  obtain ⟨hprod, _, hane, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  apply worklist_spec hSU
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact hane.mono Finset.subset_union_left
    · exact hstate.nonempty A hAH
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact Finset.union_subset (hstate.bounded p.1 ha) (hstate.bounded p.2 hb)
    · exact hstate.bounded A hAH
  · exact hstate.laminar
  · exact Finset.subset_insert _ _
  · intro F hf A ha
    obtain ⟨S, hs', hm⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hS, hcross⟩ := Finset.mem_filter.mp hs'
    have hcov := (hstate.closed S hS).resolve_right (fun h => hcross (h F hf))
    obtain ⟨hu, hdif⟩ := crossed_support_forces hstate.laminar hf hcov hcross
    exact Finset.mem_insert_of_mem
      (Finset.insert_subset hu (Finset.insert_subset hdif (Finset.empty_subset _)) hm)
  · omega

end Dollo1
