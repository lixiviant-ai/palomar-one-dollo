module

public import Dollo1.Main
public import Dollo1.Siblings
public import Dollo1.CachedClosure

/-! Sibling-restricted search. Cache keys are unions, so two different splits
of the same clade never pay for two trials. Failed keys remain impossible
when the current hierarchy grows. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

noncomputable def livePairs (H tried : Finset (Finset α)) : Finset (Finset α × Finset α) := by
  classical
  exact (candidatePairs H).filter fun p => p.1 ∪ p.2 ∉ tried ∧
    ∀ P ∈ H, (p.1 ⊂ P → p.1 ∪ p.2 ⊆ P) ∧ (p.2 ⊂ P → p.1 ∪ p.2 ⊆ P)

def CacheValid (supports H tried : Finset (Finset α)) : Prop :=
  ∀ D ∈ tried, (∃ A ∈ H, ∃ B ∈ H, A ≠ B ∧ D = A ∪ B) ∧
    (D ∈ H ∨ ∀ C, ¬ Model supports (insert D H) C)

theorem cache_card {U : Finset α} {supports H tried : Finset (Finset α)}
    (hs : State U supports H) (hv : CacheValid supports H tried) :
    tried.card ≤ Nat.choose (2 * U.card - 1) 2 := by
  have hsub : tried ⊆ (H.powersetCard 2).image (fun t => t.biUnion id) := by
    intro D hD
    obtain ⟨A, ha, B, hb, hne, rfl⟩ := (hv D hD).1
    refine Finset.mem_image.mpr ⟨{A, B}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    · simp [hne]
    · simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose 2 (laminar_card_sharp hs.laminar hs.nonempty hs.bounded)

theorem live_of_feasible {U : Finset α} {supports H tried : Finset (Finset α)}
    (hs : State U supports H) (hSU : Bounded U supports) (hv : CacheValid supports H tried)
    (hf : Feasible supports) (hn : ¬ CoversAll H supports) : (livePairs H tried).Nonempty := by
  classical
  obtain ⟨C, hC, hHC, hCU, hbin, hcov⟩ := binary_closed_extension hs.laminar
    hs.nonempty hs.bounded hs.singletons hSU hs.closed hf
  obtain ⟨A, hA, B, hB, hd, ha, hb, hAB, hnew⟩ := minimal_new_merge hCU hbin
    hs.singletons (exists_new_nonempty hcov hn)
  have hp : (A, B) ∈ candidatePairs H := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hd, ha, hb, hnew⟩
  refine ⟨(A, B), Finset.mem_filter.mpr ⟨hp, ?_,
    merge_parts_are_siblings hC hHC hA hB hAB hd ha hb⟩⟩
  intro ht
  exact (hv _ ht).2.resolve_left hnew C ⟨hC, Finset.insert_subset hAB hHC, hcov⟩

theorem cache_step {U : Finset α} {supports H tried : Finset (Finset α)}
    (hs : State U supports H) (hSU : Bounded U supports) (hv : CacheValid supports H tried)
    {p : Finset α × Finset α} (hp : p ∈ candidatePairs H) :
    let K := (queueTrial U supports H p).1.getD H
    State U supports K ∧ H ⊆ K ∧ CacheValid supports K (insert (p.1 ∪ p.2) tried) := by
  classical
  let K := (queueTrial U supports H p).1.getD H
  have hnext : State U supports K ∧ H ⊆ K ∧
      (p.1 ∪ p.2 ∈ K ∨ ∀ C, ¬ Model supports (insert (p.1 ∪ p.2) K) C) := by
    have ht := (queueTrial_spec hs hSU hp).2
    unfold K
    cases he : (queueTrial U supports H p).1 with
    | none =>
      rw [he] at ht
      exact ⟨hs, Finset.Subset.refl _, Or.inr ht⟩
    | some L =>
      rw [he] at ht
      have hsub : H ⊆ L := (Finset.subset_insert _ _).trans ht.1
      exact ⟨⟨ht.2.1, ht.2.2.1, ht.2.2.2.1,
        fun x hx => hsub (hs.singletons x hx), ht.2.2.2.2⟩, hsub,
        Or.inl (ht.1 (Finset.mem_insert_self _ _))⟩
  obtain ⟨hs', hsub, hres⟩ := hnext
  refine ⟨hs', hsub, ?_⟩
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl | ht
  · obtain ⟨hprod, hd, ⟨x, hx⟩, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    exact ⟨⟨_, hsub ha, _, hsub hb, fun he =>
      Finset.disjoint_left.mp hd hx (he ▸ hx), rfl⟩, hres⟩
  · obtain ⟨⟨A, ha, B, hb, hn, he⟩, hr⟩ := hv D ht
    refine ⟨⟨A, hsub ha, B, hsub hb, hn, he⟩, hr.imp (fun hm => hsub hm) ?_⟩
    rintro hno C ⟨hl, hc, hcov⟩
    exact hno C ⟨hl, (Finset.insert_subset_insert D hsub).trans hc, hcov⟩

/-- Returns a witness if one exists, the number of trials, and the charge
for compatibility scans within those trials. -/
noncomputable def cachedFrom (U : Finset α) (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Finset (Finset α) → Option (Finset (Finset α)) × ℕ × ℕ
  | 0, _, _ => (none, 0, 0)
  | fuel + 1, H, tried => by
    classical
    exact if CoversAll H supports then (some H, 0, 0)
      else if h : (livePairs H tried).Nonempty then
        let p := h.choose
        let trial := queueTrial U supports H p
        let K := trial.1.getD H
        let rest := cachedFrom U supports fuel K (insert (p.1 ∪ p.2) tried)
        (rest.1, rest.2.1 + 1, rest.2.2 + trial.2)
      else (none, 0, 0)

theorem cachedFrom_spec (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (fuel : ℕ) (H tried : Finset (Finset α))
    (hs : State U supports H) (hr : U.Nonempty → U ∈ H) (hv : CacheValid supports H tried)
    (hb : Nat.choose (2 * U.card - 1) 2 < tried.card + fuel) :
    (cachedFrom U supports fuel H tried).2.1 + tried.card ≤ Nat.choose (2 * U.card - 1) 2 ∧
    (cachedFrom U supports fuel H tried).2.2 ≤ (cachedFrom U supports fuel H tried).2.1 *
      ((2 * U.card - 1 + 1) * (2 * U.card - 1 + supports.card)) ∧
    match (cachedFrom U supports fuel H tried).1 with
    | none => ¬ Feasible supports
    | some L => Realizes U supports L := by
  classical
  induction fuel generalizing H tried with
  | zero => have := cache_card hs hv; omega
  | succ n ih =>
    rw [cachedFrom]
    split
    · rename_i hcov
      exact ⟨by simpa using cache_card hs hv, Nat.zero_le _, hs.laminar,
        fun A ha => ⟨hs.nonempty A ha, hs.bounded A ha⟩, hs.singletons, hr, hcov⟩
    split
    · rename_i hn h
      obtain ⟨hp, hnew, _⟩ := Finset.mem_filter.mp (show h.choose ∈ livePairs H tried from h.choose_spec)
      obtain ⟨hk, hsub, hv'⟩ := cache_step hs hSU hv hp
      have hc := Finset.card_insert_of_notMem hnew
      obtain ⟨hcount, hcost, hres⟩ := ih _ _ hk (fun hu => hsub (hr hu)) hv' (by omega)
      refine ⟨by simpa only [hc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcount, ?_, hres⟩
      dsimp only
      rw [Nat.succ_mul]
      exact Nat.add_le_add hcost (queueTrial_spec hs hSU hp).1
    · rename_i hn h
      exact ⟨by simpa using cache_card hs hv, Nat.zero_le _, fun hf => h (live_of_feasible hs hSU hv hf hn)⟩

noncomputable def cached (U : Finset α) (supports : Finset (Finset α)) :=
  cachedFrom U supports (Nat.choose (2 * U.card - 1) 2 + 1) (initial U) ∅

theorem cached_recognition (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    1 + (cached U supports).2.1 ≤ 1 + Nat.choose (2 * U.card - 1) 2 ∧
    (cached U supports).2.2 ≤ Nat.choose (2 * U.card - 1) 2 *
      ((2 * U.card - 1 + 1) * (2 * U.card - 1 + supports.card)) ∧
    match (cached U supports).1 with
    | none => ¬ ∃ L, Realizes U supports L
    | some L => Realizes U supports L := by
  have hr : U.Nonempty → U ∈ initial U := fun hu =>
    Finset.mem_erase.mpr ⟨hu.ne_empty, Finset.mem_insert_self _ _⟩
  obtain ⟨hc, hcost, hs⟩ := cachedFrom_spec U supports hSU (Nat.choose (2 * U.card - 1) 2 + 1)
    (initial U) ∅ (initial_state U supports hSU) hr (by simp [CacheValid]) (by simp)
  change (cached U supports).2.1 + _ ≤ _ at hc
  change (match (cached U supports).1 with
    | none => ¬ Feasible supports
    | some L => Realizes U supports L) at hs
  have bound : (cached U supports).2.1 ≤ Nat.choose (2 * U.card - 1) 2 := by simpa using hc
  refine ⟨Nat.add_le_add_left bound _, hcost.trans (Nat.mul_le_mul_right _ bound), ?_⟩
  cases he : (cached U supports).1 <;> rw [he] at hs
  · exact fun h => hs ((feasible_iff_realizes U supports hSU).mpr h)
  · exact hs

/-- One charge per closure (including the star), plus full compatibility
scans in the worklist. This is independent of the choice of sibling pair.
It excludes the separate costs of finding pairs, checking coverage and
implementing the set and dictionary operations. -/
theorem cached_polynomial_bound (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    1 + (cached U supports).2.1 + (cached U supports).2.2 ≤
      1 + (2 * U.card) ^ 2 * (1 + (2 * U.card + 1) * (2 * U.card + supports.card)) := by
  obtain ⟨hc, hw, _⟩ := cached_recognition U supports hSU
  have hp : Nat.choose (2 * U.card - 1) 2 ≤ (2 * U.card) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  rw [Nat.mul_add ((2 * U.card) ^ 2), Nat.mul_one, ← Nat.add_assoc]
  exact Nat.add_le_add (hc.trans (Nat.add_le_add_left hp _))
    (hw.trans (Nat.mul_le_mul hp (Nat.mul_le_mul (by omega) (by omega))))

end Dollo1
