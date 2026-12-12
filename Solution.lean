module

public import Dollo1

/-! Proofs of the comparison statements. All model definitions come from Dollo1. -/

@[expose] public section

set_option autoImplicit false

namespace Persistent

open Dollo1 Dollo1.Mixed

variable {α : Type} [DecidableEq α]

/-- **Lemma 3.** If a laminar family contains F and covers S, and S and F are incompatible, it contains both their union and the difference F minus S. -/
theorem crossed_support_forces {C : Finset (Finset α)} {S F : Finset α}
    (hC : IsLaminar C) (hF : F ∈ C) (hS : DolloCover C S)
    (hcross : ¬ Compatible S F) : S ∪ F ∈ C ∧ F \ S ∈ C := by
  exact Dollo1.crossed_support_forces hC hF hS hcross

/-- **Theorem 6.** If some laminar cover exists, every closed laminar family H of nonempty sets is contained in some laminar cover. The cover can depend on H. -/
theorem closed_family_safe {supports H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ F ∈ H, F.Nonempty) (hclosed : ClosedFor supports H)
    (hfeas : Feasible supports) :
    ∃ L : Finset (Finset α), IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports := by
  exact Dollo1.closed_family_safe hH hne hclosed hfeas

/-- **Corollary 6a.** For supports in U and any family H of nonempty subsets of U, some laminar cover contains H exactly when the unrestricted instance is feasible and saturation of H succeeds with the stated fuel. H need not start laminar. -/
theorem seed_extension_iff {U : Finset α} {supports H : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    (∃ L, IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports) ↔
      Feasible supports ∧
        ∃ K, saturate supports (U.card * (U.card + 1) + 1) H = some K := by
  exact Dollo1.seed_extension_iff hSU hne hHU

/-- **Corollary 6b.** Assume unrestricted feasibility, supports in U and nonempty seeds in U. A single laminar cover contains all seeds if and only if each pair of seeds, allowing repetition, occurs together in some laminar cover that may depend on the pair. -/
theorem pairwise_extension_iff {U : Finset α} {supports H : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hf : Feasible supports) :
    (∃ L, IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports) ↔
      ∀ F ∈ H, ∀ G ∈ H, ∃ L, IsLaminar L ∧ F ∈ L ∧ G ∈ L ∧ CoversAll L supports := by
  exact Dollo1.pairwise_extension_iff hSU hne hHU hf

/-- **Lemma 7.** Suppose H lies in a laminar family C and A and B are disjoint nonempty members of H with union in C. Every strict superset in H of either part contains the union. A parent need not exist in H. -/
theorem merge_parts_are_siblings {C H : Finset (Finset α)} {A B : Finset α}
    (hC : IsLaminar C) (hHC : H ⊆ C) (hA : A ∈ H) (hB : B ∈ H) (hAB : A ∪ B ∈ C)
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∀ P ∈ H, (A ⊂ P → A ∪ B ⊆ P) ∧ (B ⊂ P → A ∪ B ⊆ P) := by
  exact Dollo1.merge_parts_are_siblings hC hHC hA hB hAB hd ha hb

/-- **Theorem 8.** For any finite U and finite family of supports contained in U, the bounded Boolean search accepts exactly when a realizing hierarchy exists on U. -/
theorem one_dollo_decision (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    Dollo1.decide U supports = true ↔ ∃ L : Finset (Finset α), Realizes U supports L := by
  exact Dollo1.one_dollo_decision U supports hSU

/-- **Theorem 8.** For every complete Boolean matrix, the bounded greedy search returns either a hierarchy realizing all distinct column supports on the row indices or a failure that implies no such hierarchy exists. -/
theorem matrix_reconstruction {m n : ℕ} (M : Fin m → Fin n → Bool) :
    match reconstruct M with
    | none => ¬ ∃ L, Realizes Finset.univ (columns M) L
    | some L => Realizes Finset.univ (columns M) L := by
  exact Dollo1.matrix_reconstruction M

/-- **Theorem 10.** For every natural number n of taxa, the fuel supplied separately to each loop is at most (n + 1) squared. -/
theorem polynomial_fuel_bound (n : ℕ) : n * (n + 1) + 1 ≤ (n + 1) ^ 2 := by
  exact Dollo1.polynomial_fuel_bound n

/-- **Theorem 10.** A laminar family of nonempty subsets of U has at most twice the size of U minus one members, with subtraction truncated at zero. No singleton or root assumption is needed. -/
theorem laminar_card_sharp {U : Finset α} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    H.card ≤ 2 * U.card - 1 := by
  exact Dollo1.laminar_card_sharp hH hne hHU

/-- **Theorem 10.** At any closed state on m taxa the number of ordered merge candidates is at most the square of max(0, 2m - 1). This counts one round before sibling filtering. -/
theorem candidate_card_bound {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) :
    (candidatePairs H).card ≤ (2 * U.card - 1) ^ 2 := by
  classical
  have hc := Dollo1.laminar_card_sharp hstate.laminar hstate.nonempty hstate.bounded
  calc
    (candidatePairs H).card ≤ (H ×ˢ H).card := Finset.card_filter_le _ _
    _ = H.card * H.card := Finset.card_product _ _
    _ ≤ (2 * U.card - 1) * (2 * U.card - 1) := Nat.mul_le_mul hc hc
    _ = (2 * U.card - 1) ^ 2 := (pow_two _).symm

/-- **Lemma 2.** For positive row count, a hierarchy realizes the input exactly when it is the full clade family of an explaining tree. -/
theorem tree_clades_iff {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (L : Finset (Finset (Fin m))) :
    (∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L) ↔
      Realizes Finset.univ (columns M) L := by
  exact Dollo1.tree_clades_iff hm M L

/-- **Theorem 8.** With at least one row, uncached reconstruction finds the clades of an explaining tree or rules out all such trees. -/
theorem tree_reconstruction {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) :
    match reconstruct M with
    | none => ¬ ∃ T : TaxonTree m, TreeExplains T M
    | some L => ∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L := by
  exact Dollo1.tree_reconstruction hm M

/-- **Theorem 10.** For supports contained in U, cached search returns a realizing hierarchy or rules out every such hierarchy. With b = max(0, 2|U| − 1) and d distinct supports, it makes at most C(b,2) trials and charges at most C(b,2)(b+1)(b+d) compatibility checks in total. -/
theorem cached_recognition (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) :
    1 + (cached U supports).2.1 ≤ 1 + Nat.choose (2 * U.card - 1) 2 ∧
    (cached U supports).2.2 ≤ Nat.choose (2 * U.card - 1) 2 *
      ((2 * U.card - 1 + 1) * (2 * U.card - 1 + supports.card)) ∧
    Option.elim (cached U supports).1 (¬ ∃ L, Realizes U supports L)
      (fun L => Realizes U supports L) := by
  obtain ⟨ht, hc, hr⟩ := Dollo1.cached_recognition U supports hSU
  refine ⟨ht, hc, ?_⟩
  cases h : (cached U supports).1 <;> rw [h] at hr <;> exact hr

/-- **Proposition 11.** For bounded nonempty seeds including all singletons, a refutation exists exactly when no laminar cover contains the seeds. -/
theorem refutation_iff {U : Finset α} {supports seeds : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ seeds, A.Nonempty)
    (hU : Bounded U seeds) (hsg : HasSingletons U seeds) :
    Refutation U supports seeds ↔ ¬ ∃ C, Model supports seeds C := by
  exact Dollo1.refutation_iff hSU hne hU hsg

/-- **Theorems 8 and 10 and Proposition 11.** On a nonempty row set, cached search finds the exact clades of an explaining tree or excludes every tree and guarantees a refutation. The polynomial counts closures and worklist compatibility scans. -/
theorem cached_phylogeny {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) :
    1 + (cached Finset.univ (columns M)).2.1 + (cached Finset.univ (columns M)).2.2 ≤
      1 + (2 * m) ^ 2 * (1 + (2 * m + 1) * (2 * m + (columns M).card)) ∧
    match (cached Finset.univ (columns M)).1 with
    | none => (¬ ∃ T : TaxonTree m, TreeExplains T M) ∧
        Refutation Finset.univ (columns M) (initial Finset.univ)
    | some L => ∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L := by
  exact Dollo1.cached_phylogeny hm M

/-- **Theorem 14.** Bounded mixed search accepts exactly when a single hierarchy obeys all four support rules. -/
theorem mixed_decision (U : Finset α) (P R D S : Finset (Finset α))
    (hp : Bounded U P) (_hr : Bounded U R) (hd : Bounded U D) (hs : Bounded U S) :
    recognize U P R D S = true ↔
      ∃ L, Realizes U D L ∧ seedFamily U P R ⊆ L ∧ (∀ A ∈ S, StarCover L A) := by
  exact Dollo1.Mixed.mixed_decision U P R D S hp _hr hd hs

/-- **Section 6.** On feasible input a nonempty support can be a clade of a covering family exactly when its singleton seed family saturates successfully. -/
theorem loss_avoidance {U S : Finset α} {supports : Finset (Finset α)}
    (hSU : Bounded U supports) (hf : Feasible supports) (hs : S ∈ supports) (hne : S.Nonempty) :
    (∃ L, IsLaminar L ∧ S ∈ L ∧ CoversAll L supports) ↔
      ∃ K, saturate supports (U.card * (U.card + 1) + 1) {S} = some K := by
  exact Dollo1.loss_avoidance hSU hf hs hne

/-- **Section 6.** One deletion pass on infeasible supports returns an infeasible subfamily with every proper subfamily feasible. -/
theorem minimal_conflict (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (hn : ¬ Feasible supports) :
    ∃ K, K = trimPanel U supports.toList supports ∧ K ⊆ supports ∧
      ¬ Feasible K ∧ ∀ A ⊂ K, Feasible A := by
  exact Dollo1.minimal_conflict U supports hSU hn

/-- **Lemma 3.** For a crossing, every clade pair representing the support by a difference is exactly the forced gain and loss. -/
theorem crossed_events_unique {C : Finset (Finset α)} {S F G D : Finset α}
    (hC : IsLaminar C) (hF : F ∈ C) (hG : G ∈ C) (hD : D ∈ C)
    (hSeq : S = G \ D) (hcross : ¬ Compatible S F) :
    S ∪ F = G ∧ F \ S = D := by
  exact Dollo1.crossed_events_unique hC hF hG hD hSeq hcross

/-- **Section 6.** On a feasible matrix with positive row count, a nonempty column can avoid an actual loss edge exactly when its support saturates successfully. -/
theorem tree_loss_avoidance {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (j : Fin n) (hf : Feasible (columns M)) (hne : (columnSupport M j).Nonempty) :
    AvoidsLosses M {j} ↔ ∃ K, saturate (columns M)
      ((Finset.univ : Finset (Fin m)).card * ((Finset.univ : Finset (Fin m)).card + 1) + 1)
      {columnSupport M j} = some K := by
  exact Dollo1.tree_loss_avoidance hm M j hf hne

/-- **Section 6.** Given feasibility and positive row count, simultaneous avoidance on a group is equivalent to avoidance on every pair, allowing repetitions. -/
theorem tree_pairwise_avoidance {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (J : Finset (Fin n)) (hf : Feasible (columns M)) :
    AvoidsLosses M J ↔ ∀ j ∈ J, ∀ k ∈ J, AvoidsLosses M {j,k} := by
  exact Dollo1.tree_pairwise_avoidance hm M J hf

/-- **Theorem 14.** For positive row count the mixed decision is equivalent to a single tree with the four prescribed types of edge labelling. -/
theorem mixed_tree_decision {m p r d s : ℕ} (hm : 0 < m) (P : Fin m → Fin p → Bool)
    (R : Fin m → Fin r → Bool) (D : Fin m → Fin d → Bool) (S : Fin m → Fin s → Bool) :
    recognize Finset.univ (columns P) (columns R) (columns D) (columns S) = true ↔
      ∃ T : TaxonTree m, MixedTreeExplains T P R D S := by
  exact Dollo1.Mixed.mixed_tree_decision hm P R D S

end Persistent
