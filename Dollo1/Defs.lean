module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic

/-!
# Complete binary 1-Dollo recognition

Rows are taxa. A column selects the leaves with state one, starting from a zero root.
One gain and at most one subsequent loss give a difference of clades.

* Lemma 3 and Theorem 6 explain why forcing and greedy extension are safe.
* Lemmas 2 and 7 connect the hierarchy to trees and restrict merges.
* Theorems 8 and 10 give recognition and polynomial search counts.
* Proposition 11 certifies failure. Section 6 treats mixed panels and queries.

Finite choices are noncomputable. The scan charges exclude pair enumeration,
coverage checks, copying, dictionary costs and bit operations. Mixed search
time, rerooting, empirical results and executable code are outside this comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- Two clades can coexist when they are disjoint or nested, including equality. -/
def Compatible (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

/-- Every pair of members is compatible. -/
def IsLaminar (L : Finset (Finset α)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, Compatible A B

/-- A support is empty, a clade, or a gain clade minus one nested loss clade. -/
def DolloCover (L : Finset (Finset α)) (S : Finset α) : Prop :=
  S = ∅ ∨ S ∈ L ∨ ∃ G ∈ L, ∃ D ∈ L, D ⊆ G ∧ S = G \ D

/-- A laminar family of nonempty subsets of U contains all singletons and, for nonempty U, U itself. It covers every column support. -/
def Realizes (U : Finset α) (supports : Finset (Finset α))
    (L : Finset (Finset α)) : Prop :=
  IsLaminar L ∧ (∀ A ∈ L, A.Nonempty ∧ A ⊆ U) ∧
    (∀ x ∈ U, ({x} : Finset α) ∈ L) ∧ (U.Nonempty → U ∈ L) ∧
    ∀ S ∈ supports, DolloCover L S

/-- All supports have Dollo covers in this family. -/
def CoversAll (L supports : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, DolloCover L S

/-- Some laminar cover exists, without requiring a prescribed universe or singleton leaves. -/
def Feasible (supports : Finset (Finset α)) : Prop :=
  ∃ L : Finset (Finset α), IsLaminar L ∧ CoversAll L supports

/-- Every support still lacking a cover is compatible with every current clade. -/
def ClosedFor (supports H : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, DolloCover H S ∨ ∀ F ∈ H, Compatible S F

/-- Every member is a subset of the given universe. -/
def Bounded (U : Finset α) (L : Finset (Finset α)) : Prop := ∀ A ∈ L, A ⊆ U

/-- Every taxon in U has a singleton clade. -/
def HasSingletons (U : Finset α) (L : Finset (Finset α)) : Prop :=
  ∀ x ∈ U, ({x} : Finset α) ∈ L

/-- Add the gain and loss forced when S crosses F. -/
def forceSet (H : Finset (Finset α)) (S F : Finset α) : Finset (Finset α) :=
  insert (S ∪ F) (insert (F \ S) H)

/-- Choose an uncovered support and a current clade that it crosses. Failure of closure guarantees such a pair. -/
noncomputable def badPair (supports H : Finset (Finset α)) (h : ¬ ClosedFor supports H) :
    Finset α × Finset α := Classical.choose (show
      ∃ p ∈ supports ×ˢ H, ¬ Compatible p.1 p.2 ∧ ¬ DolloCover H p.1 from by
      classical
      by_contra hn
      push Not at hn
      apply h
      intro S hS
      by_cases hc : DolloCover H S
      · exact Or.inl hc
      · right
        intro F hF
        by_contra hnc
        exact hc (hn (S, F) (Finset.mem_product.mpr ⟨hS, hF⟩) hnc))

/-- Reject a crossing family or exhausted budget. Otherwise stop at closure or force another pair. -/
noncomputable def saturate (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Option (Finset (Finset α))
  | 0, _ => none
  | fuel + 1, H => by
    classical
    exact if IsLaminar H then
      if h : ClosedFor supports H then some H
      else let p := badPair supports H h
           saturate supports fuel (forceSet H p.1 p.2)
    else none

/-- A closed laminar family on U with nonempty members and all singleton clades. -/
structure State (U : Finset α) (supports H : Finset (Finset α)) : Prop where
  laminar : IsLaminar H
  nonempty : ∀ A ∈ H, A.Nonempty
  bounded : Bounded U H
  singletons : HasSingletons U H
  closed : ClosedFor supports H

/-- Ordered pairs of nonempty disjoint current clades whose union is new. -/
noncomputable def candidatePairs (H : Finset (Finset α)) : Finset (Finset α × Finset α) := by
  classical
  exact (H ×ˢ H).filter (fun p => Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∪ p.2 ∉ H)

/-- Insert a tentative union and saturate with a fresh budget. -/
noncomputable def tryPair (U : Finset α) (supports H : Finset (Finset α))
    (p : Finset α × Finset α) : Option (Finset (Finset α)) :=
  saturate supports (U.card * (U.card + 1) + 1) (insert (p.1 ∪ p.2) H)

/-- The set of successful saturations of candidate pairs. -/
noncomputable def choices (U : Finset α) (supports H : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact (candidatePairs H).biUnion (fun p => match tryPair U supports H p with
    | none => ∅ | some K => {K})

/-- Select one successful extension, using finite choice. -/
noncomputable def nextChoice (U : Finset α) (supports H : Finset (Finset α))
    (h : (choices U supports H).Nonempty) : Finset (Finset α) := h.choose

/-- The star hierarchy, empty on an empty universe. -/
def initial (U : Finset α) : Finset (Finset α) :=
  (insert U (U.image (fun x => ({x} : Finset α)))).erase ∅

/-- Check coverage before each merge. Reject on exhaustion or when no extension succeeds. -/
noncomputable def decideFrom (U : Finset α) (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Bool
  | 0, _ => false
  | fuel + 1, H => by
    classical
    exact if CoversAll H supports then true
      else if h : (choices U supports H).Nonempty then
        decideFrom U supports fuel (nextChoice U supports H h)
      else false

/-- Run the Boolean loop from the star with quadratic fuel. -/
noncomputable def decide (U : Finset α) (supports : Finset (Finset α)) : Bool :=
  decideFrom U supports (U.card * (U.card + 1) + 1) (initial U)

/-- Keep the accepting hierarchy. Failure or exhaustion returns none. -/
noncomputable def buildFrom (U : Finset α) (supports : Finset (Finset α)) :
    ℕ → Finset (Finset α) → Option (Finset (Finset α))
  | 0, _ => none
  | fuel + 1, H => by
    classical
    exact if CoversAll H supports then some H
      else if h : (choices U supports H).Nonempty then
        buildFrom U supports fuel (nextChoice U supports H h)
      else none

/-- Distinct supports of a complete Boolean matrix. Equal rows retain separate indices. -/
def columns {m n : ℕ} (M : Fin m → Fin n → Bool) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun j => Finset.univ.filter fun i => M i j = true

/-- Run the witness-producing loop on all rows with the same quadratic fuel. -/
noncomputable def reconstruct {m n : ℕ} (M : Fin m → Fin n → Bool) :=
  let U : Finset (Fin m) := Finset.univ
  buildFrom U (columns M) (U.card * (U.card + 1) + 1) (initial U)

/-- Finite rooted ancestor order with linearly ordered paths. Each row has a separate unchanged pendant edge from its tip. -/
structure TaxonTree (m : ℕ) where
  V : Type
  nodes : Finset V
  allNodes : ∀ v, v ∈ nodes
  root : V
  tip : Fin m → V
  anc : V → V → Prop
  refl : ∀ v, anc v v
  trans : ∀ {a b c}, anc a b → anc b c → anc a c
  antisymm : ∀ {a b}, anc a b → anc b a → a = b
  path : ∀ {a b v}, anc a v → anc b v → anc a b ∨ anc b a
  rooted : ∀ v, anc root v
  reaches : ∀ v, ∃ i, anc v (tip i)

/-- Consecutive internal vertices in the ancestor order. -/
def TreeEdge {m : ℕ} (T : TaxonTree m) (a b : T.V) : Prop :=
  T.anc a b ∧ a ≠ b ∧ ∀ v, T.anc a v → T.anc v b → v = a ∨ v = b

/-- At most one adjacent change in each direction for this labelling. -/
def UniqueChanges {m : ℕ} (T : TaxonTree m) (f : T.V → Bool) : Prop :=
  ∀ a b c d, TreeEdge T a b → TreeEdge T c d →
    f a ≠ f b → f a = f c → f b = f d → a = c ∧ b = d

/-- All columns have a common tree, zero root, the prescribed rows and unique changes. -/
def TreeExplains {m n : ℕ} (T : TaxonTree m) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ f : T.V → Fin n → Bool, ∀ j,
    f T.root j = false ∧ (∀ i, f (T.tip i) j = M i j) ∧ UniqueChanges T (fun v => f v j)

/-- Row indices below a vertex. -/
noncomputable def BelowRows {m : ℕ} (T : TaxonTree m) (v : T.V) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => T.anc v (T.tip i))

/-- Descendant row sets of internal vertices and pendant leaves. -/
noncomputable def TreeClades {m : ℕ} (T : TaxonTree m) : Finset (Finset (Fin m)) :=
  T.nodes.image (BelowRows T) ∪ Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m)))

/-- A laminar cover extending the prescribed family. -/
def Model (supports H C : Finset (Finset α)) : Prop :=
  IsLaminar C ∧ H ⊆ C ∧ CoversAll C supports

/-- All consequences of supports crossing a new clade. -/
noncomputable def forcedBy (supports : Finset (Finset α)) (F : Finset α) :
    Finset (Finset α) := by
  classical
  exact (supports.filter fun S => ¬ Compatible S F).biUnion fun S => forceSet ∅ S F

/-- Process discovered clades outside the checked family. Charge full compatibility scans even on early failure. -/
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

/-- Start a worklist with one tentative new union. -/
noncomputable def queueTrial (U : Finset α) (supports H : Finset (Finset α))
    (p : Finset α × Finset α) :=
  worklist supports (2 * U.card - 1 + 1) (insert (p.1 ∪ p.2) H) H

/-- Sibling candidates with an untried union. -/
noncomputable def livePairs (H tried : Finset (Finset α)) : Finset (Finset α × Finset α) := by
  classical
  exact (candidatePairs H).filter fun p => p.1 ∪ p.2 ∉ tried ∧
    ∀ P ∈ H, (p.1 ⊂ P → p.1 ∪ p.2 ⊆ P) ∧ (p.2 ⊂ P → p.1 ∪ p.2 ⊆ P)

/-- Retain all attempted unions. Return a hierarchy if successful, trial count and compatibility charges. -/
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

/-- Begin at the star with an empty cache. -/
noncomputable def cached (U : Finset α) (supports : Finset (Finset α)) :=
  cachedFrom U supports (Nat.choose (2 * U.card - 1) 2 + 1) (initial U) ∅

/-- Replay a list of support and clade crossings, ending at a nonlaminar family. -/
def ConflictTrace (supports : Finset (Finset α)) :
    Finset (Finset α) → List (Finset α × Finset α) → Prop
  | H, [] => ¬ IsLaminar H
  | H, (S,F) :: xs => S ∈ supports ∧ F ∈ H ∧ ¬ Compatible S F ∧
      ConflictTrace supports (forceSet H S F) xs

/-- A conflicting trace of at most twice the number of taxa. -/
def ShortConflict (U : Finset α) (supports H : Finset (Finset α)) : Prop :=
  ∃ xs, ConflictTrace supports H xs ∧ xs.length ≤ 2 * U.card

/-- Either an initial conflict or a closed incomplete state with a short conflict for each sibling candidate. -/
def Refutation (U : Finset α) (supports seeds : Finset (Finset α)) : Prop :=
  ShortConflict U supports seeds ∨
    ∃ H, State U supports H ∧ seeds ⊆ H ∧ ¬ CoversAll H supports ∧
      ∀ p ∈ livePairs H ∅, ShortConflict U supports (insert (p.1 ∪ p.2) H)

/-- Delete each listed support if its removal preserves infeasibility. -/
noncomputable def trimPanel (U : Finset α) :
    List (Finset α) → Finset (Finset α) → Finset (Finset α)
  | [], A => A
  | x :: xs, A => trimPanel U xs (if decide U (A.erase x) then A else A.erase x)

/-- Row indices carrying a specified character. -/
def columnSupport {m n : ℕ} (M : Fin m → Fin n → Bool) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => M i j = true

/-- One explaining labelling avoids every loss on the requested columns. -/
def AvoidsLosses {m n : ℕ} (M : Fin m → Fin n → Bool) (J : Finset (Fin n)) : Prop :=
  ∃ T : TaxonTree m, ∃ f : T.V → Fin n → Bool, ∀ j,
    f T.root j = false ∧ (∀ i, f (T.tip i) j = M i j) ∧ UniqueChanges T (fun v => f v j) ∧
    (j ∈ J → ∀ a b, TreeEdge T a b → f a j = true → f b j = true)

namespace Mixed

/-- A support is empty, a clade or the disjoint union of two clades. -/
def StarCover (L : Finset (Finset α)) (S : Finset α) : Prop :=
  S = ∅ ∨ S ∈ L ∨ ∃ A ∈ L, ∃ B ∈ L, Disjoint A B ∧ S = A ∪ B

/-- A true tag permits two gains. A false tag permits a gain followed by a loss. -/
def TypedCover (L : Finset (Finset α)) (p : Bool × Finset α) : Prop :=
  if p.1 then StarCover L p.2 else DolloCover L p.2

/-- Every tagged support obeys its rule. -/
def mixedCoversAll (L : Finset (Finset α)) (supports : Finset (Bool × Finset α)) : Prop :=
  ∀ S ∈ supports, TypedCover L S

/-- Every uncovered tagged support is compatible with each clade. -/
def mixedClosedFor (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, TypedCover H S ∨ ∀ F ∈ H, Compatible S.2 F

/-- Select an uncovered support and a crossing clade. -/
noncomputable def mixedBadPair (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) (h : ¬ mixedClosedFor supports H) :
    (Bool × Finset α) × Finset α := Classical.choose (show
      ∃ p ∈ supports ×ˢ H, ¬ Compatible p.1.2 p.2 ∧ ¬ TypedCover H p.1 from by
      classical
      by_contra hn
      push Not at hn
      apply h
      intro S hS
      by_cases hc : TypedCover H S
      · exact Or.inl hc
      · right
        intro F hF
        by_contra hnc
        exact hc (hn (S, F) (Finset.mem_product.mpr ⟨hS, hF⟩) hnc))

/-- The first forced clade depends on the tag. -/
def ruleFirst (p : Bool × Finset α) (F : Finset α) : Finset α :=
  if p.1 then p.2 ∩ F else p.2 ∪ F

/-- The second forced clade depends on the tag. -/
def ruleSecond (p : Bool × Finset α) (F : Finset α) : Finset α :=
  if p.1 then p.2 \ F else F \ p.2

/-- Adjoin both consequences of a tagged crossing. -/
def mixedForceSet (H : Finset (Finset α)) (p : Bool × Finset α) (F : Finset α) :=
  insert (ruleFirst p F) (insert (ruleSecond p F) H)

/-- Saturate under the two rules together. -/
noncomputable def mixedSaturate (supports : Finset (Bool × Finset α)) :
    ℕ → Finset (Finset α) → Option (Finset (Finset α))
  | 0, _ => none
  | fuel + 1, H => by
    classical
    exact if IsLaminar H then
      if h : mixedClosedFor supports H then some H
      else let p := mixedBadPair supports H h
           mixedSaturate supports fuel (mixedForceSet H p.1 p.2)
    else none

/-- Close a tentative union under the tagged rules. -/
noncomputable def mixedTryPair (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α))
    (p : Finset α × Finset α) : Option (Finset (Finset α)) :=
  mixedSaturate supports (U.card * (U.card + 1) + 1) (insert (p.1 ∪ p.2) H)

/-- All successful tagged trials. -/
noncomputable def mixedChoices (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact (candidatePairs H).biUnion (fun p => match mixedTryPair U supports H p with
    | none => ∅ | some K => {K})

/-- Choose one successful trial. -/
noncomputable def mixedNextChoice (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α))
    (h : (mixedChoices U supports H).Nonempty) : Finset (Finset α) := h.choose

/-- Merge until all tagged supports have covers or no move remains. -/
noncomputable def mixedDecideFrom (U : Finset α) (supports : Finset (Bool × Finset α)) :
    ℕ → Finset (Finset α) → Bool
  | 0, _ => false
  | fuel + 1, H => by
    classical
    exact if mixedCoversAll H supports then true
      else if h : (mixedChoices U supports H).Nonempty then
        mixedDecideFrom U supports fuel (mixedNextChoice U supports H h)
      else false

/-- Nonempty perfect supports and nonempty complements of root-active supports. -/
def seedFamily (U : Finset α) (P R : Finset (Finset α)) : Finset (Finset α) :=
  (P ∪ R.image (fun A => U \ A)).erase ∅

/-- Keep the two character types distinct even on equal supports. -/
def tagged (D S : Finset (Finset α)) : Finset (Bool × Finset α) :=
  D.image (fun A => (false, A)) ∪ S.image (fun A => (true, A))

/-- Saturate the initial constraints, then run the mixed search. -/
noncomputable def recognize (U : Finset α) (P R D S : Finset (Finset α)) : Bool :=
  let fuel := U.card * (U.card + 1) + 1
  match mixedSaturate (tagged D S) fuel (initial U ∪ seedFamily U P R) with
  | none => false
  | some K => mixedDecideFrom U (tagged D S) fuel K

variable {m n p r d s : ℕ}

/-- No return to the root state, with at most one or two change targets. -/
def OneWay (T : TaxonTree m) (start two : Bool) (f : T.V → Bool) : Prop :=
  f T.root = start ∧
  (∀ u v, T.anc u v → f u ≠ start → f v ≠ start) ∧
  ∃ g h, (two = false → g = h) ∧
    ∀ a b, TreeEdge T a b → f a ≠ f b → b = g ∨ b = h

/-- Every column admits the specified one-way labelling. -/
def OneWayPanel (T : TaxonTree m) (start two : Bool) (M : Fin m → Fin n → Bool) : Prop :=
  ∀ j, ∃ f : T.V → Bool, OneWay T start two f ∧ ∀ i, f (T.tip i) = M i j

/-- One tree explains all four blocks, with root state one for the loss-only block. -/
def MixedTreeExplains (T : TaxonTree m) (P : Fin m → Fin p → Bool)
    (R : Fin m → Fin r → Bool) (D : Fin m → Fin d → Bool) (S : Fin m → Fin s → Bool) : Prop :=
  OneWayPanel T false false P ∧ OneWayPanel T true false R ∧
    TreeExplains T D ∧ OneWayPanel T false true S

end Mixed

def Overlap (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

omit [DecidableEq α] in
theorem compatible_symm {A B : Finset α} (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

end Dollo1
