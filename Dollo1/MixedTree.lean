module

public import Dollo1.Mixed
public import Dollo1.Tree

/-! Edge semantics for perfect, root-active and parallel columns on the
same tree as the ordinary 1-Dollo columns. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1.Mixed

variable {m n : ℕ} {T : TaxonTree m}

/-- No return to the root state. Every changed edge ends at one of the
specified vertices, which coincide for the single-change rule. Since
parents are unique, this bounds the number of edges as well. -/
def OneWay (T : TaxonTree m) (start two : Bool) (f : T.V → Bool) : Prop :=
  f T.root = start ∧
  (∀ u v, T.anc u v → f u ≠ start → f v ≠ start) ∧
  ∃ g h, (two = false → g = h) ∧
    ∀ a b, TreeEdge T a b → f a ≠ f b → b = g ∨ b = h

def OneWayPanel (T : TaxonTree m) (start two : Bool) (M : Fin m → Fin n → Bool) : Prop :=
  ∀ j, ∃ f : T.V → Bool, OneWay T start two f ∧ ∀ i, f (T.tip i) = M i j

def OneWaySet (T : TaxonTree m) (start two : Bool) (A : Finset (Fin m)) : Prop :=
  ∃ f : T.V → Bool, OneWay T start two f ∧ ∀ i, i ∈ A ↔ f (T.tip i) ≠ start

theorem panel_columns (start two : Bool) (M : Fin m → Fin n → Bool) :
    OneWayPanel T start two M ↔
      ∀ A ∈ columns M, OneWaySet T start two (if start then Finset.univ \ A else A) := by
  let col := fun j => Finset.univ.filter fun i => M i j = true
  have eq : ∀ j i, i ∈ (if start then Finset.univ \ col j else col j) ↔ M i j ≠ start := by
    intro j i
    cases start <;> simp [col]
  constructor
  · intro h A ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, hi⟩ := h j
    exact ⟨f, hf, fun i => (eq j i).trans (by rw [hi])⟩
  intro h j
  obtain ⟨f, hf, hi⟩ := h (col j) (Finset.mem_image_of_mem col (Finset.mem_univ j))
  refine ⟨f, hf, ?_⟩
  intro i
  have ht := (hi i).symm.trans (eq j i)
  revert ht
  cases start <;> cases f (T.tip i) <;> cases M i j <;> simp

/-- A changed leaf has a transition on its path. Each transition supplies
the entire descendant set because return to the root state is forbidden. -/
theorem changed_clades {start two : Bool} {A : Finset (Fin m)}
    (ha : OneWaySet T start two A) :
    ∃ B C, (B = ∅ ∨ B ∈ TreeClades T) ∧ (C = ∅ ∨ C ∈ TreeClades T) ∧
      (two = false → B = C) ∧ A = B ∪ C := by
  classical
  obtain ⟨f, ⟨hz, hdown, g, h, hone, hedges⟩, hi⟩ := ha
  let part := fun v => if f v = start then ∅ else BelowRows T v
  have hp : ∀ v, part v = ∅ ∨ part v ∈ TreeClades T := by
    intro v
    unfold part
    split
    · exact Or.inl rfl
    · exact Or.inr (below_is_clade T v)
  refine ⟨part g, part h, hp g, hp h, fun e => congrArg part (hone e), ?_⟩
  ext i
  have sub : ∀ v, i ∈ part v → f (T.tip i) ≠ start := by
    intro v hv
    by_cases e : f v = start
    · simp [part, e] at hv
    · exact hdown _ _ (mem_below.mp (by simpa [part, e] using hv : i ∈ BelowRows T v)) e
  rw [hi, Finset.mem_union]
  refine ⟨?_, fun h' => h'.elim (sub g) (sub h)⟩
  intro hn
  obtain ⟨a, b, hab, _, hb, ea, eb⟩ := change_on_path f (T.rooted (T.tip i))
    (fun he => hn (he.symm.trans hz))
  have ne : f b ≠ start := fun e => hn (eb.symm.trans e)
  have hm : i ∈ part b := by simpa [part, ne] using (mem_below.mpr hb)
  rcases hedges a b hab (fun e => ne (e.symm.trans (ea.trans hz))) with rfl | rfl
  · exact Or.inl hm
  · exact Or.inr hm

theorem single_clade {start : Bool} {A : Finset (Fin m)}
    (h : OneWaySet T start false A) : A = ∅ ∨ A ∈ TreeClades T := by
  obtain ⟨B, C, hb, _, he, rfl⟩ := changed_clades h
  rw [he rfl, Finset.union_idempotent]
  rwa [← he rfl]

theorem parallel_clades {A : Finset (Fin m)} (h : OneWaySet T false true A) :
    StarCover (TreeClades T) A := by
  obtain ⟨B, C, hb, hc, _, rfl⟩ := changed_clades h
  rcases hb with rfl | hb
  · rw [Finset.empty_union]
    exact hc.imp_right Or.inl
  rcases hc with rfl | hc
  · rw [Finset.union_empty]
    exact Or.inr (Or.inl hb)
  rcases tree_laminar T B hb C hc with hd | hi | hi
  · exact Or.inr (Or.inr ⟨B, hb, C, hc, hd, rfl⟩)
  · rw [Finset.union_eq_right.mpr hi]
    exact Or.inr (Or.inl hc)
  · rw [Finset.union_eq_left.mpr hi]
    exact Or.inr (Or.inl hb)

/-- Label by the union of the two descendant cones. Taking the same
vertex twice specialises the construction to one transition. -/
theorem label_cones (start two : Bool) (g h : T.V)
    (hg : g ≠ T.root) (hh : h ≠ T.root) (he : two = false → g = h) :
    OneWaySet T start two (BelowRows T g ∪ BelowRows T h) := by
  classical
  let f := fun v => if T.anc g v ∨ T.anc h v then !start else start
  have hf : ∀ v, f v ≠ start ↔ T.anc g v ∨ T.anc h v := by
    intro v
    unfold f
    by_cases e : T.anc g v ∨ T.anc h v <;> simp [e]
  refine ⟨f, ⟨?_, ?_, g, h, he, ?_⟩, ?_⟩
  · by_contra hn
    rcases (hf _).mp hn with h1 | h2
    · exact hg (T.antisymm h1 (T.rooted _))
    · exact hh (T.antisymm h2 (T.rooted _))
  · intro a b hab hn
    exact (hf b).mpr (((hf a).mp hn).imp (fun h => T.trans h hab) (fun h => T.trans h hab))
  · intro a b hab hn
    have na : ¬ (T.anc g a ∨ T.anc h a) := by
      intro ha
      have hb := ha.imp (fun h => T.trans h hab.1) (fun h => T.trans h hab.1)
      exact hn (by simp [f, ha, hb])
    have nb : f b ≠ start := fun hb => hn (by rw [hb]; simp [f, na])
    rcases (hf _).mp nb with h1 | h2
    · exact Or.inl (edge_entry hab h1 (fun h => na (Or.inl h)))
    · exact Or.inr (edge_entry hab h2 (fun h => na (Or.inr h)))
  · intro i
    rw [Finset.mem_union, mem_below, mem_below, hf]

theorem label_single {L : Finset (Finset (Fin m))}
    (hits : ∀ A ∈ L, ∃ g, g ≠ T.root ∧ BelowRows T g = A)
    (start two : Bool) {A : Finset (Fin m)} (h : A = ∅ ∨ A ∈ L) :
    OneWaySet T start two A := by
  rcases h with rfl | h
  · exact ⟨fun _ => start, ⟨rfl, fun _ _ _ hn => hn, T.root, T.root, fun _ => rfl,
      fun _ _ _ hn => (hn rfl).elim⟩, by simp⟩
  obtain ⟨g, hg, rfl⟩ := hits A h
  simpa using label_cones start two g g hg hg (fun _ => rfl)

theorem label_star {L : Finset (Finset (Fin m))}
    (hits : ∀ A ∈ L, ∃ g, g ≠ T.root ∧ BelowRows T g = A)
    {A : Finset (Fin m)} (h : StarCover L A) : OneWaySet T false true A := by
  rcases h with h | h | ⟨B, hb, C, hc, _, rfl⟩
  · exact label_single hits false true (Or.inl h)
  · exact label_single hits false true (Or.inr h)
  obtain ⟨g, hg, rfl⟩ := hits B hb
  obtain ⟨d, hd, rfl⟩ := hits C hc
  exact label_cones false true g d hg hd (by simp)

variable {p r d s : ℕ}

/-- The four column blocks share one tree. They have independent widths,
so every block may also be absent. -/
def MixedTreeExplains (T : TaxonTree m) (P : Fin m → Fin p → Bool)
    (R : Fin m → Fin r → Bool) (D : Fin m → Fin d → Bool) (S : Fin m → Fin s → Bool) : Prop :=
  OneWayPanel T false false P ∧ OneWayPanel T true false R ∧
    TreeExplains T D ∧ OneWayPanel T false true S

theorem mixed_tree_clades_iff (hm : 0 < m) (P : Fin m → Fin p → Bool)
    (R : Fin m → Fin r → Bool) (D : Fin m → Fin d → Bool) (S : Fin m → Fin s → Bool)
    (L : Finset (Finset (Fin m))) :
    (∃ T : TaxonTree m, MixedTreeExplains T P R D S ∧ TreeClades T = L) ↔
      Realizes Finset.univ (columns D) L ∧
      seedFamily Finset.univ (columns P) (columns R) ⊆ L ∧
      (∀ A ∈ columns S, StarCover L A) := by
  constructor
  · rintro ⟨T, ⟨hp, hr, hd, hs⟩, rfl⟩
    refine ⟨tree_realizes hd, ?_, fun A ha =>
      parallel_clades ((panel_columns false true S).mp hs A ha)⟩
    intro A ha
    obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp ha
    rcases Finset.mem_union.mp hm' with h | h
    · exact (single_clade ((panel_columns false false P).mp hp A h)).resolve_left hne
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
    exact (single_clade ((panel_columns true false R).mp hr B hb)).resolve_left hne
  rintro ⟨hl, hk, hs⟩
  obtain ⟨T, ht, hits⟩ := tree_of_hierarchy hm hl
  refine ⟨T, ⟨(panel_columns false false P).mpr ?_, (panel_columns true false R).mpr ?_,
    ?_, (panel_columns false true S).mpr (fun A ha => label_star hits (hs A ha))⟩, ht⟩
  · intro A ha
    apply label_single hits
    by_cases h : A = ∅
    · exact Or.inl h
    exact Or.inr (hk (Finset.mem_erase.mpr ⟨h, Finset.mem_union_left _ ha⟩))
  · intro A ha
    apply label_single hits
    by_cases h : Finset.univ \ A = ∅
    · exact Or.inl h
    exact Or.inr (hk (Finset.mem_erase.mpr ⟨h, Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun B => Finset.univ \ B) ha)⟩))
  · let col := fun j => Finset.univ.filter fun i => D i j = true
    have cols := fun j => label_cover hits (hl.2.2.2.2 (col j)
      (Finset.mem_image_of_mem col (Finset.mem_univ j)))
    refine ⟨fun v j => Classical.choose (cols j) v, ?_⟩
    intro j
    obtain ⟨hz, hf, hu⟩ := Classical.choose_spec (cols j)
    refine ⟨hz, ?_, hu⟩
    intro i
    apply Bool.eq_iff_iff.mpr
    exact (hf i).symm.trans (by simp [col])

/-- Correctness of mixed recognition for nonempty taxon sets, in terms of
state changes along edges of one rooted tree. -/
theorem mixed_tree_decision (hm : 0 < m) (P : Fin m → Fin p → Bool)
    (R : Fin m → Fin r → Bool) (D : Fin m → Fin d → Bool) (S : Fin m → Fin s → Bool) :
    recognize Finset.univ (columns P) (columns R) (columns D) (columns S) = true ↔
      ∃ T : TaxonTree m, MixedTreeExplains T P R D S := by
  have bound : ∀ H : Finset (Finset (Fin m)), Bounded Finset.univ H :=
    fun _ _ _ => Finset.subset_univ _
  rw [mixed_decision _ _ _ _ _ (bound _) (bound _) (bound _) (bound _)]
  constructor
  · rintro ⟨L, hl⟩
    obtain ⟨T, ht, _⟩ := (mixed_tree_clades_iff hm P R D S L).mpr hl
    exact ⟨T, ht⟩
  · rintro ⟨T, ht⟩
    exact ⟨TreeClades T, (mixed_tree_clades_iff hm P R D S _).mp ⟨T, ht, rfl⟩⟩

end Dollo1.Mixed
