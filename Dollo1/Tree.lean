module

public import Dollo1.Reconstruction

/-! Rooted phylogenies, adjacent edge changes and the hierarchy translation. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

/-- The internal vertices form a finite rooted ancestor order. The ancestors
of each vertex are linearly ordered. Row i is a separate leaf attached by
an unchanged edge to tip i. Every internal vertex leads to some such leaf. -/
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

/-- A directed internal edge is a strict ancestor pair with no intervening vertex. -/
def TreeEdge {m : ℕ} (T : TaxonTree m) (a b : T.V) : Prop :=
  T.anc a b ∧ a ≠ b ∧ ∀ v, T.anc a v → T.anc v b → v = a ∨ v = b

/-- For each of the two directions of state change, at most one edge has
that change. Unchanged edges are unrestricted. -/
def UniqueChanges {m : ℕ} (T : TaxonTree m) (f : T.V → Bool) : Prop :=
  ∀ a b c d, TreeEdge T a b → TreeEdge T c d →
    f a ≠ f b → f a = f c → f b = f d → a = c ∧ b = d

/-- A matrix labelling on T starts at zero, gives each leaf its row, and
allows at most one gain and at most one loss per column on the entire tree. -/
def TreeExplains {m n : ℕ} (T : TaxonTree m) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ f : T.V → Fin n → Bool, ∀ j,
    f T.root j = false ∧ (∀ i, f (T.tip i) j = M i j) ∧ UniqueChanges T (fun v => f v j)

/-- The rows descended from an internal vertex. -/
noncomputable def BelowRows {m : ℕ} (T : TaxonTree m) (v : T.V) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => T.anc v (T.tip i))

/-- All descendant leaf sets, including those of the row leaves themselves. -/
noncomputable def TreeClades {m : ℕ} (T : TaxonTree m) : Finset (Finset (Fin m)) :=
  T.nodes.image (BelowRows T) ∪ Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m)))

variable {m n : ℕ} {T : TaxonTree m}

theorem mem_below {v : T.V} {i : Fin m} : i ∈ BelowRows T v ↔ T.anc v (T.tip i) := by
  classical
  simp [BelowRows]

theorem below_mono {u v : T.V} (h : T.anc u v) : BelowRows T v ⊆ BelowRows T u :=
  fun _ hi => mem_below.mpr (T.trans h (mem_below.mp hi))

theorem below_is_clade (T : TaxonTree m) (v : T.V) : BelowRows T v ∈ TreeClades T :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (T.allNodes v))

theorem tree_singleton (T : TaxonTree m) (i : Fin m) : ({i} : Finset (Fin m)) ∈ TreeClades T :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem tree_laminar (T : TaxonTree m) : IsLaminar (TreeClades T) := by
  intro A hA B hB
  rcases Finset.mem_union.mp hA with ha | ha
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hB with hb | hb
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
      by_cases h : ∃ i, T.anc a (T.tip i) ∧ T.anc b (T.tip i)
      · obtain ⟨_, h1, h2⟩ := h
        rcases T.path h1 h2 with h3 | h3
        · exact Or.inr (Or.inr (below_mono h3))
        · exact Or.inr (Or.inl (below_mono h3))
      · exact Or.inl (Finset.disjoint_left.mpr fun i h1 h2 =>
          h ⟨i, mem_below.mp h1, mem_below.mp h2⟩)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact compatible_symm (singleton_compatible i _)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact singleton_compatible i B

theorem edge_parent {a b c : T.V} (ha : TreeEdge T a c) (hb : TreeEdge T b c) : a = b := by
  rcases T.path ha.1 hb.1 with h | h
  · exact ((ha.2.2 b h hb.1).resolve_right hb.2.1).symm
  · exact (hb.2.2 a h ha.1).resolve_right ha.2.1

theorem edge_entry {a b g : T.V} (h : TreeEdge T a b)
    (hy : T.anc g b) (hn : ¬ T.anc g a) : b = g := by
  have h1 := (T.path h.1 hy).resolve_right hn
  exact ((h.2.2 g h1 hy).resolve_left (fun e => hn (e.symm ▸ T.refl a))).symm

/-- Differently labelled endpoints of a path force a transition on an actual
edge of that path. Take the last vertex of the starting colour and its successor. -/
theorem change_on_path (f : T.V → Bool) {u v : T.V} (h : T.anc u v)
    (hf : f u ≠ f v) :
    ∃ a b, TreeEdge T a b ∧ T.anc u a ∧ T.anc b v ∧ f a = f u ∧ f b = f v := by
  classical
  let depth := fun a => (T.nodes.filter (fun b => T.anc b a)).card
  have lt : ∀ {a b}, T.anc a b → a ≠ b → depth a < depth b := by
    intro a b hab hn
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      exact Finset.mem_filter.mpr ⟨T.allNodes c, T.trans (Finset.mem_filter.mp hc).2 hab⟩
    · intro heq
      have hb : b ∈ T.nodes.filter (fun c => T.anc c b) :=
        Finset.mem_filter.mpr ⟨T.allNodes b, T.refl b⟩
      rw [← heq] at hb
      exact hn (T.antisymm hab (Finset.mem_filter.mp hb).2)
  let A := T.nodes.filter fun a => T.anc u a ∧ T.anc a v ∧ f a = f u
  have hA : u ∈ A := Finset.mem_filter.mpr ⟨T.allNodes u, T.refl u, h, rfl⟩
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image depth ⟨u,hA⟩
  obtain ⟨_, hua, hav, hfa⟩ := Finset.mem_filter.mp ha
  let B := T.nodes.filter fun b => T.anc a b ∧ a ≠ b ∧ T.anc b v
  have hv : v ∈ B := Finset.mem_filter.mpr ⟨T.allNodes v, hav,
    fun e => hf (hfa.symm.trans (congrArg f e)), T.refl v⟩
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image depth ⟨v,hv⟩
  obtain ⟨_, hab, hn, hbv⟩ := Finset.mem_filter.mp hb
  refine ⟨a,b,⟨hab,hn,?_⟩,hua,hbv,hfa,?_⟩
  · intro c hac hcb
    by_cases he : c = a
    · exact Or.inl he
    right
    by_contra hn'
    exact (lt hcb hn').not_ge (hmin c (Finset.mem_filter.mpr
      ⟨T.allNodes c, hac, Ne.symm he, T.trans hcb hbv⟩))
  · have hneq : f b ≠ f u := fun he => (lt hab hn).not_ge (hmax b
      (Finset.mem_filter.mpr ⟨T.allNodes b, T.trans hua hab, hbv, he⟩))
    revert hneq hf
    cases f b <;> cases f u <;> cases f v <;> simp

theorem edge_column_cover (f : T.V → Bool) (hz : f T.root = false) (hu : UniqueChanges T f)
    (S : Finset (Fin m)) (hs : ∀ i, i ∈ S ↔ f (T.tip i) = true) :
    DolloCover (TreeClades T) S := by
  by_cases hp : ∃ v, f v = true
  · obtain ⟨v,hv⟩ := hp
    obtain ⟨a,g,hag,_,_,ha,hg⟩ := change_on_path f (T.rooted v) (by simp [hz,hv])
    have gain : f g = true := hg.trans hv
    have zero : f a = false := ha.trans hz
    have down : ∀ w, f w = true → T.anc g w := by
      intro w hw
      obtain ⟨x,y,e,_,hyw,hx,hy⟩ := change_on_path f (T.rooted w) (by simp [hz,hw])
      have eg := (hu a g x y hag e (by simp [zero,gain]) (ha.trans hx.symm)
        (by rw [gain,hy,hw])).2
      rwa [eg]
    by_cases hl : ∃ d, T.anc g d ∧ f d = false
    · obtain ⟨z,hgz,hz'⟩ := hl
      obtain ⟨b,d,hbd,hgb,_,hb,hd⟩ := change_on_path f hgz (by simp [gain,hz'])
      have hgd := T.trans hgb hbd.1
      have loss := hd.trans hz'
      have nod : ∀ w, T.anc d w → f w = true → False := by
        intro w hdw hw
        obtain ⟨x,y,e,hdx,_,hx,hy⟩ := change_on_path f hdw (by simp [loss,hw])
        have ge := (hu a g x y hag e (by simp [zero,gain]) (by rw [zero,hx,loss])
          (by rw [gain,hy,hw])).2
        have hdg : T.anc d g := by rw [ge]; exact T.trans hdx e.1
        rw [T.antisymm hgd hdg,loss] at gain
        contradiction
      refine Or.inr (Or.inr ⟨BelowRows T g,below_is_clade _ _,BelowRows T d,
        below_is_clade _ _,below_mono hgd,?_⟩)
      ext i
      rw [hs,Finset.mem_sdiff,mem_below,mem_below]
      constructor
      · exact fun h => ⟨down _ h,fun hi => nod _ hi h⟩
      rintro ⟨hgi, hndi⟩
      by_contra hn
      have hi : f (T.tip i) = false := Bool.eq_false_iff.mpr hn
      obtain ⟨x,y,e,_,hyi,hx,hy⟩ := change_on_path f hgi (by simp [gain,hi])
      have dy := (hu b d x y hbd e (by simp [hb,gain,loss]) (hb.trans hx.symm)
        (by rw [loss,hy,hi])).2
      exact hndi (by rwa [dy])
    · have eq : S = BelowRows T g := by
        ext i
        rw [hs,mem_below]
        exact ⟨down _,fun hi => Classical.byContradiction fun hn =>
          hl ⟨_,hi,Bool.eq_false_iff.mpr hn⟩⟩
      rw [eq]
      exact Or.inr (Or.inl (below_is_clade T g))
  · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hp ⟨_,(hs i).mp hi⟩)

theorem tree_realizes {M : Fin m → Fin n → Bool} (h : TreeExplains T M) :
    Realizes Finset.univ (columns M) (TreeClades T) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨tree_laminar T,?_,fun i _ => tree_singleton T i,?_,?_⟩
  · intro A hA
    refine ⟨?_,Finset.subset_univ _⟩
    rcases Finset.mem_union.mp hA with ha | ha
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i,hi⟩ := T.reaches a
      exact ⟨i,mem_below.mpr hi⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.singleton_nonempty _
  · intro _
    have he : BelowRows T T.root = Finset.univ := by ext i; simp [mem_below,T.rooted]
    exact he ▸ below_is_clade T T.root
  · intro S hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    exact edge_column_cover (fun v => f v j) (hf j).1 (hf j).2.2 _
      (fun i => by simp [(hf j).2.1 i])

/-- Reverse inclusion gives the branching vertices, with a new root above the
full clade. The singleton vertices allow a gain or loss specific to one row. -/
theorem tree_of_hierarchy (hm : 0 < m) {M : Fin m → Fin n → Bool}
    {L : Finset (Finset (Fin m))} (h : Realizes Finset.univ (columns M) L) :
    ∃ T : TaxonTree m, TreeClades T = L ∧ ∀ A ∈ L, ∃ g, g ≠ T.root ∧ BelowRows T g = A := by
  classical
  let C := {A // A ∈ L}
  let tip := fun i : Fin m => some (⟨{i},h.2.2.1 i (Finset.mem_univ _)⟩ : C)
  let anc : Option C → Option C → Prop
    | none, _ => True
    | some _, none => False
    | some A, some B => B.val ⊆ A.val
  let T : TaxonTree m := {
    V := Option C
    nodes := insert none (L.attach.image some)
    allNodes := by
      intro v
      cases v with
      | none => exact Finset.mem_insert_self _ _
      | some a => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ a))
    root := none
    tip := tip
    anc := anc
    refl := by intro v; cases v <;> simp [anc]
    trans := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [anc]
      exact fun h1 h2 => Finset.Subset.trans h2 h1
    antisymm := by
      intro a b
      cases a <;> cases b <;> simp [anc]
      exact fun h1 h2 => Subtype.ext (Finset.Subset.antisymm h2 h1)
    path := by
      intro a b v
      cases a with
      | none => exact fun _ _ => Or.inl trivial
      | some A =>
        cases b with
        | none => exact fun _ _ => Or.inr trivial
        | some B =>
          cases v with
          | none => exact fun h0 => False.elim h0
          | some V =>
            intro ha hb
            rcases h.1 A.val A.property B.val B.property with hd | hl | hr
            · obtain ⟨i,hi⟩ := (h.2.1 _ V.property).1
              exact False.elim (Finset.disjoint_left.mp hd (ha hi) (hb hi))
            · exact Or.inr hl
            · exact Or.inl hr
    rooted := fun _ => trivial
    reaches := by
      intro v
      cases v with
      | none => exact ⟨⟨0,hm⟩,trivial⟩
      | some A =>
        obtain ⟨i,hi⟩ := (h.2.1 _ A.property).1
        exact ⟨i,Finset.singleton_subset_iff.mpr hi⟩
  }
  have eq : ∀ A : C, BelowRows T (some A) = A.val := by
    intro A
    ext i
    rw [mem_below]
    change anc (some A) (tip i) ↔ i ∈ A.val
    exact Finset.singleton_subset_iff
  have hits : ∀ A ∈ L, ∃ g, g ≠ T.root ∧ BelowRows T g = A := by
    intro A hA
    exact ⟨some (⟨A,hA⟩ : C),Option.some_ne_none _,eq ⟨A,hA⟩⟩
  refine ⟨T,Finset.Subset.antisymm ?_ ?_,hits⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with ha | ha
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
      change Option C at v
      cases v with
      | none =>
        have he : BelowRows T none = Finset.univ := by
          ext i
          exact iff_of_true (mem_below.mpr (T.rooted _)) (Finset.mem_univ i)
        rw [he]
        exact h.2.2.2.1 ⟨⟨0,hm⟩,Finset.mem_univ _⟩
      | some a => rw [eq]; exact a.property
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact h.2.2.1 i hi
  · intro A hA
    obtain ⟨g,_,rfl⟩ := hits A hA
    exact below_is_clade _ _

/-- Colour an entire descendant subtree except for an optional deleted subtree.
The only possible changes are on the incoming edges of their roots. -/
theorem label_interval (S : Finset (Fin m)) (g : T.V) (hg : g ≠ T.root) (d : Option T.V)
    (hs : ∀ i, i ∈ S ↔ T.anc g (T.tip i) ∧ ¬ ∃ u, d = some u ∧ T.anc u (T.tip i)) :
    ∃ f : T.V → Bool, f T.root = false ∧ (∀ i, i ∈ S ↔ f (T.tip i) = true) ∧
      UniqueChanges T f := by
  classical
  let loss := fun v => ∃ u, d = some u ∧ T.anc u v
  let f := fun v => if T.anc g v ∧ ¬ loss v then true else false
  have hf : ∀ v, f v = true ↔ T.anc g v ∧ ¬ loss v := by simp [f]
  have gain : ∀ a b, TreeEdge T a b → f a ≠ true → f b = true → b = g := by
    intro a b he ha hb
    obtain ⟨hgb,hnb⟩ := (hf b).mp hb
    refine edge_entry he hgb (fun hga => ha ((hf a).mpr ⟨hga,?_⟩))
    rintro ⟨u,hu,hua⟩
    exact hnb ⟨u,hu,T.trans hua he.1⟩
  have drop : ∀ a b, TreeEdge T a b → f a = true → f b ≠ true → d = some b := by
    intro a b he ha hb
    obtain ⟨hga,hna⟩ := (hf a).mp ha
    have hl : loss b := Classical.byContradiction fun hn =>
      hb ((hf b).mpr ⟨T.trans hga he.1,hn⟩)
    obtain ⟨u,hu,hub⟩ := hl
    rwa [edge_entry he hub (fun hua => hna ⟨u,hu,hua⟩)]
  refine ⟨f,Bool.eq_false_iff.mpr (fun h => hg (T.antisymm ((hf _).mp h).1 (T.rooted _))),
    fun i => (hs i).trans (hf _).symm,?_⟩
  intro a b c e hab hce hn h1 h2
  have he : b = e := by
    by_cases ha : f a = true
    · have hb : f b ≠ true := fun hb => hn (ha.trans hb.symm)
      exact Option.some.inj ((drop a b hab ha hb).symm.trans
        (drop c e hce (h1.symm.trans ha) (by rwa [← h2])))
    · have hb : f b = true := by
        by_contra h
        exact hn ((Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr h).symm)
      exact (gain a b hab ha hb).trans (gain c e hce (by rwa [← h1]) (h2.symm.trans hb)).symm
  exact ⟨edge_parent hab (he.symm ▸ hce),he⟩

theorem label_cover {L : Finset (Finset (Fin m))}
    (hits : ∀ A ∈ L, ∃ g, g ≠ T.root ∧ BelowRows T g = A)
    {S : Finset (Fin m)} (hs : DolloCover L S) :
    ∃ f : T.V → Bool, f T.root = false ∧ (∀ i, i ∈ S ↔ f (T.tip i) = true) ∧
      UniqueChanges T f := by
  rcases hs with rfl | hS | ⟨G,hG,D,hD,_,rfl⟩
  · exact ⟨fun _ => false,rfl,by simp,fun _ _ _ _ _ _ hn => (hn rfl).elim⟩
  · obtain ⟨g,hg,rfl⟩ := hits S hS
    exact label_interval _ g hg none (fun i => by simp [mem_below])
  · obtain ⟨g,hg,rfl⟩ := hits G hG
    obtain ⟨d,_,rfl⟩ := hits D hD
    exact label_interval _ g hg (some d) (fun i => by simp [mem_below])

/-- The hierarchy description is exact, even when the clade family is prescribed. -/
theorem tree_clades_iff {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (L : Finset (Finset (Fin m))) :
    (∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L) ↔
      Realizes Finset.univ (columns M) L := by
  constructor
  · rintro ⟨T,hT,rfl⟩
    exact tree_realizes hT
  intro h
  obtain ⟨T,hT,hits⟩ := tree_of_hierarchy hm h
  let S := fun j => Finset.univ.filter fun i => M i j = true
  have cols := fun j => label_cover hits (h.2.2.2.2 (S j)
    (Finset.mem_image_of_mem S (Finset.mem_univ j)))
  refine ⟨T,⟨fun v j => Classical.choose (cols j) v,?_⟩,hT⟩
  intro j
  obtain ⟨hz,hf,hu⟩ := Classical.choose_spec (cols j)
  refine ⟨hz,?_,hu⟩
  intro i
  apply Bool.eq_iff_iff.mpr
  exact (hf i).symm.trans (by simp [S])

theorem tree_iff_hierarchy {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) :
    (∃ T : TaxonTree m, TreeExplains T M) ↔
      ∃ L, Realizes Finset.univ (columns M) L := by
  constructor
  · rintro ⟨T,h⟩
    exact ⟨_,tree_realizes h⟩
  · rintro ⟨L,h⟩
    obtain ⟨T,hT,_⟩ := (tree_clades_iff hm M L).mpr h
    exact ⟨T,hT⟩

/-- Greedy failure rules out every tree. On success the returned hierarchy
is exactly the clade family of a tree explaining the input matrix. -/
theorem tree_reconstruction {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) :
    match reconstruct M with
    | none => ¬ ∃ T : TaxonTree m, TreeExplains T M
    | some L => ∃ T : TaxonTree m, TreeExplains T M ∧ TreeClades T = L := by
  have h := matrix_reconstruction M
  cases he : reconstruct M with
  | none =>
    rw [he] at h
    exact fun hT => h ((tree_iff_hierarchy hm M).mp hT)
  | some L =>
    rw [he] at h
    exact (tree_clades_iff hm M L).mpr h

end Dollo1
