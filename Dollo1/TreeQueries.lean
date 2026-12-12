module

public import Dollo1.Tree
public import Dollo1.Queries
public import Dollo1.Pairwise

/-! Loss avoidance on edges, including simultaneous requests on repeated columns. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

def columnSupport {m n : ℕ} (M : Fin m → Fin n → Bool) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => M i j = true

/-- One tree and one labelling explain all columns, with no downward change
from true to false on any edge for a column in J. -/
def AvoidsLosses {m n : ℕ} (M : Fin m → Fin n → Bool) (J : Finset (Fin n)) : Prop :=
  ∃ T : TaxonTree m, ∃ f : T.V → Fin n → Bool, ∀ j,
    f T.root j = false ∧ (∀ i, f (T.tip i) j = M i j) ∧ UniqueChanges T (fun v => f v j) ∧
    (j ∈ J → ∀ a b, TreeEdge T a b → f a j = true → f b j = true)

variable {m n : ℕ} {T : TaxonTree m}

theorem lossless_clade (f : T.V → Bool) (hz : f T.root = false) (hu : UniqueChanges T f)
    (hl : ∀ a b, TreeEdge T a b → f a = true → f b = true)
    (S : Finset (Fin m)) (hs : ∀ i, i ∈ S ↔ f (T.tip i) = true) (hne : S.Nonempty) :
    S ∈ TreeClades T := by
  obtain ⟨i,hi⟩ := hne
  have hv := (hs i).mp hi
  obtain ⟨a,g,hag,_,_,ha,hg⟩ := change_on_path f (T.rooted (T.tip i)) (by simp [hz,hv])
  have gain := hg.trans hv
  have eq : S = BelowRows T g := by
    ext k
    rw [hs,mem_below]
    constructor
    · intro hk
      obtain ⟨x,y,e,_,hyk,hx,hy⟩ :=
        change_on_path f (T.rooted (T.tip k)) (by simp [hz,hk])
      have eg := (hu a g x y hag e (by simp [ha,hz,gain]) (ha.trans hx.symm)
        (by rw [gain,hy,hk])).2
      rwa [eg]
    · intro h
      by_contra hn
      obtain ⟨x,y,e,_,_,hx,hy⟩ := change_on_path f h (by rw [gain]; exact Ne.symm hn)
      exact hn (hy.symm.trans (hl x y e (hx.trans gain)))
  rw [eq]
  exact below_is_clade _ _

theorem lossless_label {g : T.V} (hg : g ≠ T.root) :
    ∃ f : T.V → Bool, f T.root = false ∧ (∀ i, i ∈ BelowRows T g ↔ f (T.tip i) = true) ∧
      UniqueChanges T f ∧ ∀ a b, TreeEdge T a b → f a = true → f b = true := by
  classical
  let f := fun v => if T.anc g v then true else false
  have hf : ∀ v, f v = true ↔ T.anc g v := by simp [f]
  have hl : ∀ a b, TreeEdge T a b → f a = true → f b = true :=
    fun a b e ha => (hf b).mpr (T.trans ((hf a).mp ha) e.1)
  have entry : ∀ a b, TreeEdge T a b → f a ≠ f b → b = g := by
    intro a b e hn
    have ha : f a ≠ true := fun h => hn (h.trans (hl a b e h).symm)
    have hb : f b = true := by
      by_contra h
      exact hn ((Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr h).symm)
    exact edge_entry e ((hf b).mp hb) (fun h => ha ((hf a).mpr h))
  refine ⟨f,Bool.eq_false_iff.mpr (fun h => hg (T.antisymm ((hf _).mp h) (T.rooted _))),
    fun i => mem_below.trans (hf _).symm,?_,hl⟩
  intro a b c d hab hcd hn h1 h2
  have he := (entry a b hab hn).trans (entry c d hcd (by rwa [← h1,← h2])).symm
  exact ⟨edge_parent hab (he.symm ▸ hcd),he⟩

/-- Empty columns can always be labelled constantly false. Every other requested
column must occur as a clade in a single common hierarchy. -/
theorem tree_avoidance_iff {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (J : Finset (Fin n)) :
    AvoidsLosses M J ↔ ∃ L, Realizes Finset.univ (columns M) L ∧
      ∀ j ∈ J, (columnSupport M j).Nonempty → columnSupport M j ∈ L := by
  constructor
  · rintro ⟨T,f,hf⟩
    have hex : TreeExplains T M :=
      ⟨f,fun j => ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1⟩⟩
    refine ⟨_,tree_realizes hex,?_⟩
    intro j hj
    exact lossless_clade (fun v => f v j) (hf j).1 (hf j).2.2.1 ((hf j).2.2.2 hj) _
      (fun i => by simp [columnSupport,(hf j).2.1 i])
  rintro ⟨L,hL,hJ⟩
  obtain ⟨T,_,hits⟩ := tree_of_hierarchy hm hL
  have cols : ∀ j, ∃ f : T.V → Bool, f T.root = false ∧
      (∀ i, i ∈ columnSupport M j ↔ f (T.tip i) = true) ∧ UniqueChanges T f ∧
      (j ∈ J → ∀ a b, TreeEdge T a b → f a = true → f b = true) := by
    intro j
    by_cases hj : j ∈ J
    · by_cases hn : (columnSupport M j).Nonempty
      · obtain ⟨g,hg,he⟩ := hits _ (hJ j hj hn)
        obtain ⟨f,hz,hf,hu,hl⟩ := lossless_label hg
        rw [← he]
        exact ⟨f,hz,hf,hu,fun _ => hl⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        exact ⟨fun _ => false,rfl,by simp,fun _ _ _ _ _ _ h => (h rfl).elim,by simp⟩
    · have hs : columnSupport M j ∈ columns M :=
        Finset.mem_image_of_mem (columnSupport M) (Finset.mem_univ j)
      obtain ⟨f,hz,hf,hu⟩ := label_cover hits (hL.2.2.2.2 _ hs)
      exact ⟨f,hz,hf,hu,fun h => (hj h).elim⟩
  refine ⟨T,fun v j => Classical.choose (cols j) v,?_⟩
  intro j
  obtain ⟨hz,hf,hu,hl⟩ := Classical.choose_spec (cols j)
  exact ⟨hz,fun i => Bool.eq_iff_iff.mpr ((hf i).symm.trans (by simp [columnSupport])),hu,hl⟩

theorem tree_avoidance_laminar (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (J : Finset (Fin n)) :
    AvoidsLosses M J ↔ ∃ L, IsLaminar L ∧ (J.image (columnSupport M)).erase ∅ ⊆ L ∧
      CoversAll L (columns M) := by
  rw [tree_avoidance_iff hm]
  constructor
  · rintro ⟨L,hL,hJ⟩
    refine ⟨L,hL.1,?_,hL.2.2.2.2⟩
    intro A ha
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hmem
    exact hJ j hj (Finset.nonempty_iff_ne_empty.mpr hne)
  rintro ⟨L,hL,hJ,hc⟩
  let U : Finset (Fin m) := Finset.univ
  let K := L.erase ∅ ∪ initial U
  have incl : ∀ A ∈ L, A.Nonempty → A ∈ K := fun _ ha hn =>
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn.ne_empty,ha⟩)
  have compatible : ∀ A ∈ initial U, ∀ B, Compatible A B := by
    intro A ha B
    rcases (initial_mem ha).2 with rfl | ⟨x,_,rfl⟩
    · exact Or.inr (Or.inr (Finset.subset_univ _))
    · exact singleton_compatible x B
  refine ⟨K,⟨?_,?_,?_,?_,fun S hs => cover_of_nonempty_members incl (hc S hs)⟩,?_⟩
  · intro A ha B hb
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hL A (Finset.mem_erase.mp ha).2 B (Finset.mem_erase.mp hb).2
      · exact compatible_symm (compatible B hb A)
    · exact compatible A ha B
  · intro A ha
    refine ⟨?_,Finset.subset_univ _⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ha).1
    · exact (initial_mem ha).1
  · exact fun i hi => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun y => ({y} : Finset (Fin m))) hi)⟩)
  · exact fun hu => Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨hu.ne_empty,Finset.mem_insert_self _ _⟩)
  · intro j hj hn
    exact incl _ (hJ (Finset.mem_erase.mpr ⟨hn.ne_empty,
      Finset.mem_image_of_mem (columnSupport M) hj⟩)) hn

theorem tree_loss_avoidance {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (j : Fin n) (hf : Feasible (columns M)) (hne : (columnSupport M j).Nonempty) :
    AvoidsLosses M {j} ↔ ∃ K, saturate (columns M)
      ((Finset.univ : Finset (Fin m)).card * ((Finset.univ : Finset (Fin m)).card + 1) + 1)
      {columnSupport M j} = some K := by
  have hb : Bounded Finset.univ (columns M) := fun _ _ => Finset.subset_univ _
  have hs : columnSupport M j ∈ columns M :=
    Finset.mem_image_of_mem (columnSupport M) (Finset.mem_univ j)
  rw [tree_avoidance_laminar hm]
  simpa [Ne.symm hne.ne_empty] using loss_avoidance hb hf hs hne

/-- Diagonal pairs account for individual requests. The requested columns can
all avoid losses on one tree iff every pair can do so on some tree. -/
theorem tree_pairwise_avoidance {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool)
    (J : Finset (Fin n)) (hf : Feasible (columns M)) :
    AvoidsLosses M J ↔ ∀ j ∈ J, ∀ k ∈ J, AvoidsLosses M {j,k} := by
  constructor
  · rintro ⟨T,f,hf'⟩ j hj k hk
    refine ⟨T,f,fun x => ⟨(hf' x).1,(hf' x).2.1,(hf' x).2.2.1,?_⟩⟩
    intro hx
    apply (hf' x).2.2.2
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact (Finset.mem_singleton.mp hx).symm ▸ hk
  intro hp
  have hb : Bounded Finset.univ (columns M) := fun _ _ => Finset.subset_univ _
  rw [tree_avoidance_laminar hm]
  apply (pairwise_extension_iff hb (fun _ h =>
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1)
    (fun _ _ => Finset.subset_univ _) hf).mpr
  intro A ha B hb'
  obtain ⟨hna,hma⟩ := Finset.mem_erase.mp ha
  obtain ⟨hnb,hmb⟩ := Finset.mem_erase.mp hb'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hma
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hmb
  obtain ⟨L,hL,hJ⟩ := (tree_avoidance_iff hm M _).mp (hp j hj k hk)
  exact ⟨L,hL.1,hJ j (by simp) (Finset.nonempty_iff_ne_empty.mpr hna),
    hJ k (by simp) (Finset.nonempty_iff_ne_empty.mpr hnb),hL.2.2.2.2⟩

end Dollo1
