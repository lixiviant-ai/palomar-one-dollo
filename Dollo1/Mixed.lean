module

public import Dollo1.Main

/-! Mixed recognition. A true tag means two gains and a false tag means one gain
and at most one loss. Pure gains and pure losses enter as initial constraints.
The same finite pair search serves both rules. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1.Mixed

variable {α : Type} [DecidableEq α]

/-- At most two disjoint clades, including the empty union. -/
def StarCover (L : Finset (Finset α)) (S : Finset α) : Prop :=
  S = ∅ ∨ S ∈ L ∨ ∃ A ∈ L, ∃ B ∈ L, Disjoint A B ∧ S = A ∪ B

theorem star_transfer {C H : Finset (Finset α)} {S : Finset α}
    (hm : ∀ A ∈ C, A.Nonempty → A ∈ H) (hc : StarCover C S) : StarCover H S := by
  have single : ∀ A ∈ C, A = ∅ ∨ A ∈ H := by
    intro A hA
    by_cases h : A = ∅
    · exact Or.inl h
    exact Or.inr (hm A hA (Finset.nonempty_iff_ne_empty.mpr h))
  rcases hc with h | h | ⟨A, ha, B, hb, hd, rfl⟩
  · exact Or.inl h
  · exact (single S h).imp_right Or.inl
  rcases single A ha with rfl | ha'
  · rw [Finset.empty_union]
    exact (single B hb).imp_right Or.inl
  rcases single B hb with rfl | hb'
  · rw [Finset.union_empty]
    exact Or.inr (Or.inl ha')
  exact Or.inr (Or.inr ⟨A, ha', B, hb', hd, rfl⟩)

theorem star_restrict {L : Finset (Finset α)} {S U : Finset α}
    (hs : S ⊆ U) (hc : StarCover L S) :
    StarCover (L.image (fun A => A ∩ U)) S := by
  have hm : ∀ A ∈ L, A ⊆ S → A ∈ L.image (fun B => B ∩ U) :=
    fun A ha h => Finset.mem_image.mpr ⟨A, ha, Finset.inter_eq_left.mpr (h.trans hs)⟩
  rcases hc with h | h | ⟨A, ha, B, hb, hd, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (hm S h (Finset.Subset.refl _)))
  exact Or.inr (Or.inr ⟨A, hm A ha Finset.subset_union_left,
    B, hm B hb Finset.subset_union_right, hd, rfl⟩)

theorem star_graft {L : Finset (Finset α)} {S F : Finset α} {r : α}
    (hr : r ∈ F) (hc : StarCover L S) (h : Compatible S F) :
    StarCover (graft L F r) S := by
  rcases hc with h0 | h1 | ⟨A, ha, B, hb, hd, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (graft_retains hr h1 h))
  by_cases hi : A ∪ B ⊆ F
  · have ht : ∀ T ∈ L, T ⊆ A ∪ B → T ∈ graft L F r := fun T ht hs =>
      graft_retains hr ht (Or.inr (Or.inl (hs.trans hi)))
    exact Or.inr (Or.inr ⟨A, ht A ha Finset.subset_union_left,
      B, ht B hb Finset.subset_union_right, hd, rfl⟩)
  have hf : outer F r (A ∪ B) = A ∪ B := by
    rcases h with h | h | h
    · exact outer_fixed_disjoint F r hr h
    · exact (hi h).elim
    · exact outer_fixed_contains F r hr h
  have ht : ∀ T ∈ L, outer F r T ∈ graft L F r := fun T ht =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (outer F r) ht)
  exact Or.inr (Or.inr ⟨_, ht A ha, _, ht B hb, outer_disjoint F r hd,
    hf.symm.trans (outer_union F r A B)⟩)

theorem star_forces {C : Finset (Finset α)} {S F : Finset α}
    (hc : IsLaminar C) (hf : F ∈ C) (hs : StarCover C S)
    (h : ¬ Compatible S F) : S ∩ F ∈ C ∧ S \ F ∈ C := by
  have split : ∀ A ∈ C, ∀ B ∈ C, A ⊆ F → Disjoint B F →
      (A ∪ B) ∩ F ∈ C ∧ (A ∪ B) \ F ∈ C := by
    intro A ha B hb hi hd
    have he : (A ∪ B) ∩ F = A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      have : x ∈ A → x ∈ F := fun h => hi h
      have : x ∈ B → x ∉ F := fun h => Finset.disjoint_left.mp hd h
      tauto
    have he' : (A ∪ B) \ F = B := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have : x ∈ A → x ∈ F := fun h => hi h
      have : x ∈ B → x ∉ F := fun h => Finset.disjoint_left.mp hd h
      tauto
    rw [he, he']
    exact ⟨ha, hb⟩
  rcases hs with rfl | hs | ⟨A, ha, B, hb, _, rfl⟩
  · exact (h (Or.inl (by simp))).elim
  · exact (h (hc S hs F hf)).elim
  have na : ¬ F ⊆ A := fun e => h (Or.inr (Or.inr (e.trans Finset.subset_union_left)))
  have nb : ¬ F ⊆ B := fun e => h (Or.inr (Or.inr (e.trans Finset.subset_union_right)))
  rcases hc A ha F hf with da | ia | fa
  · rcases hc B hb F hf with db | ib | fb
    · exact (h (Or.inl (Finset.disjoint_union_left.mpr ⟨da, db⟩))).elim
    · rw [Finset.union_comm]
      exact split B hb A ha ib da
    · exact (nb fb).elim
  · rcases hc B hb F hf with db | ib | fb
    · exact split A ha B hb ia db
    · exact (h (Or.inr (Or.inl (Finset.union_subset ia ib)))).elim
    · exact (nb fb).elim
  · exact (na fa).elim

def TypedCover (L : Finset (Finset α)) (p : Bool × Finset α) : Prop :=
  if p.1 then StarCover L p.2 else DolloCover L p.2

def TypedBounded (U : Finset α) (supports : Finset (Bool × Finset α)) : Prop :=
  ∀ p ∈ supports, p.2 ⊆ U

theorem typed_transfer {C H : Finset (Finset α)} {p : Bool × Finset α}
    (hm : ∀ A ∈ C, A.Nonempty → A ∈ H) (hc : TypedCover C p) : TypedCover H p := by
  unfold TypedCover at *
  by_cases hp : p.1 = true <;> simp only [hp, ↓reduceIte] at hc ⊢
  · exact star_transfer hm hc
  · exact cover_of_nonempty_members hm hc

theorem typed_mono {C H : Finset (Finset α)} {p : Bool × Finset α}
    (hm : C ⊆ H) (hc : TypedCover C p) : TypedCover H p :=
  typed_transfer (fun _ ha _ => hm ha) hc

theorem typed_graft {L : Finset (Finset α)} {p : Bool × Finset α} {F : Finset α} {r : α}
    (hr : r ∈ F) (hc : TypedCover L p) (h : Compatible p.2 F) :
    TypedCover (graft L F r) p := by
  unfold TypedCover at *
  by_cases hp : p.1 = true <;> simp only [hp, ↓reduceIte] at hc ⊢
  · exact star_graft hr hc h
  · exact graft_covers hr hc h

theorem typed_restrict {L : Finset (Finset α)} {p : Bool × Finset α} {U : Finset α}
    (hs : p.2 ⊆ U) (hc : TypedCover L p) :
    TypedCover (L.image (fun A => A ∩ U)) p := by
  unfold TypedCover at *
  by_cases hp : p.1 = true <;> simp only [hp, ↓reduceIte] at hc ⊢
  · exact star_restrict hs hc
  · exact restrict_cover hs hc

def mixedCoversAll (L : Finset (Finset α)) (supports : Finset (Bool × Finset α)) : Prop :=
  ∀ S ∈ supports, TypedCover L S

def mixedFeasible (supports : Finset (Bool × Finset α)) : Prop :=
  ∃ L : Finset (Finset α), IsLaminar L ∧ mixedCoversAll L supports

theorem mixedAdjoin_one {L H : Finset (Finset α)} {supports : Finset (Bool × Finset α)} {F : Finset α}
    (hL : IsLaminar L) (hH : H ⊆ L) (hS : mixedCoversAll L supports) (hne : F.Nonempty)
    (hHF : ∀ A ∈ H, Compatible A F) (hSF : ∀ S ∈ supports, Compatible S.2 F) :
    ∃ K : Finset (Finset α), IsLaminar K ∧ insert F H ⊆ K ∧ mixedCoversAll K supports := by
  obtain ⟨r, hr⟩ := hne
  let K := insert F (graft L F r)
  refine ⟨K, laminar_insert (graft_laminar hL F r) (fun A hA =>
    graft_compatible_new L F r hA), ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (graft_retains hr (hH hA) (hHF A hA))
  · intro S hS'
    exact typed_mono (Finset.subset_insert _ _)
      (typed_graft hr (hS S hS') (hSF S hS'))

theorem mixedAdjoin_compatible_family (H : Finset (Finset α))
    {supports : Finset (Bool × Finset α)} (hH : IsLaminar H) (hne : ∀ F ∈ H, F.Nonempty)
    (hcompat : ∀ S ∈ supports, ∀ F ∈ H, Compatible S.2 F) (hfeas : mixedFeasible supports) :
    ∃ L : Finset (Finset α), IsLaminar L ∧ H ⊆ L ∧ mixedCoversAll L supports := by
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL, hS⟩ := hfeas
    exact ⟨L, hL, Finset.empty_subset _, hS⟩
  | @insert F H hnot ih =>
    have hsub : H ⊆ insert F H := Finset.subset_insert _ _
    obtain ⟨L, hL, hHL, hS⟩ := ih
      (fun A hA B hB => hH A (hsub hA) B (hsub hB))
      (fun A hA => hne A (hsub hA))
      (fun S hS A hA => hcompat S hS A (hsub hA))
    exact mixedAdjoin_one hL hHL hS (hne F (Finset.mem_insert_self _ _))
      (fun A hA => hH A (hsub hA) F (Finset.mem_insert_self _ _))
      (fun S hS => hcompat S hS F (Finset.mem_insert_self _ _))

def mixedClosedFor (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) : Prop :=
  ∀ S ∈ supports, TypedCover H S ∨ ∀ F ∈ H, Compatible S.2 F

/-- The structural door: a consistent closed forced family is safe for every SAT instance. -/
theorem mixedClosed_family_safe {supports : Finset (Bool × Finset α)} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ F ∈ H, F.Nonempty) (hclosed : mixedClosedFor supports H)
    (hfeas : mixedFeasible supports) :
    ∃ L : Finset (Finset α), IsLaminar L ∧ H ⊆ L ∧ mixedCoversAll L supports := by
  classical
  let unresolved := supports.filter (fun S => ¬ TypedCover H S)
  have hunres : mixedFeasible unresolved := by
    obtain ⟨L, hL, hS⟩ := hfeas
    exact ⟨L, hL, fun S hS' => hS S (Finset.mem_filter.mp hS').1⟩
  have hcomp : ∀ S ∈ unresolved, ∀ F ∈ H, Compatible S.2 F := by
    intro S hS
    obtain ⟨hS', hnot⟩ := Finset.mem_filter.mp hS
    exact (hclosed S hS').resolve_left hnot
  obtain ⟨L, hL, hHL, hS⟩ := mixedAdjoin_compatible_family H hH hne hcomp hunres
  refine ⟨L, hL, hHL, ?_⟩
  intro S hS'
  by_cases hcov : TypedCover H S
  · exact typed_mono hHL hcov
  · exact hS S (Finset.mem_filter.mpr ⟨hS', hcov⟩)

theorem mixedBinary_closed_extension {U : Finset α} {supports : Finset (Bool × Finset α)} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hs : HasSingletons U H) (hSU : TypedBounded U supports)
    (hclosed : mixedClosedFor supports H) (hfeas : mixedFeasible supports) :
    ∃ C : Finset (Finset α), IsLaminar C ∧ H ⊆ C ∧ Bounded U C ∧
      Binary C ∧ mixedCoversAll C supports := by
  obtain ⟨L, hL, hHL, hcov⟩ := mixedClosed_family_safe hH hne hclosed hfeas
  let K := L.image (fun A => A ∩ U)
  have hK : IsLaminar K := restrict_laminar hL U
  have hKU : Bounded U K := by
    intro A hA
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.inter_subset_right
  have hHK : H ⊆ K := by
    intro A hA
    exact Finset.inter_eq_left.mpr (hHU A hA) ▸
      Finset.mem_image_of_mem (fun B => B ∩ U) (hHL hA)
  obtain ⟨C, hKC, hC, hCU, hbin⟩ := exists_binary_refinement U K hK hKU
    (fun x hx => hHK (hs x hx))
  refine ⟨C, ?_, hHK.trans hKC, hCU, hbin, ?_⟩
  · exact hC
  · intro S hS
    exact typed_mono hKC (typed_restrict (hSU S hS) (hcov S hS))

theorem mixedExists_new_nonempty {C H : Finset (Finset α)} {supports : Finset (Bool × Finset α)}
    (hcov : mixedCoversAll C supports) (hnot : ¬ mixedCoversAll H supports) :
    ∃ B ∈ C, B.Nonempty ∧ B ∉ H := by
  by_contra h
  push Not at h
  exact hnot (fun S hS => typed_transfer h (hcov S hS))

theorem mixedNot_closed_pair {supports : Finset (Bool × Finset α)} {H : Finset (Finset α)} (h : ¬ mixedClosedFor supports H) :
    ∃ p ∈ supports ×ˢ H, ¬ Compatible p.1.2 p.2 ∧ ¬ TypedCover H p.1 := by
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
    exact hc (hn (S, F) (Finset.mem_product.mpr ⟨hS, hF⟩) hnc)

noncomputable def mixedBadPair (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) (h : ¬ mixedClosedFor supports H) :
    (Bool × Finset α) × Finset α := Classical.choose (mixedNot_closed_pair h)

theorem mixedBadPair_spec (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) (h : ¬ mixedClosedFor supports H) :
    mixedBadPair supports H h ∈ supports ×ˢ H ∧
      ¬ Compatible (mixedBadPair supports H h).1.2 (mixedBadPair supports H h).2 ∧
      ¬ TypedCover H (mixedBadPair supports H h).1 := Classical.choose_spec (mixedNot_closed_pair h)


def ruleFirst (p : Bool × Finset α) (F : Finset α) : Finset α :=
  if p.1 then p.2 ∩ F else p.2 ∪ F

def ruleSecond (p : Bool × Finset α) (F : Finset α) : Finset α :=
  if p.1 then p.2 \ F else F \ p.2

def mixedForceSet (H : Finset (Finset α)) (p : Bool × Finset α) (F : Finset α) :=
  insert (ruleFirst p F) (insert (ruleSecond p F) H)

theorem mixedForceSet_growth {H : Finset (Finset α)} {p : Bool × Finset α} {F : Finset α}
    (hnot : ¬ TypedCover H p) : H.card < (mixedForceSet H p F).card := by
  have hsub : H ⊆ mixedForceSet H p F :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hi : ruleFirst p F ∈ H := heq.symm ▸ Finset.mem_insert_self _ _
  have hd : ruleSecond p F ∈ H := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  apply hnot
  by_cases hp : p.1 = true <;>
    simp only [TypedCover, ruleFirst, ruleSecond, hp, ↓reduceIte] at hi hd ⊢
  · right; right
    refine ⟨_, hi, _, hd, Finset.disjoint_left.mpr ?_, ?_⟩
    · exact fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
    · ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
  · right; right
    refine ⟨_, hi, _, hd, Finset.sdiff_subset.trans Finset.subset_union_right, ?_⟩
    change p.2 = (p.2 ∪ F) \ (F \ p.2)
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

theorem forced_subset {C H : Finset (Finset α)} {p : Bool × Finset α} {F : Finset α}
    (hC : IsLaminar C) (hHC : H ⊆ C) (hc : TypedCover C p)
    (hF : F ∈ H) (hcross : ¬ Compatible p.2 F) : mixedForceSet H p F ⊆ C := by
  have ht : ruleFirst p F ∈ C ∧ ruleSecond p F ∈ C := by
    by_cases hp : p.1 = true <;>
      simp only [TypedCover, ruleFirst, ruleSecond, hp, ↓reduceIte] at hc ⊢
    · exact star_forces hC (hHC hF) hc hcross
    · exact crossed_support_forces hC (hHC hF) hc hcross
  exact Finset.insert_subset ht.1 (Finset.insert_subset ht.2 hHC)

theorem forced_valid {H : Finset (Finset α)} {p : Bool × Finset α} {F U : Finset α}
    (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) (hs : p.2 ⊆ U)
    (hf : F ⊆ U) (hcross : ¬ Compatible p.2 F) :
    (∀ A ∈ mixedForceSet H p F, A.Nonempty) ∧ Bounded U (mixedForceSet H p F) := by
  have ho := overlap_of_not_compatible hcross
  have ht : (ruleFirst p F).Nonempty ∧ ruleFirst p F ⊆ U ∧
      (ruleSecond p F).Nonempty ∧ ruleSecond p F ⊆ U := by
    by_cases hp : p.1 = true <;> simp only [ruleFirst, ruleSecond, hp, ↓reduceIte]
    · exact ⟨ho.1, Finset.inter_subset_left.trans hs, ho.2.1, Finset.sdiff_subset.trans hs⟩
    · exact ⟨ho.1.mono (Finset.inter_subset_left.trans Finset.subset_union_left),
        Finset.union_subset hs hf, ho.2.2, Finset.sdiff_subset.trans hf⟩
  constructor
  · intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ht.1
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ht.2.2.1
    exact hne A ha
  · intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ht.2.1
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ht.2.2.2
    exact hHU A ha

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

def mixedClosureResult (U : Finset α) (supports : Finset (Bool × Finset α)) (H K : Finset (Finset α)) : Prop :=
  H ⊆ K ∧ IsLaminar K ∧ (∀ A ∈ K, A.Nonempty) ∧ Bounded U K ∧ mixedClosedFor supports K

def mixedModel (supports : Finset (Bool × Finset α)) (H C : Finset (Finset α)) : Prop :=
  IsLaminar C ∧ H ⊆ C ∧ mixedCoversAll C supports

theorem mixedSaturate_spec (U : Finset α) (supports : Finset (Bool × Finset α))
    (hSU : TypedBounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hbudget : U.card * (U.card + 1) < H.card + fuel) :
    match mixedSaturate supports fuel H with
    | none => ∀ C, ¬ mixedModel supports H C
    | some K => mixedClosureResult U supports H K := by
  classical
  induction fuel generalizing H with
  | zero =>
    intro C hm
    have hH : IsLaminar H := fun A hA B hB => hm.1 A (hm.2.1 hA) B (hm.2.1 hB)
    have := laminar_card_bound hH hne hHU
    omega
  | succ fuel ih =>
    by_cases hlam : IsLaminar H
    · by_cases hclosed : mixedClosedFor supports H
      · simp only [mixedSaturate, hlam, hclosed, ↓reduceIte]
        exact ⟨Finset.Subset.refl _, hlam, hne, hHU, hclosed⟩
      · let p := mixedBadPair supports H hclosed
        have hp := mixedBadPair_spec supports H hclosed
        have hS : p.1 ∈ supports := (Finset.mem_product.mp hp.1).1
        have hF : p.2 ∈ H := (Finset.mem_product.mp hp.1).2
        have hcross : ¬ Compatible p.1.2 p.2 := hp.2.1
        have hgrowth : H.card < (mixedForceSet H p.1 p.2).card := mixedForceSet_growth hp.2.2
        obtain ⟨hnewne, hnewU⟩ := forced_valid (p := p.1) hne hHU (hSU p.1 hS)
          (hHU p.2 hF) hcross
        have hb : U.card * (U.card + 1) < (mixedForceSet H p.1 p.2).card + fuel := by omega
        have step := ih (mixedForceSet H p.1 p.2) hnewne hnewU hb
        have hsub : H ⊆ mixedForceSet H p.1 p.2 :=
          (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
        simp only [mixedSaturate, hlam, hclosed, ↓reduceIte]
        change match mixedSaturate supports fuel (mixedForceSet H p.1 p.2) with
          | none => ∀ C, ¬ mixedModel supports H C
          | some K => mixedClosureResult U supports H K
        cases heq : mixedSaturate supports fuel (mixedForceSet H p.1 p.2) with
        | none =>
          rw [heq] at step
          intro C hm
          exact step C ⟨hm.1, forced_subset hm.1 hm.2.1 (hm.2.2 p.1 hS) hF hcross, hm.2.2⟩
        | some K =>
          rw [heq] at step
          exact ⟨hsub.trans step.1, step.2⟩
    · simp only [mixedSaturate, hlam, ↓reduceIte]
      intro C hm
      exact hlam (fun A hA B hB => hm.1 A (hm.2.1 hA) B (hm.2.1 hB))

structure mixedState (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) : Prop where
  laminar : IsLaminar H
  nonempty : ∀ A ∈ H, A.Nonempty
  bounded : Bounded U H
  singletons : HasSingletons U H
  closed : mixedClosedFor supports H

noncomputable def mixedTryPair (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α))
    (p : Finset α × Finset α) : Option (Finset (Finset α)) :=
  mixedSaturate supports (U.card * (U.card + 1) + 1) (insert (p.1 ∪ p.2) H)

noncomputable def mixedChoices (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact (candidatePairs H).biUnion (fun p => match mixedTryPair U supports H p with
    | none => ∅ | some K => {K})

theorem mixedMem_choices {U : Finset α} {supports : Finset (Bool × Finset α)} {H K : Finset (Finset α)} :
    K ∈ mixedChoices U supports H ↔ ∃ p ∈ candidatePairs H, mixedTryPair U supports H p = some K := by
  classical
  simp only [mixedChoices, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hk⟩
    cases heq : mixedTryPair U supports H p with
    | none => simp [heq] at hk
    | some L =>
      have hkl : K = L := by simpa only [heq, Finset.mem_singleton] using hk
      exact ⟨p, hp, hkl ▸ heq⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨p, hp, by simp only [heq, Finset.mem_singleton]⟩

theorem mixedTryPair_spec {U : Finset α} {supports : Finset (Bool × Finset α)} {H : Finset (Finset α)}
    (hstate : mixedState U supports H) (hSU : TypedBounded U supports)
    {p : Finset α × Finset α} (hp : p ∈ candidatePairs H) :
    match mixedTryPair U supports H p with
    | none => ∀ C, ¬ mixedModel supports (insert (p.1 ∪ p.2) H) C
    | some K => mixedClosureResult U supports (insert (p.1 ∪ p.2) H) K := by
  classical
  obtain ⟨hprod, _, hane, hbne, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  apply mixedSaturate_spec U supports hSU
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact hane.mono Finset.subset_union_left
    · exact hstate.nonempty A hAH
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hAH
    · exact Finset.union_subset (hstate.bounded p.1 ha) (hstate.bounded p.2 hb)
    · exact hstate.bounded A hAH
  · omega

theorem mixedChoices_spec {U : Finset α} {supports : Finset (Bool × Finset α)} {H K : Finset (Finset α)}
    (hstate : mixedState U supports H) (hSU : TypedBounded U supports) (hk : K ∈ mixedChoices U supports H) :
    mixedState U supports K ∧ H ⊆ K ∧ H.card < K.card := by
  classical
  obtain ⟨p, hp, heq⟩ := mixedMem_choices.mp hk
  have hs := mixedTryPair_spec hstate hSU hp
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

theorem mixedChoices_nonempty_of_feasible {U : Finset α} {supports : Finset (Bool × Finset α)} {H : Finset (Finset α)}
    (hstate : mixedState U supports H) (hSU : TypedBounded U supports)
    (hfeas : mixedFeasible supports) (hnot : ¬ mixedCoversAll H supports) :
    (mixedChoices U supports H).Nonempty := by
  classical
  obtain ⟨C, hC, hHC, hCU, hbin, hcov⟩ := mixedBinary_closed_extension hstate.laminar
    hstate.nonempty hstate.bounded hstate.singletons hSU hstate.closed hfeas
  obtain ⟨A, hA, B, hB, hd, ha, hb, hAB, hnew⟩ := minimal_new_merge hCU hbin
    hstate.singletons (mixedExists_new_nonempty hcov hnot)
  have hp : (A, B) ∈ candidatePairs H := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hd, ha, hb, hnew⟩
  have hs := mixedTryPair_spec hstate hSU hp
  cases heq : mixedTryPair U supports H (A, B) with
  | none =>
    rw [heq] at hs
    exact False.elim (hs C ⟨hC, Finset.insert_subset hAB hHC, hcov⟩)
  | some K =>
    exact ⟨K, mixedMem_choices.mpr ⟨(A, B), hp, heq⟩⟩

noncomputable def mixedNextChoice (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α))
    (h : (mixedChoices U supports H).Nonempty) : Finset (Finset α) := h.choose

theorem mixedNextChoice_mem (U : Finset α) (supports : Finset (Bool × Finset α)) (H : Finset (Finset α))
    (h : (mixedChoices U supports H).Nonempty) : mixedNextChoice U supports H h ∈ mixedChoices U supports H :=
  h.choose_spec

noncomputable def mixedDecideFrom (U : Finset α) (supports : Finset (Bool × Finset α)) :
    ℕ → Finset (Finset α) → Bool
  | 0, _ => false
  | fuel + 1, H => by
    classical
    exact if mixedCoversAll H supports then true
      else if h : (mixedChoices U supports H).Nonempty then
        mixedDecideFrom U supports fuel (mixedNextChoice U supports H h)
      else false

theorem mixedDecideFrom_correct (U : Finset α) (supports : Finset (Bool × Finset α))
    (hSU : TypedBounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hstate : mixedState U supports H) (hbudget : U.card * (U.card + 1) < H.card + fuel) :
    mixedDecideFrom U supports fuel H = true ↔ mixedFeasible supports := by
  classical
  induction fuel generalizing H with
  | zero =>
    have := laminar_card_bound hstate.laminar hstate.nonempty hstate.bounded
    omega
  | succ fuel ih =>
    by_cases hcov : mixedCoversAll H supports
    · simp only [mixedDecideFrom, hcov, ↓reduceIte, true_iff]
      exact ⟨H, hstate.laminar, hcov⟩
    · by_cases hn : (mixedChoices U supports H).Nonempty
      · let K := mixedNextChoice U supports H hn
        have hk := mixedChoices_spec hstate hSU (mixedNextChoice_mem U supports H hn)
        have hb : U.card * (U.card + 1) < K.card + fuel := by
          have hg : H.card < K.card := hk.2.2
          omega
        rw [mixedDecideFrom, ite_eq_right hcov, dite_eq_left hn]
        exact ih K hk.1 hb
      · have hnot : ¬ mixedFeasible supports := fun hf => hn (mixedChoices_nonempty_of_feasible hstate hSU hf hcov)
        simpa only [mixedDecideFrom, ite_eq_right hcov, dite_eq_right hn, Bool.false_eq_true, false_iff] using hnot

/-- A gain prescribes the support, a loss prescribes its complement.
Empty prescribed sets require no clade. -/
def seedFamily (U : Finset α) (P R : Finset (Finset α)) : Finset (Finset α) :=
  (P ∪ R.image (fun A => U \ A)).erase ∅

def tagged (D S : Finset (Finset α)) : Finset (Bool × Finset α) :=
  D.image (fun A => (false, A)) ∪ S.image (fun A => (true, A))

theorem tags_iff {L D S : Finset (Finset α)} :
    mixedCoversAll L (tagged D S) ↔ CoversAll L D ∧ (∀ A ∈ S, StarCover L A) := by
  constructor
  · intro hc
    exact ⟨fun A ha => hc (false, A) (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun B => (false, B)) ha)),
      fun A ha => hc (true, A) (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun B => (true, B)) ha))⟩
  · rintro ⟨hd, hs⟩ p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp h
      exact hd A ha
    · obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp h
      exact hs A ha

/-- Close all initial constraints before beginning any greedy merge. -/
noncomputable def recognize (U : Finset α) (P R D S : Finset (Finset α)) : Bool :=
  let fuel := U.card * (U.card + 1) + 1
  match mixedSaturate (tagged D S) fuel (initial U ∪ seedFamily U P R) with
  | none => false
  | some K => mixedDecideFrom U (tagged D S) fuel K

/-- Mixed complete-data recognition, including arbitrary prescribed clades. -/
theorem mixed_decision (U : Finset α) (P R D S : Finset (Finset α))
    (hp : Bounded U P) (_hr : Bounded U R) (hd : Bounded U D) (hs : Bounded U S) :
    recognize U P R D S = true ↔
      ∃ L, Realizes U D L ∧ seedFamily U P R ⊆ L ∧ (∀ A ∈ S, StarCover L A) := by
  let H := initial U ∪ seedFamily U P R
  let T := tagged D S
  let fuel := U.card * (U.card + 1) + 1
  have ht : TypedBounded U T := by
    intro p h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp h
      exact hd A ha
    · obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp h
      exact hs A ha
  have hi := initial_state U D hd
  have hn : ∀ A ∈ H, A.Nonempty := by
    intro A ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hi.nonempty A h
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1
  have hu : Bounded U H := by
    intro A ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hi.bounded A h
    rcases Finset.mem_union.mp (Finset.mem_erase.mp h).2 with h | h
    · exact hp A h
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.sdiff_subset
  have hsat := mixedSaturate_spec U T ht fuel H hn hu (by unfold fuel; omega)
  simp only [recognize, ← show T = tagged D S from rfl,
    ← show H = initial U ∪ seedFamily U P R from rfl,
    ← show fuel = U.card * (U.card + 1) + 1 from rfl]
  cases he : mixedSaturate T fuel H with
  | none =>
    rw [he] at hsat
    change false = true ↔ _
    refine ⟨by simp, ?_⟩
    rintro ⟨L, hl, hk, hc⟩
    exfalso
    refine hsat L ⟨hl.1, ?_, tags_iff.mpr ⟨hl.2.2.2.2, hc⟩⟩
    intro A ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨hne, heq | ⟨x, hx, rfl⟩⟩ := initial_mem h
      · subst A
        exact hl.2.2.2.1 hne
      · exact hl.2.2.1 x hx
    exact hk h
  | some K =>
    rw [he] at hsat
    change mixedDecideFrom U T fuel K = true ↔ _
    have hk : mixedState U T K :=
      ⟨hsat.2.1, hsat.2.2.1, hsat.2.2.2.1,
       fun x hx => hsat.1 (Finset.mem_union_left _ (hi.singletons x hx)), hsat.2.2.2.2⟩
    rw [mixedDecideFrom_correct U T ht fuel K hk (by unfold fuel; omega)]
    constructor
    · intro hf
      obtain ⟨C, hc, hkc, hcu, _, hcov⟩ := mixedBinary_closed_extension hk.laminar
        hk.nonempty hk.bounded hk.singletons ht hk.closed hf
      have hsub : K ⊆ C.erase ∅ := fun {A} ha =>
        Finset.mem_erase.mpr ⟨(hk.nonempty A ha).ne_empty, hkc ha⟩
      have hecov : mixedCoversAll (C.erase ∅) (tagged D S) := fun p h =>
        typed_transfer (fun _ ha hn => Finset.mem_erase.mpr ⟨hn.ne_empty, ha⟩) (hcov p h)
      obtain ⟨hdc, hsc⟩ := tags_iff.mp hecov
      refine ⟨C.erase ∅, ⟨?_, ?_, fun x hx => hsub (hk.singletons x hx), ?_, hdc⟩,
        fun {_} ha => hsub (hsat.1 (Finset.mem_union_right _ ha)), hsc⟩
      · intro A ha B hb
        exact hc A (Finset.mem_erase.mp ha).2 B (Finset.mem_erase.mp hb).2
      · intro A ha
        exact ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ha).1,
          hcu A (Finset.mem_erase.mp ha).2⟩
      · intro hU
        exact hsub (hsat.1 (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hU.ne_empty, Finset.mem_insert_self _ _⟩)))
    · rintro ⟨L, hl, _, hc⟩
      exact ⟨L, hl.1, tags_iff.mpr ⟨hl.2.2.2.2, hc⟩⟩

end Dollo1.Mixed
