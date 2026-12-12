module

public import Dollo1.Forcing
public import Dollo1.LaminarBound

/-! Bounded forced closure. Choice selects a finite bad pair; every such choice is sound. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

theorem not_closed_pair {supports H : Finset (Finset α)} (h : ¬ ClosedFor supports H) :
    ∃ p ∈ supports ×ˢ H, ¬ Compatible p.1 p.2 ∧ ¬ DolloCover H p.1 := by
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
    exact hc (hn (S, F) (Finset.mem_product.mpr ⟨hS, hF⟩) hnc)

noncomputable def badPair (supports H : Finset (Finset α)) (h : ¬ ClosedFor supports H) :
    Finset α × Finset α := Classical.choose (not_closed_pair h)

theorem badPair_spec (supports H : Finset (Finset α)) (h : ¬ ClosedFor supports H) :
    badPair supports H h ∈ supports ×ˢ H ∧
      ¬ Compatible (badPair supports H h).1 (badPair supports H h).2 ∧
      ¬ DolloCover H (badPair supports H h).1 := Classical.choose_spec (not_closed_pair h)

theorem forceSet_growth {H : Finset (Finset α)} {S F : Finset α}
    (hnot : ¬ DolloCover H S) : H.card < (forceSet H S F).card := by
  have hsub : H ⊆ forceSet H S F :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hi : S ∪ F ∈ H := heq.symm ▸ Finset.mem_insert_self _ _
  have hd : F \ S ∈ H := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  apply hnot
  right; right
  refine ⟨S ∪ F, hi, F \ S, hd, Finset.sdiff_subset.trans Finset.subset_union_right, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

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

def ClosureResult (U : Finset α) (supports H K : Finset (Finset α)) : Prop :=
  H ⊆ K ∧ IsLaminar K ∧ (∀ A ∈ K, A.Nonempty) ∧ Bounded U K ∧ ClosedFor supports K

def Model (supports H C : Finset (Finset α)) : Prop :=
  IsLaminar C ∧ H ⊆ C ∧ CoversAll C supports

theorem saturate_spec (U : Finset α) (supports : Finset (Finset α))
    (hSU : Bounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hbudget : U.card * (U.card + 1) < H.card + fuel) :
    match saturate supports fuel H with
    | none => ∀ C, ¬ Model supports H C
    | some K => ClosureResult U supports H K := by
  classical
  induction fuel generalizing H with
  | zero =>
    intro C hm
    have hH : IsLaminar H := fun A hA B hB => hm.1 A (hm.2.1 hA) B (hm.2.1 hB)
    have := laminar_card_bound hH hne hHU
    omega
  | succ fuel ih =>
    by_cases hlam : IsLaminar H
    · by_cases hclosed : ClosedFor supports H
      · simp only [saturate, hlam, hclosed, ↓reduceIte]
        exact ⟨Finset.Subset.refl _, hlam, hne, hHU, hclosed⟩
      · let p := badPair supports H hclosed
        have hp := badPair_spec supports H hclosed
        have hS : p.1 ∈ supports := (Finset.mem_product.mp hp.1).1
        have hF : p.2 ∈ H := (Finset.mem_product.mp hp.1).2
        have hcross : ¬ Compatible p.1 p.2 := hp.2.1
        have hgrowth : H.card < (forceSet H p.1 p.2).card := forceSet_growth hp.2.2
        have hnewne := forceSet_nonempty hne hcross
        have hnewU : Bounded U (forceSet H p.1 p.2) := by
          intro A hA
          rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact Finset.union_subset (hSU p.1 hS) (hHU p.2 hF)
          rcases Finset.mem_insert.mp hA' with rfl | hAH
          · exact Finset.sdiff_subset.trans (hHU p.2 hF)
          · exact hHU A hAH
        have hb : U.card * (U.card + 1) < (forceSet H p.1 p.2).card + fuel := by omega
        have step := ih (forceSet H p.1 p.2) hnewne hnewU hb
        have hsub : H ⊆ forceSet H p.1 p.2 :=
          (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
        simp only [saturate, hlam, hclosed, ↓reduceIte]
        change match saturate supports fuel (forceSet H p.1 p.2) with
          | none => ∀ C, ¬ Model supports H C
          | some K => ClosureResult U supports H K
        cases heq : saturate supports fuel (forceSet H p.1 p.2) with
        | none =>
          rw [heq] at step
          intro C hm
          exact step C ⟨hm.1, forceSet_subset_model hm.1 hm.2.1 hm.2.2 hS hF hcross, hm.2.2⟩
        | some K =>
          rw [heq] at step
          exact ⟨hsub.trans step.1, step.2⟩
    · simp only [saturate, hlam, ↓reduceIte]
      intro C hm
      exact hlam (fun A hA B hB => hm.1 A (hm.2.1 hA) B (hm.2.1 hB))

end Dollo1
