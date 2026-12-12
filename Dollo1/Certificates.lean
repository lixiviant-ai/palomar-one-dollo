module

public import Dollo1.Cached
public import Dollo1.Seeds

/-! A negative certificate can be replayed without trusting any search decisions. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

def ConflictTrace (supports : Finset (Finset α)) :
    Finset (Finset α) → List (Finset α × Finset α) → Prop
  | H, [] => ¬ IsLaminar H
  | H, (S,F) :: xs => S ∈ supports ∧ F ∈ H ∧ ¬ Compatible S F ∧
      ConflictTrace supports (forceSet H S F) xs

def ShortConflict (U : Finset α) (supports H : Finset (Finset α)) : Prop :=
  ∃ xs, ConflictTrace supports H xs ∧ xs.length ≤ 2 * U.card

def Refutation (U : Finset α) (supports seeds : Finset (Finset α)) : Prop :=
  ShortConflict U supports seeds ∨
    ∃ H, State U supports H ∧ seeds ⊆ H ∧ ¬ CoversAll H supports ∧
      ∀ p ∈ livePairs H ∅, ShortConflict U supports (insert (p.1 ∪ p.2) H)

theorem ShortConflict.excludes {U : Finset α} {supports H C : Finset (Finset α)}
    (hc : ShortConflict U supports H) (hm : Model supports H C) : False := by
  obtain ⟨xs, ht, hlen⟩ := hc
  induction xs generalizing H with
  | nil =>
    rw [ConflictTrace] at ht
    exact ht (fun A ha B hb => hm.1 A (hm.2.1 ha) B (hm.2.1 hb))
  | cons p xs ih =>
    obtain ⟨S,F⟩ := p
    rw [ConflictTrace] at ht
    obtain ⟨hs,hf,hx,ht⟩ := ht
    exact ih ⟨hm.1, forceSet_subset_model hm.1 hm.2.1 hm.2.2 hs hf hx, hm.2.2⟩ ht (by simp only [List.length_cons] at hlen; omega)

theorem failed_trace {U : Finset α} {supports : Finset (Finset α)}
    (hSU : Bounded U supports) (fuel : ℕ) (H : Finset (Finset α))
    (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hb : U.card * (U.card + 1) < H.card + fuel)
    (he : saturate supports fuel H = none) :
    ∃ xs, ConflictTrace supports H xs ∧ xs.length ≤ 2 * U.card - H.card := by
  classical
  induction fuel generalizing H with
  | zero =>
    refine ⟨[], ?_, Nat.zero_le _⟩
    rw [ConflictTrace]
    intro hl
    have := laminar_card_bound hl hne hHU
    omega
  | succ fuel ih =>
    by_cases hl : IsLaminar H
    · by_cases hc : ClosedFor supports H
      · simp [saturate, hl, hc] at he
      let p := badPair supports H hc
      have hp := badPair_spec supports H hc
      have hs : p.1 ∈ supports := (Finset.mem_product.mp hp.1).1
      have hf : p.2 ∈ H := (Finset.mem_product.mp hp.1).2
      have hx : ¬ Compatible p.1 p.2 := hp.2.1
      have hg : H.card < (forceSet H p.1 p.2).card := forceSet_growth hp.2.2
      have hu : Bounded U (forceSet H p.1 p.2) := by
        intro A ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.union_subset (hSU _ hs) (hHU _ hf)
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.sdiff_subset.trans (hHU _ hf)
        exact hHU _ ha
      rw [saturate, ite_eq_left hl, dite_eq_right hc] at he
      obtain ⟨xs, ht, hn⟩ := ih _ (forceSet_nonempty hne hx) hu (by omega) he
      refine ⟨(p.1,p.2)::xs, ?_, ?_⟩
      · rw [ConflictTrace]
        exact ⟨hs,hf,hx,ht⟩
      · have := laminar_card_sharp hl hne hHU
        have := Finset.card_pos.mpr (show H.Nonempty from ⟨_,hf⟩)
        rw [List.length_cons]
        omega
    · exact ⟨[], by rwa [ConflictTrace], Nat.zero_le _⟩

theorem failed_short {U : Finset α} {supports H : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (he : saturate supports (U.card * (U.card + 1) + 1) H = none) :
    ShortConflict U supports H := by
  obtain ⟨xs, ht, hn⟩ := failed_trace hSU _ H hne hHU (by omega) he
  exact ⟨xs, ht, hn.trans (Nat.sub_le _ _)⟩

theorem terminal_refutation {U : Finset α} {supports seeds : Finset (Finset α)}
    (hSU : Bounded U supports) (hn : ¬ Feasible supports)
    (fuel : ℕ) (H : Finset (Finset α)) (st : State U supports H)
    (hsub : seeds ⊆ H) (hb : U.card * (U.card + 1) < H.card + fuel) :
    Refutation U supports seeds := by
  classical
  induction fuel generalizing H with
  | zero =>
    have := laminar_card_bound st.laminar st.nonempty st.bounded
    omega
  | succ fuel ih =>
    by_cases h : (choices U supports H).Nonempty
    · obtain ⟨K,hk⟩ := h
      obtain ⟨sk,hs,hg⟩ := choices_spec st hSU hk
      exact ih K sk (hsub.trans hs) (by omega)
    refine Or.inr ⟨H,st,hsub,fun hc => hn ⟨H,st.laminar,hc⟩,?_⟩
    intro p hp
    have hpair : p ∈ candidatePairs H := (Finset.mem_filter.mp hp).1
    obtain ⟨hab,_,ha,_,_⟩ := Finset.mem_filter.mp hpair
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hab
    cases he : tryPair U supports H p with
    | some K => exact False.elim (h ⟨K, mem_choices.mpr ⟨p,hpair,he⟩⟩)
    | none =>
      refine failed_short hSU ?_ ?_ he
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ha.mono Finset.subset_union_left
        exact st.nonempty _ hA
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Finset.union_subset (st.bounded _ ha') (st.bounded _ hb')
        exact st.bounded _ hA

theorem refutation_iff {U : Finset α} {supports seeds : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ seeds, A.Nonempty)
    (hU : Bounded U seeds) (hsg : HasSingletons U seeds) :
    Refutation U supports seeds ↔ ¬ ∃ C, Model supports seeds C := by
  classical
  constructor
  · rintro (hc | ⟨H,st,_,hn,ht⟩) ⟨L,hm⟩
    · exact hc.excludes hm
    obtain ⟨C, hC, hHC, hCU, hbin, hcov⟩ := binary_closed_extension st.laminar
      st.nonempty st.bounded st.singletons hSU st.closed ⟨L,hm.1,hm.2.2⟩
    obtain ⟨A, hA, B, hB, hd, ha, hb, hAB, hnew⟩ := minimal_new_merge hCU hbin
      st.singletons (exists_new_nonempty hcov hn)
    have hp : (A, B) ∈ candidatePairs H := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hd, ha, hb, hnew⟩
    have hq : (A,B) ∈ livePairs H ∅ := Finset.mem_filter.mpr
      ⟨hp, by simp, merge_parts_are_siblings hC hHC hA hB hAB hd ha hb⟩
    exact (ht _ hq).excludes (C := C) ⟨hC, Finset.insert_subset hAB hHC, hcov⟩
  · intro hn
    cases he : saturate supports (U.card * (U.card + 1) + 1) seeds with
    | none => exact Or.inl (failed_short hSU hne hU he)
    | some K =>
      have hs := saturate_spec U supports hSU (U.card * (U.card + 1) + 1) seeds hne hU (by omega)
      rw [he] at hs
      obtain ⟨hs,hl,hk,hu,hc⟩ := hs
      have hf : ¬ Feasible supports := fun h =>
        hn ((seed_extension_iff hSU hne hU).mpr ⟨h,K,he⟩)
      exact terminal_refutation hSU hf (U.card * (U.card + 1) + 1) K
        ⟨hl,hk,hu,fun x hx => hs (hsg x hx),hc⟩ hs (by omega)

end Dollo1
