module

public import Dollo1.Forcing
public import Dollo1.BinaryExtension

/-! A pairwise criterion for simultaneous clade constraints. -/

@[expose] public section

set_option autoImplicit false

namespace Dollo1

variable {α : Type} [DecidableEq α]

/-- A separate solution for each pair of requested clades suffices. Diagonal
pairs impose individual realizability even for a singleton request. -/
theorem pairwise_extension_iff {U : Finset α} {supports H : Finset (Finset α)}
    (hSU : Bounded U supports) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H)
    (hf : Feasible supports) :
    (∃ L, IsLaminar L ∧ H ⊆ L ∧ CoversAll L supports) ↔
      ∀ F ∈ H, ∀ G ∈ H, ∃ L, IsLaminar L ∧ F ∈ L ∧ G ∈ L ∧ CoversAll L supports := by
  classical
  constructor
  · rintro ⟨L, hl, hsub, hc⟩ F hF G hG
    exact ⟨L, hl, hsub hF, hsub hG, hc⟩
  intro hp
  -- Collect the consequences of individual seeds, without choosing a joint solution.
  let forced := fun (F A : Finset α) =>
    ∀ L, IsLaminar L → F ∈ L → CoversAll L supports → A ∈ L
  let K := U.powerset.filter fun A => A.Nonempty ∧ ∃ F ∈ H, forced F A
  have hHK : H ⊆ K := by
    intro A ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hHU A ha), hne A ha,
      A, ha, fun _ _ h _ => h⟩
  have hK : IsLaminar K := by
    intro A ha B hb
    obtain ⟨_, _, F, hF, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, _, G, hG, hgb⟩ := Finset.mem_filter.mp hb
    obtain ⟨L, hl, hfl, hgl, hc⟩ := hp F hF G hG
    exact hl A (hfa L hl hfl hc) B (hgb L hl hgl hc)
  have hcl : ClosedFor supports K := by
    intro S hs
    by_cases hc : DolloCover K S
    · exact Or.inl hc
    right
    intro A ha
    by_contra hx
    obtain ⟨hu, hna, F, hF, hfa⟩ := Finset.mem_filter.mp ha
    have hau := Finset.mem_powerset.mp hu
    have hforce : ∀ L, IsLaminar L → F ∈ L → CoversAll L supports →
        S ∪ A ∈ L ∧ A \ S ∈ L := fun L hl hfl hcov =>
      crossed_support_forces hl (hfa L hl hfl hcov) (hcov S hs) hx
    have hg : S ∪ A ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (hSU S hs) hau),
        hna.mono Finset.subset_union_right, F, hF, fun L hl hfl hcov => (hforce L hl hfl hcov).1⟩
    have hd : A \ S ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hau),
        (overlap_of_not_compatible hx).2.2, F, hF, fun L hl hfl hcov => (hforce L hl hfl hcov).2⟩
    apply hc
    refine Or.inr (Or.inr ⟨_, hg, _, hd, Finset.sdiff_subset.trans Finset.subset_union_right, ?_⟩)
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  obtain ⟨L, hl, hsub, hc⟩ := closed_family_safe hK
    (fun _ ha => (Finset.mem_filter.mp ha).2.1) hcl hf
  exact ⟨L, hl, hHK.trans hsub, hc⟩

end Dollo1
