"""Extract the finite model from the library and write the statement of record."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
RESULTS = {
    "crossed_support_forces": ("Lemma 3", "If a laminar family contains F and covers S, and S and F are incompatible, it contains both their union and the difference F minus S.", "hC hF hS hcross"),
    "closed_family_safe": ("Theorem 6", "If some laminar cover exists, every closed laminar family H of nonempty sets is contained in some laminar cover. The cover can depend on H.", "hH hne hclosed hfeas"),
    "seed_extension_iff": ("Corollary 6a", "For supports in U and any family H of nonempty subsets of U, some laminar cover contains H exactly when the unrestricted instance is feasible and saturation of H succeeds with the stated fuel. H need not start laminar.", "hSU hne hHU"),
    "pairwise_extension_iff": ("Corollary 6b", "Assume unrestricted feasibility, supports in U and nonempty seeds in U. A single laminar cover contains all seeds if and only if each pair of seeds, allowing repetition, occurs together in some laminar cover that may depend on the pair.", "hSU hne hHU hf"),
    "merge_parts_are_siblings": ("Lemma 7", "Suppose H lies in a laminar family C and A and B are disjoint nonempty members of H with union in C. Every strict superset in H of either part contains the union. A parent need not exist in H.", "hC hHC hA hB hAB hd ha hb"),
    "one_dollo_decision": ("Theorem 8", "For any finite U and finite family of supports contained in U, the bounded Boolean search accepts exactly when a realizing hierarchy exists on U.", "U supports hSU"),
    "matrix_reconstruction": ("Theorem 8", "For every complete Boolean matrix, the bounded greedy search returns either a hierarchy realizing all distinct column supports on the row indices or a failure that implies no such hierarchy exists.", "M"),
    "polynomial_fuel_bound": ("Theorem 10", "For every natural number n of taxa, the fuel supplied separately to each loop is at most (n + 1) squared.", "n"),
    "laminar_card_sharp": ("Theorem 10", "A laminar family of nonempty subsets of U has at most twice the size of U minus one members, with subtraction truncated at zero. No singleton or root assumption is needed.", "hH hne hHU"),
    "candidate_card_bound": ("Theorem 10", "At any closed state on m taxa the number of ordered merge candidates is at most the square of max(0, 2m - 1). This counts one round before sibling filtering.", "hstate"),
    "tree_clades_iff": ("Lemma 2", "For positive row count, a hierarchy realizes the input exactly when it is the full clade family of an explaining tree.", "hm M L"),
    "tree_reconstruction": ("Theorem 8", "With at least one row, uncached reconstruction finds the clades of an explaining tree or rules out all such trees.", "hm M"),
    "cached_recognition": ("Theorem 10", "For supports contained in U, cached search returns a realizing hierarchy or rules out every such hierarchy. With b = max(0, 2|U| − 1) and d distinct supports, it makes at most C(b,2) trials and charges at most C(b,2)(b+1)(b+d) compatibility checks in total.", "U supports hSU"),
    "refutation_iff": ("Proposition 11", "For bounded nonempty seeds including all singletons, a refutation exists exactly when no laminar cover contains the seeds.", "hSU hne hU hsg"),
    "cached_phylogeny": ("Theorems 8 and 10 and Proposition 11", "On a nonempty row set, cached search finds the exact clades of an explaining tree or excludes every tree and guarantees a refutation. The polynomial counts closures and worklist compatibility scans.", "hm M"),
    "mixed_decision": ("Theorem 14", "Bounded mixed search accepts exactly when a single hierarchy obeys all four support rules.", "U P R D S hp _hr hd hs"),
    "loss_avoidance": ("Section 6", "On feasible input a nonempty support can be a clade of a covering family exactly when its singleton seed family saturates successfully.", "hSU hf hs hne"),
    "minimal_conflict": ("Section 6", "One deletion pass on infeasible supports returns an infeasible subfamily with every proper subfamily feasible.", "U supports hSU hn"),
    "crossed_events_unique": ("Lemma 3", "For a crossing, every clade pair representing the support by a difference is exactly the forced gain and loss.", "hC hF hG hD hSeq hcross"),
    "tree_loss_avoidance": ("Section 6", "On a feasible matrix with positive row count, a nonempty column can avoid an actual loss edge exactly when its support saturates successfully.", "hm M j hf hne"),
    "tree_pairwise_avoidance": ("Section 6", "Given feasibility and positive row count, simultaneous avoidance on a group is equivalent to avoidance on every pair, allowing repetitions.", "hm M J hf"),
    "mixed_tree_decision": ("Theorem 14", "For positive row count the mixed decision is equivalent to a single tree with the four prescribed types of edge labelling.", "hm P R D S"),
}

HEADER = """module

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

"""
PREFIX = """namespace Persistent

open Dollo1 Dollo1.Mixed

variable {α : Type} [DecidableEq α]

"""


def source():
    return "\n\n".join(f.read_text(encoding="utf-8") for f in sorted((ROOT / "Dollo1").glob("*.lean")))


def definitions(src):
    # Preserve elaboration order, including auxiliary definitions created by Lean.
    model = (ROOT / "Dollo1" / "Defs.lean").read_text(encoding="utf-8")
    assert model.startswith(HEADER)
    yield model[len(HEADER):model.index("def Overlap")]


def surface(src):
    yield PREFIX
    for name, (ref, account, _) in RESULTS.items():
        if name == "laminar_card_sharp":
            signature = """theorem laminar_card_sharp {U : Finset α} {H : Finset (Finset α)}
    (hH : IsLaminar H) (hne : ∀ A ∈ H, A.Nonempty) (hHU : Bounded U H) :
    H.card ≤ 2 * U.card - 1"""
        elif name == "candidate_card_bound":
            signature = """theorem candidate_card_bound {U : Finset α} {supports H : Finset (Finset α)}
    (hstate : State U supports H) :
    (candidatePairs H).card ≤ (2 * U.card - 1) ^ 2"""
        else:
            signature = re.search(r"^theorem " + name + r"\b.*?(?= :=)", src, re.M | re.S)[0]
        if name == "cached_recognition":
            # State the two outcomes directly with Option.elim. This avoids
            # reusing a module-local pattern matcher in the statement.
            signature = signature[:signature.index("    match (cached")] + (
                "    Option.elim (cached U supports).1 (¬ ∃ L, Realizes U supports L)\n"
                "      (fun L => Realizes U supports L)")
        if name == "mixed_tree_decision":
            signature = signature.replace("(hm :", "{m p r d s : ℕ} (hm :")
        signature = signature.replace("    decide U", "    Dollo1.decide U")
        yield f"/-- **{ref}.** {account} -/\n{signature} := by\n  sorry\n\n"
    yield "end Persistent\n"


if __name__ == "__main__":
    src = source()
    out = HEADER + "".join(definitions(src)) + "end Dollo1\n\n" + "".join(surface(src))
    (ROOT / "Challenge.lean").write_text(out, encoding="utf-8", newline="\n")
