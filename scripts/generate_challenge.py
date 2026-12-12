"""Extract the finite model from the library and write the statement of record."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DOC = {
    "Compatible": "Two clades can coexist when they are disjoint or nested, including equality.",
    "IsLaminar": "Every pair of members is compatible.",
    "DolloCover": "A support is empty, a clade, or a gain clade minus one nested loss clade.",
    "Realizes": "A laminar family of nonempty subsets of U contains all singletons and, for nonempty U, U itself. It covers every column support.",
    "CoversAll": "All supports have Dollo covers in this family.",
    "Feasible": "Some laminar cover exists, without requiring a prescribed universe or singleton leaves.",
    "ClosedFor": "Every support still lacking a cover is compatible with every current clade.",
    "Bounded": "Every member is a subset of the given universe.",
    "HasSingletons": "Every taxon in U has a singleton clade.",
    "forceSet": "Add the gain and loss forced when S crosses F.",
    "badPair": "Choose an uncovered support and a current clade that it crosses. Failure of closure guarantees such a pair.",
    "saturate": "Reject a crossing family or exhausted budget. Otherwise stop at closure or force another pair.",
    "State": "A closed laminar family on U with nonempty members and all singleton clades.",
    "candidatePairs": "Ordered pairs of nonempty disjoint current clades whose union is new.",
    "tryPair": "Insert a tentative union and saturate with a fresh budget.",
    "choices": "The set of successful saturations of candidate pairs.",
    "nextChoice": "Select one successful extension, using finite choice.",
    "initial": "The star hierarchy, empty on an empty universe.",
    "decideFrom": "Check coverage before each merge. Reject on exhaustion or when no extension succeeds.",
    "decide": "Run the Boolean loop from the star with quadratic fuel.",
    "buildFrom": "Keep the accepting hierarchy. Failure or exhaustion returns none.",
    "columns": "Distinct supports of a complete Boolean matrix. Equal rows retain separate indices.",
    "reconstruct": "Run the witness-producing loop on all rows with the same quadratic fuel.",
    "TaxonTree": "Finite rooted ancestor order with linearly ordered paths. Each row has a separate unchanged pendant edge from its tip.",
    "TreeEdge": "Consecutive internal vertices in the ancestor order.",
    "UniqueChanges": "At most one adjacent change in each direction for this labelling.",
    "TreeExplains": "All columns have a common tree, zero root, the prescribed rows and unique changes.",
    "BelowRows": "Row indices below a vertex.",
    "TreeClades": "Descendant row sets of internal vertices and pendant leaves.",
    "Model": "A laminar cover extending the prescribed family.",
    "forcedBy": "All consequences of supports crossing a new clade.",
    "worklist": "Process discovered clades outside the checked family. Charge full compatibility scans even on early failure.",
    "queueTrial": "Start a worklist with one tentative new union.",
    "livePairs": "Sibling candidates with an untried union.",
    "cachedFrom": "Retain all attempted unions. Return a hierarchy if successful, trial count and compatibility charges.",
    "cached": "Begin at the star with an empty cache.",
    "ConflictTrace": "Replay a list of support and clade crossings, ending at a nonlaminar family.",
    "ShortConflict": "A conflicting trace of at most twice the number of taxa.",
    "Refutation": "Either an initial conflict or a closed incomplete state with a short conflict for each sibling candidate.",
    "trimPanel": "Delete each listed support if its removal preserves infeasibility.",
    "columnSupport": "Row indices carrying a specified character.",
    "AvoidsLosses": "One explaining labelling avoids every loss on the requested columns.",
    "StarCover": "A support is empty, a clade or the disjoint union of two clades.",
    "TypedCover": "A true tag permits two gains. A false tag permits a gain followed by a loss.",
    "mixedCoversAll": "Every tagged support obeys its rule.",
    "mixedClosedFor": "Every uncovered tagged support is compatible with each clade.",
    "mixedBadPair": "Select an uncovered support and a crossing clade.",
    "ruleFirst": "The first forced clade depends on the tag.",
    "ruleSecond": "The second forced clade depends on the tag.",
    "mixedForceSet": "Adjoin both consequences of a tagged crossing.",
    "mixedSaturate": "Saturate under the two rules together.",
    "mixedTryPair": "Close a tentative union under the tagged rules.",
    "mixedChoices": "All successful tagged trials.",
    "mixedNextChoice": "Choose one successful trial.",
    "mixedDecideFrom": "Merge until all tagged supports have covers or no move remains.",
    "seedFamily": "Nonempty perfect supports and nonempty complements of root-active supports.",
    "tagged": "Keep the two character types distinct even on equal supports.",
    "recognize": "Saturate the initial constraints, then run the mixed search.",
    "OneWay": "No return to the root state, with at most one or two change targets.",
    "OneWayPanel": "Every column admits the specified one-way labelling.",
    "MixedTreeExplains": "One tree explains all four blocks, with root state one for the loss-only block.",
}
# The last column gives explicit arguments in statement order.
RESULTS = {
    "crossed_support_forces": ("Lemma 3", "If a laminar family contains F and covers S, and S and F are incompatible, it contains both their union and the difference F minus S.", "hC hF hS hcross"),
    "closed_family_safe": ("Theorem 6", "If some laminar cover exists, every closed laminar family H of nonempty sets is contained in some laminar cover. The cover can depend on H.", "hH hne hclosed hfeas"),
    "seed_extension_iff": ("Theorem 6", "For supports in U and any family H of nonempty subsets of U, some laminar cover contains H exactly when the unrestricted instance is feasible and saturation of H succeeds with the stated fuel. H need not start laminar.", "hSU hne hHU"),
    "pairwise_extension_iff": ("Theorem 6", "Assume unrestricted feasibility, supports in U and nonempty seeds in U. A single laminar cover contains all seeds if and only if each pair of seeds, allowing repetition, occurs together in some laminar cover that may depend on the pair.", "hSU hne hHU hf"),
    "merge_parts_are_siblings": ("Lemma 7", "Suppose H lies in a laminar family C and A and B are disjoint nonempty members of H with union in C. Every strict superset in H of either part contains the union. A parent need not exist in H.", "hC hHC hA hB hAB hd ha hb"),
    "one_dollo_decision": ("Theorem 8", "For any finite U and finite family of supports contained in U, the bounded Boolean search accepts exactly when a realizing hierarchy exists on U.", "U supports hSU"),
    "matrix_reconstruction": ("Theorem 8", "For every complete Boolean matrix, the bounded greedy search returns either a hierarchy realizing all distinct column supports on the row indices or a failure that implies no such hierarchy exists.", "M"),
    "polynomial_fuel_bound": ("Theorem 10", "For every natural number n of taxa, the fuel supplied separately to each loop is at most (n + 1) squared.", "n"),
    "laminar_card_sharp": ("Theorem 10", "A laminar family of nonempty subsets of U has at most twice the size of U minus one members, with subtraction truncated at zero. No singleton or root assumption is needed.", "hH hne hHU"),
    "candidate_card_bound": ("Theorem 10", "At any closed state on m taxa the number of ordered merge candidates is at most the square of max(0, 2m - 1). This counts one round before sibling filtering.", "hstate"),
    "tree_clades_iff": ("Lemma 2", "For positive row count, a hierarchy realizes the input exactly when it is the full clade family of an explaining tree.", "hm M L"),
    "tree_reconstruction": ("Theorem 8", "The uncached reconstruction finds the clades of an explaining tree or rules out all such trees.", "hm M"),
    "cached_recognition": ("Theorem 10", "Cached sibling search is correct. With b the clade bound, it tries at most b choose two unions and charges at most (b+1)(b+d) compatibility checks per trial for d distinct supports.", "U supports hSU"),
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
    for name, doc in DOC.items():
        decl = re.search(r"^(?:noncomputable )?(?:def|structure) " + name + r"\b.*?(?=\n\n)", src, re.M | re.S)[0]
        if name == "OneWay":
            yield "variable {m n p r d s : ℕ}\n\n"
        if name == "StarCover":
            yield "namespace Mixed\n\n"
        if name in ("badPair", "mixedBadPair"):
            helper = "not_closed_pair" if name == "badPair" else "mixedNot_closed_pair"
            # Inline the existence proof so the statement depends on no external lemma.
            lemma = re.search(r"^theorem " + helper + r" .*?(?=\n\n)", src, re.M | re.S)[0]
            goal, proof = lemma.split(" :\n    ")[-1].split(" := by\n")
            decl = decl.replace(f"({helper} h)", "(show\n      " + goal + " from by\n" +
                                "\n".join("    " + line for line in proof.splitlines()) + ")")
        yield f"/-- {doc} -/\n{decl}\n\n"

    yield "end Mixed\n\n"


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
        if name == "mixed_tree_decision":
            signature = signature.replace("(hm :", "{m p r d s : ℕ} (hm :")
        signature = signature.replace("    decide U", "    Dollo1.decide U")
        yield f"/-- **{ref}.** {account} -/\n{signature} := by\n  sorry\n\n"
    yield "end Persistent\n"


if __name__ == "__main__":
    src = source()
    out = HEADER + "".join(definitions(src)) + "end Dollo1\n\n" + "".join(surface(src))
    (ROOT / "Challenge.lean").write_text(out, encoding="utf-8", newline="\n")
