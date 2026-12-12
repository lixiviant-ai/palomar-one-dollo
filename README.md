# Polynomial-Time Recognition and Reconstruction of Unrestricted 1-Dollo Phylogenies via Forced-Clade Closure and Laminar Grafting

Can a complete binary matrix be explained by a branching tree with an all-zero root, at most one gain per character and at most one subsequent loss? Feng and El-Kebir pose this as [Problem 1 in Dolphyin (WABI 2025)](https://doi.org/10.4230/LIPIcs.WABI.2025.9). Their [2026 article](https://doi.org/10.1186/s13015-026-00303-2) describes the complexity of this unrestricted case as open. An [earlier preprint](https://arxiv.org/abs/1611.01017v2) claims a polynomial algorithm via skeleton graphs. This package gives an independent argument based on forced clades. It does not assess the earlier proof.

## The result

A column support is the set of rows carrying a one. Clades are nested or disjoint. A support is empty, a clade, or the difference of two nested clades. For example, with four taxa and a required clade {2,3}, the support {1,2} forces the gain clade {1,2,3} and the loss clade {3}. The general rule is to add the union of the crossing sets and the part of the clade outside the support.

A family is *laminar* if every pair is nested or disjoint. A support is *covered* when the family represents it by one of the three forms above. A family is *closed* when each uncovered support is compatible with every member. For a covered support, any crossing already has both forced clades in the family by Lemma 3.

The key step is **safe extension**. Once the current family is laminar and closed, any support still uncovered is compatible with all current clades. Given any solution, insert each required clade by grafting. Keep the induced hierarchy inside the clade. In the outside hierarchy, replace the whole clade by one of its members and then expand that representative back to the clade. Taking inverse images preserves differences, so each unresolved support retains a cover. Earlier inserted clades survive. Thus, on a feasible instance, any successful closure is safe.

A binary refinement of a solution containing the current hierarchy provides a next move. A smallest new clade has two old children. Testing disjoint pairs therefore suffices. Each successful move adds a clade. Failure to find a move before reaching coverage proves infeasibility.

There is a further consequence for prescribed clades. On a feasible instance, one solution contains them all exactly when each pair can occur together, allowing the same clade twice. In Lean, collect every nonempty subset forced in all covers containing some one prescribed clade. Two collected sets coexist by using a witness for their two seeds. The collection is laminar and forcing keeps it closed, so safe extension applies. This proof uses a powerset to describe consequences. The recognition algorithm never enumerates that powerset.

## What Lean checks

Read [Challenge.lean](Challenge.lean) for the model and statements in namespace `Persistent`. [Solution.lean](Solution.lean) imports the model from [Dollo1](Dollo1/) and proves the statements. The statement generator copies the 61 definitions and structures from [Defs.lean](Dollo1/Defs.lean) in declaration order. The Challenge imports only Mathlib. [formalization.yaml](formalization.yaml) gives one account per theorem.

| Paper | Compared declarations | Scope |
|---|---|---|
| Lemma 2 | `tree_clades_iff` | Exact tree and hierarchy equivalence for positive row count. |
| Lemma 3 | `crossed_support_forces`, `crossed_events_unique` | The crossing determines both event clades uniquely. |
| Theorem 6 and Corollaries 6a–6b | `closed_family_safe`, `seed_extension_iff`, `pairwise_extension_iff` | Safe extension, bounded saturation of prescribed clades, pairwise criterion. |
| Lemma 7 | `merge_parts_are_siblings` | Every strict upper bound of either part among old clades contains their union. |
| Theorem 8 | `one_dollo_decision`, `matrix_reconstruction`, `tree_reconstruction` | Recognition for finite support families and hierarchy recovery from a Boolean matrix. Failure excludes every realizing hierarchy. |
| Bounds used in Theorem 10 | `polynomial_fuel_bound`, `laminar_card_sharp`, `candidate_card_bound` | For m rows, the basic loops each receive m(m+1)+1 fuel. At most max(0,2m−1) clades in a laminar family of nonempty subsets, and at most its square in ordered candidates per closed state. |
| Theorems 8 and 10 | `cached_recognition`, `cached_phylogeny` | Cached sibling search, exact tree outcome, trial and compatibility counts, existence of a refutation on failure. |
| Proposition 11 | `refutation_iff` | Short crossing traces characterize infeasibility with prescribed clades including all singletons. |
| Theorem 14 | `mixed_decision`, `mixed_tree_decision` | A shared hierarchy and a shared tree with the four edge rules give the same mixed decision. |
| Section 6 | `loss_avoidance`, `tree_loss_avoidance`, `tree_pairwise_avoidance`, `minimal_conflict` | Loss queries on feasible inputs and one-pass deletion on infeasible inputs. |

Start with `Persistent.cached_phylogeny`. On a complete matrix with m > 0 rows and d distinct supports the search returns the clades of an explaining tree or excludes every tree and proves a refutation exists. One unit per closure plus the worklist compatibility checks costs at most 1 + (2m)²(1 + (2m + 1)(2m + d)). The proof counts full scans even on early failure. The paper also analyses pair enumeration, coverage checks, copying, tries and bit operations. These additional costs, the mixed search time bound, rerooting and the experiments are outside the formal cost model.

The matrix interface keeps distinct row indices and identifies duplicate columns within each type. The hierarchy model permits zero rows, with the empty hierarchy. The tree model represents the unchanged pendant edges implicitly. `TaxonTree.tip i` is the parent of the leaf for row `i`. Different rows may share this vertex. Each row still contributes its own singleton to `TreeClades`, and its leaf inherits the parent’s label. The basic search tries ordered disjoint pairs with a new union. The cached search chooses siblings and remembers attempted unions. Both use noncomputable choice from finite sets. The Lean package proves existence of negative certificates without serializing them.

### Reading the guarantees

* **Search counts.** For `b = max(0, 2m − 1)`, `cached_recognition` bounds the total number of trials by `b choose 2` and total compatibility charges by `(b choose 2)(b+1)(b+d)`. The [worklist proof](Dollo1/CachedClosure.lean) bounds one trial by `(b+1)(b+d)`. A rejected union stays impossible in any later extension, so the cache never needs to retry it.
* **Negative evidence.** A refutation consists of a crossing trace from the seeds, or a closed incomplete family extending the seeds with a crossing trace for every remaining sibling union. Each trace ends in incompatible clades and has at most `2m` steps. The seed theorem assumes nonempty subsets of the taxon set and includes every singleton. The matrix theorem starts at the star.
* **Mixed characters.** All four blocks share one tree. The rules are at most one gain, at most one loss from a root state of one, at most one gain followed by at most one loss, or at most two gains without loss. All blocks except the loss-only block start at zero.
* **Queries.** On a feasible matrix a nonempty column can avoid a loss precisely when adding its support as a required clade succeeds under closure. A set of columns can avoid losses together precisely when every pair can, including a column paired with itself. Empty supports need no changes. For infeasible inputs the deletion pass returns an inclusion-minimal conflict. Another conflict can be smaller.

## Reproduction

Use Lean and Mathlib v4.35.0 with the committed manifest. From this package directory run

```sh
lake build Dollo1 Solution Challenge
python scripts/check_palomar_surface.py
```

The 22 placeholder warnings belong only to Challenge. The library and Solution treat warnings as errors. The script compares source statements and definitions, checks the comparator inventory and audits theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`. Palomar’s [full preflight](.github/workflows/palomar-preflight.yml) additionally runs Comparator on the compiled declarations and replays the proofs. The two generation scripts use the Python standard library. Run `scripts/generate_challenge.py` then `scripts/generate_solution.py` to regenerate the interface and comparator configuration.

## Authorship and AI use

The author directed the research. AI assistance contributed to the argument, Lean proofs, experiments and manuscript. GPT-6 in Codex revised the argument and formalization, including the matrix interface, clade constraints and sharper bounds. The proof is independent of the skeleton-graph argument. We make no priority claim. The statement review is self-assessed. No independent human review is claimed.

The repository is licensed under [Apache-2.0](LICENSE).
