"""Build the proof wrappers and comparator inventory from the reviewed statements."""
import json
from generate_challenge import PREFIX, RESULTS, ROOT, source, surface

BOUND = """  classical
  have hc := Dollo1.laminar_card_sharp hstate.laminar hstate.nonempty hstate.bounded
  calc
    (candidatePairs H).card ≤ (H ×ˢ H).card := Finset.card_filter_le _ _
    _ = H.card * H.card := Finset.card_product _ _
    _ ≤ (2 * U.card - 1) * (2 * U.card - 1) := Nat.mul_le_mul hc hc
    _ = (2 * U.card - 1) ^ 2 := (pow_two _).symm"""

if __name__ == "__main__":
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    body = "".join(surface(source()))
    assert challenge.endswith(body) and body.startswith(PREFIX)
    for name, (_, _, args) in RESULTS.items():
        ns = "Dollo1.Mixed" if name.startswith("mixed_") else "Dollo1"
        proof = BOUND if name == "candidate_card_bound" else f"  exact {ns}.{name} {args}"
        if name == "cached_recognition":
            proof = """  obtain ⟨ht, hc, hr⟩ := Dollo1.cached_recognition U supports hSU
  refine ⟨ht, hc, ?_⟩
  cases h : (cached U supports).1 <;> rw [h] at hr <;> exact hr"""
        body = body.replace("  sorry", proof, 1)
    header = """module

public import Dollo1

/-! Proofs of the comparison statements. All model definitions come from Dollo1. -/

@[expose] public section

set_option autoImplicit false

"""
    (ROOT / "Solution.lean").write_text(header + body, encoding="utf-8", newline="\n")
    config = dict(challenge_module="Challenge", solution_module="Solution",
                  theorem_names=["Persistent." + name for name in RESULTS],
                  permitted_axioms=["propext", "Quot.sound", "Classical.choice"])
    (ROOT / "comparator.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8", newline="\n")
