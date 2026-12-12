"""Check the comparison surface of the package.

1. Every theorem of Challenge.lean occurs in Solution.lean with a
   character-for-character identical statement, with matching interface documentation. Model definitions
   are extracted from the proof library.
2. Solution.lean and the library contain no `sorry`, `admit`, `axiom`,
   `native_decide` or `unsafe`.
3. comparator.json lists exactly the theorems of Challenge.lean.
4. (unless --no-axioms) `#print axioms` on every theorem of Solution.lean
   reports only propext, Classical.choice and Quot.sound. This step compiles
   a small audit file and needs Solution.lean to have been built.

    python scripts/check_palomar_surface.py [--no-axioms]
"""
from __future__ import annotations
import json, re, subprocess, sys, tempfile
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = re.compile(r"^theorem\s+(\w+)(.*?):= by\n", re.S | re.M)
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", re.M)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def statements(text: str) -> dict[str, str]:
    return {m.group(1): m.group(2) for m in THEOREM.finditer(text)}


def skeleton(text: str) -> str:
    """The file with imports, module docstring and proof bodies removed."""
    text = text[text.index("namespace Persistent\n"):]
    out, pos = [], 0
    for m in THEOREM.finditer(text):
        out.append(text[pos:m.end()])
        nxt = re.compile(r"^(/--|/-!|theorem|def|noncomputable|abbrev|structure|inductive|end )",
                         re.M).search(text, m.end())
        pos = nxt.start() if nxt else len(text)
    out.append(text[pos:])
    return "".join(out)


def fail(msg: str) -> None:
    print("FAIL:", msg)
    sys.exit(1)


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    challenge = (PKG / "Challenge.lean").read_text(encoding="utf-8")
    solution = (PKG / "Solution.lean").read_text(encoding="utf-8")
    from generate_challenge import HEADER, definitions, source, surface
    src = source()
    if challenge != HEADER + "".join(definitions(src)) + "end Dollo1\n\n" + "".join(surface(src)):
        fail("regenerate Challenge from the library")
    cs, ss = statements(challenge), statements(solution)

    if list(cs) != list(ss):
        fail(f"theorem lists differ: {sorted(set(cs) ^ set(ss))}")
    for name in cs:
        if cs[name] != ss[name]:
            fail(f"statement of {name} differs")
    if skeleton(challenge) != skeleton(solution):
        fail("definitions or docstrings differ between Challenge and Solution")
    print(f"statements: {len(cs)} theorems, identical in Challenge.lean and Solution.lean")

    bodies = THEOREM.split(challenge)
    placeholders = len(re.findall(r":= by\n  sorry\n", challenge))
    if placeholders != len(cs):
        fail(f"Challenge.lean has {placeholders} placeholders for {len(cs)} theorems")
    del bodies

    sources = [PKG / "Solution.lean", PKG / "Dollo1.lean"] + sorted((PKG / "Dollo1").glob("*.lean"))
    for src in sources:
        hit = FORBIDDEN.search(strip_comments(src.read_text(encoding="utf-8")))
        if hit:
            fail(f"{src.name} contains forbidden token {hit.group(0).strip()!r}")
    print(f"sources: no sorry, admit, axiom, native_decide or unsafe in {len(sources)} files")

    listed = json.loads((PKG / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
    if listed != ["Persistent." + n for n in cs]:
        fail(f"comparator.json disagrees: {sorted(set(listed) ^ set(cs))}")
    print("comparator.json: lists the same theorems in the same order")

    if "--no-axioms" in sys.argv:
        print("axioms: skipped")
        return
    source = "import Solution\n" + "".join(
        f"#print axioms Persistent.{name}\n" for name in cs)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n",
                                     prefix="AxiomAudit_", suffix=".lean", dir=PKG,
                                     delete=False) as handle:
        handle.write(source)
        audit = Path(handle.name)
    try:
        r = subprocess.run(["lake", "env", "lean", str(audit)], cwd=PKG,
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace")
        if r.returncode:
            fail(r.stdout + r.stderr)
    finally:
        audit.unlink(missing_ok=True)
    found = dict(re.findall(r"'Persistent\.(\w+)' depends on axioms: \[([^\]]*)\]",
                            r.stdout.replace("\n ", " ")))
    clean = re.findall(r"'Persistent\.(\w+)' does not depend on any axioms", r.stdout)
    for n in clean:
        found[n] = ""
    missing = [n for n in cs if n not in found]
    if missing:
        print(r.stdout[-2000:], r.stderr[-2000:])
        fail(f"no axiom report for {missing[:5]}")
    for n, axioms in found.items():
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if not used <= ALLOWED:
            fail(f"{n} uses {sorted(used - ALLOWED)}")
    print(f"axioms: {len(found)} theorems use only propext, Classical.choice, Quot.sound")
    print("PASS")


if __name__ == "__main__":
    main()
