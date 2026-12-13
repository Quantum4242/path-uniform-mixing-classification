#!/usr/bin/env python3
"""CP317: stage all ten currently certified shared-cache sectors.
Use on the assembled CP298.23 full baseline, after freezing original inventory.
Do not invoke the full Lean gate until the other sector and q39 variants are certified.
This is an integration recipe, not a new Lean certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PIN = "9a0ea3c31af553ce2693843c2e14914f632ebb8b"
BASELINE = "31424097f40d87c8bf1b6d4bf8b712b730a8097d"
BLOBS = {
    "checkpoint-278/split278finite.py": "84a688a0b6985fec81f7111de8c0d15e22b77d74",
    "checkpoint-298.5/split2985general.py": "288716308702f476d441a81bf43bcd0b23d43423",
    "checkpoint-298.4/dag2984coeff.py": "cceaccc0788918332bd36f90331a28c78cf62f3b",
    "checkpoint-298.5/dag2985general.py": "2cba7a762aa4ca30f2afd40b86d4b19a300a2e57",
    "checkpoint-298.19/repair29819shared.py": "67c1dbe0e53ecdd5fa8dd59eb394b144799f057c",
    "checkpoint-229/exact-gap-moments.json": "98f458d7e5f6dce6193cca7c6fc999e18f229e3a",
    "checkpoint-223/finite-reconstruction.json": "5e06dcdb6effaae131e1613e3f54fb761c7d8809",
    "checkpoint-298.22/lock29822inventory.py": "b4fd174039ff38b70db0140a2c5739256e497ad2",
}
CERTIFIED = (
    (20, 0, "checkpoint-298.4/dag2984coeff.py", 49118822691, 151095176079),
    (28, 0, "checkpoint-298.5/dag2985general.py", 49118822691, 151095176266),
    (28, 1, "checkpoint-298.5/dag2985general.py", 49121152385, 151102529192),
    (40, 0, "checkpoint-298.5/dag2985general.py", 49121152385, 151102529192),
    (20, 1, "checkpoint-298.5/dag2985general.py", 49123507637, 151109934050),
    (50, 0, "checkpoint-298.5/dag2985general.py", 49123507637, 151109934050),
    (40, 1, "checkpoint-298.5/dag2985general.py", 49123913081, 151111214452),
    (50, 1, "checkpoint-298.5/dag2985general.py", 49123913081, 151111214452),
    (56, 0, "checkpoint-298.5/dag2985general.py", 49128204271, 151124838641),
    (56, 1, "checkpoint-298.5/dag2985general.py", 49128204271, 151124838340),
)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace", type=Path)
    p.add_argument("archive", type=Path, help="lean-archive directory at pinned CP298.23 archive")
    p.add_argument("inventory", type=Path, help="original frozen 365/8552/8579 inventory")
    p.add_argument("--apply", action="store_true", help="apply to a disposable assembled workspace")
    a = p.parse_args()
    for rel, sha in BLOBS.items():
        raw = (a.archive / rel).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if actual != sha:
            raise SystemExit(f"Unexpected blob: {rel}: {actual}")
        if rel.endswith(".py"):
            compile(raw, rel, "exec")
    original = json.loads(a.inventory.read_text())
    assert original["module_count"] == 365
    assert len(original["module_targets"]) == 8552
    assert len(original["root_targets"]) == 8579
    assert len(list((a.workspace / "PathUAM").glob("*.lean"))) == 365, "require unsplit baseline"
    assert {(q,b) for q,b,*_ in CERTIFIED} == {(q,b) for q in (20,28,40,50,56) for b in (0,1)}
    assert len(CERTIFIED) == 10
    def run(rel, *args):
        subprocess.run([sys.executable, str(a.archive / rel), *map(str,args)], check=True)
    lock = "checkpoint-298.22/lock29822inventory.py"
    run(lock, "compare", a.workspace, a.inventory)
    if not a.apply:
        print("Pinned input recipe verified; no source mutation or Lean certification")
        return
    run("checkpoint-278/split278finite.py", a.workspace)
    for q,b,generator,run_id,job_id in CERTIFIED:
        run("checkpoint-298.5/split2985general.py", a.workspace,q,b)
        if (q,b)==(20,0):
            run(generator,a.workspace)
        else:
            run(generator,a.workspace,q,b)
        run("checkpoint-298.19/repair29819shared.py", a.workspace,q,b)
        if q == 56:
            p = a.workspace / "PathUAM" / f"PathEvenFiniteGapQ56B{b}.lean"
            s = p.read_text()
            anchor = "attribute [local irreducible] literalR lookup keys"
            assert s.count(anchor) == 1
            option = "set_option linter.constructorNameAsVariable false\n\n"
            t = s.replace(anchor, option + anchor, 1)
            assert t.replace(option, "", 1) == s
            p.write_text(t)
        print("Integrated historical certified variant:",q,b,run_id,job_id,flush=True)
    run(lock,"compare",a.workspace,a.inventory)
    assert len(list((a.workspace/"PathUAM").glob("*.lean"))) == 365 + 26 + 4*len(CERTIFIED) == 431
    print("PARTIAL INTEGRATION ONLY: 10/26 finite sectors; q39 not integrated; no final Lean certification")

if __name__ == "__main__":
    main()
