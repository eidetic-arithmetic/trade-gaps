"""Collect the local import closure, in topological order, for independent checking."""
from pathlib import Path

target = Path(__file__).resolve().parent
root = target.parent
emitted = set()
parts = ["import Std\n", "/-! Unrestricted repeated-block gaps conjecture. Jason Gray.\n"
         "    Self-contained proof source, generated from the accompanying modular project. -/\n"]

def emit(module):
    if module in emitted:
        return
    source = (root / (module + ".lean")).read_text().splitlines()
    for line in source:
        if line.startswith("import "):
            dep = line.split()[1]
            if dep != "Std":
                emit(dep)
    body = "\n".join(line for line in source
                     if not line.startswith(("import ", "#print ", "#check "))).strip()
    parts.append(f"\n/- Source module {module}. -/\nsection\n{body}\nend\n")
    emitted.add(module)

emit("GapsComplete")
parts.append("#check (Trades.gaps_conjecture : Trades.GapsConjecture)\n"
             "#print axioms Trades.gaps_conjecture\n"
             "#print axioms Trades.classical_uniform_gaps\n")
(target / "RepeatedBlockGaps.lean").write_text("\n".join(parts))
