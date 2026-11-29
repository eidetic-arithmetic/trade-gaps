"""Fail closed on any nonstandard axiom in the actual Lean audit output."""
from pathlib import Path
import re
import sys
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
files = [p for p in sys.argv[1:] if not p.startswith('--')]
for path in files:
    raw = Path(path).read_text()
    rows = re.findall(r"'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", raw)
    if not rows:
        raise SystemExit(f'No axiom audit lines in {path}')
    if '--require-one' in sys.argv and len(rows) != 1:
        raise SystemExit(f'Expected one unconditional theorem audit in {path}')
    for row in rows:
        axioms = {x.strip() for x in row.split(',') if x.strip()}
        if axioms - allowed:
            raise SystemExit(f'Nonstandard axioms in {path}: {sorted(axioms-allowed)}')
    print(f'{path}: {len(rows)} axiom-report lines; standard dependencies only')
