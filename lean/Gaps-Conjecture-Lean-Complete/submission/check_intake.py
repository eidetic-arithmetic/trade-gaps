"""Check the candidate target and the actual platform-format file with Lean 4.33.1.

The proposed catalogue entry is local. Its reference declaration is proved in a
fresh namespace so both passes remain free of axioms and proof placeholders.
"""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

directory = Path(__file__).resolve().parent
slug = 'gaps-conjecture-trades-with-repeated-blocks'
namespace = 'OMA.S_' + slug.replace('-', '_')
module = 'OMAStatements.S_' + slug.replace('-', '_')
source = (directory / 'proofs' / (slug + '.lean')).read_text()
header = 'import ' + module + '\n'
wrapper = 'theorem OMA.solution : type_of% @' + namespace + '.main := by\n  exact Trades.submitted_spectrum\n'
if not source.startswith(header) or not source.endswith(wrapper):
    sys.exit('Unexpected candidate header or target.')
body = source[len(header):-len(wrapper)]
compiler = os.environ.get('LEAN_BIN', 'lean')
with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(build))
    def run(*args):
        subprocess.run(args, cwd=build, env=env, check=True)
    def compile_module(name):
        print('Checking ' + name, flush=True)
        run(compiler, '-o', name + '.olean', name + '.lean')

    run(compiler, '--version')
    shutil.copyfile(directory / 'ProblemStatement.lean', build / 'ProblemStatement.lean')
    compile_module('ProblemStatement')
    # The first pass imports just the proposed definitions and proves Problem.
    (build / 'Reference.lean').write_text('import ProblemStatement\nnamespace LocalReference\n'
                                        + body + '\nend LocalReference\n')
    compile_module('Reference')
    target = module.replace('.', '/')
    (build / 'OMAStatements').mkdir()
    (build / (target + '.lean')).write_text('import Reference\n\ntheorem ' + namespace
        + '.main : ' + namespace + '.Problem := LocalReference.Trades.submitted_spectrum\n')
    compile_module(target)
    # The second pass compiles the exact proposed file against that proved target.
    (build / 'Candidate.lean').write_text(source)
    compile_module('Candidate')
    (build / 'Audit.lean').write_text('import Candidate\n#check (OMA.solution : ' + namespace
        + '.Problem)\n#print axioms OMA.solution\n#print axioms LocalReference.Trades.submitted_spectrum\n')
    audit = subprocess.check_output([compiler, 'Audit.lean'], cwd=build, env=env, text=True)
    print(audit, end='', flush=True)
    (build / 'audit.txt').write_text(audit)
    run(sys.executable, str(directory.parent / 'audit_axioms.py'), 'audit.txt')
