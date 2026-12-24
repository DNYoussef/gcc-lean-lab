"""Replay Lean and reject two weakened versions in an isolated directory."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = ['lean', '+leanprover/lean4:v4.28.0', '-j1', '-DautoImplicit=false']
names = 'exactCertificate noWaste canProgress stopIff exactRun budget observable shortest fits'.split()

def check(src, good):
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / 'PriceEvidence.lean'
        out.write_bytes(src.encode('ascii'))
        env = {k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH')}
        run = subprocess.run(LEAN + [out.name], cwd=folder, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding='utf8', timeout=120)
    result = run.stdout
    if not good:
        if not run.returncode or 'error:' not in result or 'PriceEvidence.lean:' not in result:
            raise ValueError('bad control did not fail in Lean: ' + result)
        return
    if run.returncode or 'sorry' in result or 'warning:' in result:
        raise ValueError(result)
    for key in names:
        expected = "'NecessaryChecks." + key + "' "
        reports = [s for s in result.splitlines() if s.startswith(expected)]
        if len(reports) != 1:
            raise ValueError(key)
        report = reports[0][len(expected):]
        if report != 'does not depend on any axioms':
            match = re.fullmatch(r'depends on axioms: \[(.*)\]', report)
            if not match or set(match[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                raise ValueError(report)
        print(reports[0])

source = (HERE / 'PriceEvidence.lean').read_text('ascii')
for old, bad in [('price i x <= price i y','price i x < price i y'),
                 ('price i y < price i x -> seen y','price i y < price i x -> True')]:
    if old not in source:
        raise ValueError('control anchor absent')
    check(source.replace(old,bad,1), False)
    print('REJECTED', bad)
check(source, True)
print('PRICE_CERTIFICATES_OK', len(names), 'axiom reports')
