"""Check the adaptive decision certificate and two deliberately false variants."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = ['lean', '+leanprover/lean4:v4.28.0', '-j1', '-DautoImplicit=false',
        '-DwarningAsError=true']
names = ('freeze jointCertificate phaseObservable phaseStep phaseStop phaseBudget '
         'leastOfWinner compromiseStable allThree').split()


def check(folder, name, source, *args, reject=False):
    source.decode('ascii')
    path = folder / (name + '.lean')
    path.write_bytes(source)
    env = dict(os.environ, LEAN_PATH=str(folder))
    env.pop('LEAN_SRC_PATH', None)
    run = subprocess.run(LEAN + [*args, path.name], cwd=folder, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding='utf8', timeout=120)
    result = run.stdout
    if reject:
        if run.returncode != 1 or not re.search(
                re.escape(path.name) + r':\d+:\d+: error: Type mismatch', result):
            raise ValueError('expected Lean type mismatch for ' + name + ': ' + ascii(result))
        print('REJECTED', name)
    elif run.returncode or 'sorry' in result or 'warning:' in result:
        raise ValueError(ascii(result))
    return result


def reports(result):
    for key in names:
        expected = "'NecessaryChecks." + key + "' "
        lines = [s for s in result.splitlines() if s.startswith(expected)]
        if len(lines) != 1:
            raise ValueError(key)
        report = lines[0][len(expected):]
        if report != 'does not depend on any axioms':
            match = re.fullmatch(r'depends on axioms: \[(.*)\]', report)
            if not match or set(match[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                raise ValueError(report)
        print(lines[0])


with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp).resolve()
    check(folder, 'PriceEvidence', (HERE/'PriceEvidence.lean').read_bytes(),
          '-o', 'PriceEvidence.olean')
    src = (HERE/'Adaptive.lean').read_bytes()
    reports(check(folder, 'Adaptive', src))
    for name, old, bad in [
        ('Intersection', rb'Needed cost ok x \/', b'Needed cost ok x /\\'),
        ('ZeroBudget', b'Within price derive ok prior xs.length', b'Within price derive ok prior 0')
    ]:
        if src.count(old) != 1:
            raise ValueError('control anchor changed: ' + name)
        check(folder, name, src.replace(old, bad), reject=True)
print('ADAPTIVE_CERTIFICATES_OK', len(names), 'axiom reports 2 controls')
