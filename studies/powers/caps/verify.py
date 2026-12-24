"""Replay the recorded cap and price decisions without reevaluating the numerical solver."""
from collections import defaultdict
import csv
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    'All steps lookup/Choices.csv':'a7d4630420dca7033225e5ab4f32357a27f5c7b90efc62edab5c8e28b33907f9',
    'All steps lookup/Settings.csv':'d0dc576cae4b4336447da48df418bd6cf23af125072caf79e9d493e1dc719282',
    'All steps lookup/lookup.py':'251d603f26bb1f7ce9375d3994224f407a87b300b944b8b8c510d9cc1ba2f913',
    'All steps lookup/test_lookup.py':'b1ccd689fabf3f03f51e744614c69cae0a15cb9186c1eec781d268ac1ee022b5',
    'Price cost portable/cost.py':'0997c305919d3a68fff34417a343417c608a2f469c64937c71aa2d9eb0064418',
    'Price cost portable/verify.py':'fd61eb0319f35737615bb3ec86a3f4de2f13bf115dfe66893bb177be8f942931',
    'Price cost portable/Budgets.csv':'78e299b8ce498ff4f96778b89e292309114ccbc9aa46815454367ab6e04e2267',
    'Price cost portable/Tasks.csv':'0a227ba4f02c65abcba56835c43a83d376b2386da50c9b189a30d3752937d566',
    'Size replay/All size limits/Completing size Frontiers.csv':'cbddd26c378141c5b1df22a73cc6a91426a97834e004eff2a948893c4c0e528c',
    'Size replay/All size limits/Cap ties.csv':'b8a5c0b840fb8269e615b7314450ebe11b6160e7e62a38fd2a9a439f983deb72',
    'Size replay/All size limits/Price coverage.csv':'6e485c63aae082e071dfd3217860225a1abbe5ae58f658d22d592c3537c51803',
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def check_files():
    for name, digest in PINS.items():
        path = HERE / name
        need(path.resolve() == path and sha256(path.read_bytes()).hexdigest() == digest,
             'changed input ' + name)


def intervals():
    # For every competitor, solve the linear price inequality exactly.
    folder = HERE / 'Size replay/All size limits'
    groups = defaultdict(list)
    with (folder/'Completing size Frontiers.csv').open(encoding='ascii',newline='') as f:
        for row in csv.DictReader(f):
            groups[row['id'],row['model']].append(row)
    with (folder/'Price coverage.csv').open(encoding='ascii',newline='') as f:
        summary = list(csv.DictReader(f))
    need(len(summary)==len(groups)==512, 'coverage')
    missing = {'literal':set(), 'reduced':set()}
    count = 0
    for task in summary:
        key = task['id'],task['model']
        rows = groups.pop(key)
        missed = set()
        for r in rows:
            w,s = int(r['work']),int(r['size'])
            lower,upper = [Fraction(0)],[]
            for other in rows:
                t = int(other['size'])
                if t!=s:
                    value = Fraction(w-int(other['work']),t-s)
                    (lower if t>s else upper).append(value)
            lo,hi = max(lower),min(upper,default=None)
            need(r['price_floor']==str(lo) and r['price_ceiling']==
                 ('unbounded' if hi is None else str(hi)), 'price interval '+str(key))
            if hi is not None and lo>hi and r['unique']=='1':
                missed.add(r['chart']+'/'+r['steps'])
            count += 1
        need(len(rows)==int(task['front']) and missed==set(task['lost'].split())
             and int(task['unsupported_strict'])==len(missed), 'missed settings '+str(key))
        if missed:
            missing[key[1]].add(key[0])
    need(not groups and count==1539 and [len(x) for x in missing.values()]==[137,13],
         'interval totals')
    with (HERE/'Price cost portable/Budgets.csv').open(encoding='ascii',newline='') as f:
        gaps = [r for r in csv.DictReader(f) if r['model']=='literal' and int(r['extra'])>0]
    need({r['id'] for r in gaps}==missing['literal']|{'B251'} and len(missing['literal'])==137,
         'strict versus tied gaps')
    tied, = [r for r in gaps if r['id']=='B251' and r['cap']=='8']
    need(tied['cap_winners']=='15/22 25/22' and tied['cap_work']=='973'
         and tied['restricted_work']=='1487', 'B251 tie')
    print('INTERVALS_OK 1539 settings, missed strict choices on 137 literal and 13 reduced tasks')


def launch(directory, args, markers):
    run = subprocess.run([sys.executable,'-I','-S','-B',*args], cwd=HERE/directory,
                         capture_output=True, text=True, encoding='ascii')
    lines = run.stdout.splitlines()
    if run.returncode or run.stderr or any(lines.count(m)!=1 for m in markers):
        raise ValueError(directory+'\n'+run.stdout+run.stderr)
    for marker in markers:
        print(marker)


def main():
    need(len(sys.argv)==1,'run without arguments')
    check_files()
    launch('All steps lookup',['-c',"import runpy, sys\nsys.path.append('.')\nrunpy.run_path('test_lookup.py')"],
           ['CAP_TESTS_OK B006, B062, B156, all groups'])
    intervals()
    launch('Price cost portable',['cost.py'],
           ['Tasks in either 141 both 10','PASS zero changes no work optimum'])
    launch('Price cost portable',['verify.py'],[
        'literal budgets, gaps, tasks with gaps, changed zero ties (2048, 274, 138, 25)',
        'reduced budgets, gaps, tasks with gaps, changed zero ties (1568, 13, 13, 8)',
        'unique maximum B136 13 1281/227',
        'PASS 512 frontiers and 3616 cap rows, independent prices, tie controls and B136'])
    check_files()
    print('CAPS_AND_PRICES_OK 256 tasks, 3616 cap rows, 287 gaps')


if __name__=='__main__':
    main()
