"""Regenerate U forecasts in isolation, then optionally replay the post-freeze scores."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
U = HERE/'New equations/Unseen coefficients'
PACK = HERE/'Home evidence/Portable forecast'
MAP = '3e98373cc19baf7c7a6340d75b76a88ae3ecfff0d9244dc9b77a7618e738377a'
CHECKER = '0a298b2352c874fd059e8444857f5186aabc62d42f487ffaa67f4d1e0341e3bf'
FREEZE = '9ab075736f0712b59f7938b38a7519defa73037dcf4ccb99f01ca5af942ae28f'
FORECASTS = '8a7326783402d7ba53561e70870951177205c771cc5b1f5a87c641152bb07cbc'
SOURCES = ('Before scores.md','recipe.py','predict.py','audit.py','score.py','replay.py')
OUTPUTS = ('Inputs.csv','Predictions.json','Frozen.txt')


def need(value, message):
    if not value:
        raise ValueError(message)


def check(path, digest):
    need(path.resolve()==path and sha256(path.read_bytes()).hexdigest()==digest,
         'changed bytes '+path.name)


def run(script, *args):
    subprocess.run([sys.executable,'-I','-S','-B',str(script),*args],
                   cwd=script.parent,check=True)


def before(root):
    check(U/'Frozen.txt',FREEZE)
    pins={name:h for h,name in (line.split('  ',1) for line in
          (U/'Frozen.txt').read_text('ascii').splitlines())}
    need(set(pins)==set(SOURCES)|set(OUTPUTS[:2]) and pins['Predictions.json']==FORECASTS,
         'unexpected before-scores set')
    fresh=root/'No outcomes'
    fresh.mkdir()
    for name in SOURCES:
        check(U/name,pins[name])
        shutil.copyfile(U/name,fresh/name)
    run(fresh/'predict.py','--freeze')
    need({p.name for p in fresh.iterdir()}==set(SOURCES)|set(OUTPUTS),'unexpected prediction output')
    for name in OUTPUTS:
        need((fresh/name).read_bytes()==(U/name).read_bytes(),'reproduction mismatch '+name)
    print('RAW_FORECAST_OK 192 inputs and predictions, eight public-edition pins',flush=True)


def full(root):
    for name,digest in [('Files.csv',MAP),('verify.py',CHECKER)]:
        check(PACK/name,digest)
        shutil.copyfile(PACK/name,root/name)
    run(root/'verify.py','--source',str(HERE))


if __name__=='__main__':
    opts=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    opts.add_argument('--full',action='store_true',help='also reproduce solver results and checks')
    args=opts.parse_args()
    need(sys.implementation.name=='cpython' and sys.version_info[:3]==(3,10,21),'use CPython 3.10.21')
    with TemporaryDirectory(prefix='Coefficient forecast ') as tmp:
        root=Path(tmp).resolve()
        before(root)
        if args.full:
            full(root)
