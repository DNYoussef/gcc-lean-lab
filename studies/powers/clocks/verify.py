"""Replay only the 96 V inputs, or run the two Lean proof checks."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
MAP='c4ce096a60118f65d040c281642a75b9224f55306a7d685cadf8fac47246acf9'
V='More clocks/'
FROZEN='b6d475069c50501b85951ccc107d59a4361e3bc220118c1a6087354a5a23b728'
BRIDGE='0627a205a9d6d63da749bec48785de34da340e08cac64665bb1e68736a2a35b1'


def need(ok,msg):
    if not ok:raise ValueError(msg)


def pinned(path,digest):
    need(path.resolve()==path and path.is_file(),'missing or redirected '+path.name)
    data=path.read_bytes()
    need(sha256(data).hexdigest()==digest,'changed '+path.name)
    return data


def sources(studies):
    rows=csv.DictReader(pinned(HERE/'Files.csv',MAP).decode('ascii').splitlines())
    data={}
    for row in rows:
        name=row['path']
        path={'local':HERE/name,'forecast':studies/'powers/forecast/New equations'/name,
              'tradeoffs':studies/'tradeoffs/Proof'/Path(name).name}[row['source']]
        b=pinned(path,row['sha256'])
        need(name not in data and len(b)==int(row['bytes']),name)
        data[name]=b
    need(len(data)==37,'inventory')
    return data


def run(root,path,markers,*args):
    cmd=[sys.executable,'-I','-S','-B',str(root/path),*args]
    out=subprocess.check_output(cmd,cwd=root.parent,env=dict(os.environ,GIT_OPTIONAL_LOCKS='0',
                                GIT_NO_LAZY_FETCH='1',GIT_NO_REPLACE_OBJECTS='1'))
    lines=out.decode('ascii').splitlines()
    for marker in markers:
        need(sum(s.startswith(marker) for s in lines)==1,path+' expected '+marker)
    need(lines[-1].startswith(markers[-1]),'unexpected final line '+path)
    print(lines[-1],flush=True)
    return lines


def preflight(root,data):
    # No scores, forecast outputs or scoring driver go into this first copy.
    manifest=data[V+'Frozen.txt']
    need(sha256(manifest).hexdigest()==FROZEN,'freeze')
    first=root/V
    first.mkdir(parents=True)
    outputs={'Inputs.csv','Predictions.json','Frozen.txt'}
    for line in manifest.decode('ascii').splitlines():
        digest,name=line.split('  ',1)
        target=(first/name).resolve()
        raw=data[target.relative_to(root).as_posix()]
        need(sha256(raw).hexdigest()==digest,'freeze entry '+name)
        if name not in outputs:
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(raw)
    run(root,V+'forecast.py',['PREDICTIONS_FIXED 96 '+FROZEN],'--freeze')
    for name in outputs:
        need((first/name).read_bytes()==data[V+name],name+' replay')
    print('V_INPUT_ONLY_OK',flush=True)


def layout(root,data):
    for name,b in data.items():
        path=root/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(b)
    # Original bridge verifier expects an alternate local name for Tradeoffs.
    alias=root/'Integrated builds/objects/Tradeoffs.lean'
    alias.parent.mkdir(parents=True)
    alias.write_bytes(data['All count proof/Tradeoffs.lean'])


def numeric(root):
    run(root,V+'compare.py',['CLOCK_EXPERIMENT_OK 96 33182'])
    run(root,'Second reference/check.py',['PASS wrong pass flag and reversed ranking rejected',
                                          'PASS threshold and full within-task raw ranking'])
    run(root,'Second reference/algebra.py',['PASS disjoint raw order','PASS rejected flipped flag and reversed order'])
    run(root,'Clock pricing review/verify.py',['OMITTED_REAL_V016_TIE_REJECTED','CLOCK_PRICING_REVIEW_OK 192 384'])
    run(root,'Price bridge/v016.py',['REJECTED_SWAPPED_V016_ERRORS','V016_PHYSICAL_ERRORS_AND_RECORDED_MINIMUM_OK'])


def proof(root,index):
    lines=run(root,'All count proof/check.py',['PASS clean all-count proofs and controls'])
    need(sum(s.startswith('REJECTED weak certificate ') for s in lines)==2,'all-count controls')
    for name in ('rising','winners','box','bounded'):
        need(sum(s.startswith("'AllCount."+name+"' ") for s in lines)==1,'missing '+name)
    need(not any('sorryAx' in line for line in lines),'axiom')
    if index:
        lines=run(root,'Price bridge/verify.py',['REJECTED WrongZero','REJECTED WrongTie','PRICE_BRIDGE_OK'],
                  str(index.resolve(strict=True)))
        need(sum(s.startswith('PROVED ') and s.endswith('SHA256 '+BRIDGE) for s in lines)==1,'proof hash')


def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--studies',type=Path,default=HERE.parents[1],help='path to the shared studies directory')
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--inputs',action='store_true',help='only check bytes and regenerate forecasts')
    options.add_argument('--all-count',action='store_true',help='only rebuild the Lean standard library proof')
    options.add_argument('--proofs',type=Path,metavar='INDEX',help='rebuild both proofs with a local package index')
    args=parser.parse_args()
    studies=args.studies.resolve(strict=True)
    data=sources(studies)
    proofs=args.all_count or args.proofs
    with TemporaryDirectory(prefix='clock ') as d:
        root=Path(d).resolve()/'replay'
        if not proofs:
            need(sys.implementation.name=='cpython' and sys.version_info[:3]==(3,10,21),'use CPython 3.10.21')
            preflight(root,data)
        if not args.inputs:
            layout(root,data)
            if proofs:proof(root,args.proofs)
            else:numeric(root)
    need(sources(studies)==data,'sources changed')
    if args.proofs:print('CLOCK_PROOFS_OK')
    elif args.all_count:print('CLOCK_ALL_COUNT_OK')
    elif args.inputs:print('CLOCK_INPUTS_OK')
    else:print('CLOCK_STUDY_OK 96 trips 33182 paired settings 192 minima lists 384 forecasts')


if __name__=='__main__':main()
