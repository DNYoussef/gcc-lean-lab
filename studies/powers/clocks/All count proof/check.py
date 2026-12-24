from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess,hashlib
here=Path(__file__).resolve().parent
base=here
pins=dict(Tradeoffs='59c2eeaa73a4259e376473b1bda63ad5e89a4768e837623cce02884e5f16ae8d',
          Equalize='bfef93f1b69d2259069c20914b40d0e9dbfa0cd226116c08f8633ec4a15c3439',
          Witness='c878f69b79c1c7bdac0afb28bf3ed595402a37f7f872da06365b48b2fbeda980')
with TemporaryDirectory(dir=here) as d:
    env=dict(os.environ,LEAN_PATH=d,ELAN_TOOLCHAIN='leanprover/lean4:v4.28.0')
    def lean(*args,bad=False):
        c=subprocess.run(['lean',*args],env=env,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=c.stdout.decode('utf8')
        if bad:
            if not c.returncode or 'error:' not in out:raise ValueError(out)
            print('REJECTED weak certificate',out.split('error:')[1].strip().splitlines()[0])
        else:
            print(out.strip())
            c.check_returncode()
        return out
    if 'version 4.28.0,' not in lean('--version'):raise ValueError('version')
    opts=['-j1','-DwarningAsError=true']
    for name,pin in pins.items():
        f=name+'.lean'
        src=(base/f).read_bytes()
        if hashlib.sha256(src).hexdigest()!=pin:raise ValueError(f)
        (Path(d)/f).write_bytes(src)
        lean(*opts,'-o',name+'.olean',f)
    src=(here/'Pruning.lean').read_bytes()
    if hashlib.sha256(src).hexdigest()!='98991d0c35e16dc523f047c770c2614c60e1915c02ebfbda4973444ebb1db9b7':raise ValueError('Pruning')
    (Path(d)/'Pruning.lean').write_bytes(src)
    lean(*opts,'-o','Pruning.olean','Pruning.lean')
    src=(here/'AllCount.lean').read_text('ascii')
    (Path(d)/'AllCount.lean').write_text(src,encoding='ascii')
    out=lean(*opts,'AllCount.lean')
    if 'sorryAx' in out:raise ValueError(out)
    for needle in ('price b p w < price','r x 1 < r y 1'):
        bad=src.replace(needle,needle.replace(' < ',' <= '),1)
        if bad==src:raise ValueError(needle)
        (Path(d)/'Bad.lean').write_text(bad,encoding='ascii')
        lean(*opts,'Bad.lean',bad=True)
    print('PASS clean all-count proofs and controls')
