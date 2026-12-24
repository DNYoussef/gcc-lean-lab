"""Check the local Lean module and reject two altered statements."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,re,subprocess,sys

here=Path(__file__).resolve().parent
src=(here/'Cut.lean').read_text('ascii')
lean=sys.argv[1] if len(sys.argv)>1 else 'lean'
with TemporaryDirectory(dir=here) as tmp:
    env=dict(os.environ,LEAN_PATH=tmp,ELAN_TOOLCHAIN='leanprover/lean4:v4.28.0')
    def invoke(*args):
        return subprocess.run([lean,*args],cwd=tmp,env=env,capture_output=True,encoding='utf8')
    version=invoke('--version')
    version.check_returncode()
    print(version.stdout.strip())
    if 'version 4.28.0,' not in version.stdout:raise ValueError('wrong compiler')
    def run(name,code):
        file=name+'.lean'
        (Path(tmp)/file).write_text(code,encoding='ascii')
        return invoke('-j1','-DwarningAsError=true',file)
    ok=run('Cut',src)
    print(ok.stdout+ok.stderr,end='')
    ok.check_returncode()
    for name in ('preserve','pareto','both','prices','lostTies'):
        match=re.search("'Cut."+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",ok.stdout)
        if not match or not set(filter(None,(match[1] or '').split(', ')))<={'propext','Classical.choice','Quot.sound'}:
            raise ValueError(name)
    for name,needle,change in (
        ('FloorGap','max t (loss y) < loss x','loss y < loss x'),
        ('PriceTie','cheaper : Safe eligible keep (fun y x => charge y < charge x)','cheaper : Safe eligible keep (fun y x => charge y <= charge x)')):
        if src.count(needle)!=1:raise ValueError('unexpected source')
        bad=run(name,src.replace(needle,change))
        log=bad.stdout+bad.stderr
        if bad.returncode!=1 or 'error' not in log or ('omega could not prove' if name=='FloorGap' else 'mismatch') not in log.lower():
            raise ValueError(ascii(log))
        print('REJECTED',name)
    print('CUT_OK 5 reports 2 controls')
