"""Fresh build and transitive axiom inventory. Run from run_mathlib.sh."""
import os,sys,re,subprocess,tempfile,shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from paper_check import audit
from contextlib import redirect_stdout
root=Path(__file__).resolve().parent
files={p.stem:p for p in (root/'advanced').glob('*.lean')}
names=[]
deps={}
for mod,p in sorted(files.items()):
    text=p.read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|ofReduceBool)\b',text):
        sys.exit(f'Review {mod}')
    deps[mod]={m for m in re.findall(r'^import (\S+)',text,re.M) if not m.startswith('Mathlib.')}
    for line in text.splitlines():
        if line.startswith('namespace '): ns=line.split()[1]
        if line.startswith('theorem '): names.append(ns+'.'+line.split()[1])
required={'jacobi','uniform','selector_inverse','sharp_matrix','subdivision','quadratic',
          'quadratic_dimension','exclusion','matching_sharp','lc_gen_pull','lc_static_iff','lc_complete','lc_gap','lc_orbit'}
assert {'BooleanMinors.'+n for n in required} <= set(names)
assert len(set(names))==len(names)
assert set(names)==set((root/'advanced-names.txt').read_text().split())
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    for p in files.values():shutil.copyfile(p,path/p.name)
    shutil.copyfile(root/'lean-toolchain',path/'lean-toolchain')
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'])
    def compile_one(mod):
        print('Building',mod,flush=True)
        subprocess.run(['lean','-s','65536','-DautoImplicit=false','-o',mod+'.olean',mod+'.lean'],
                       cwd=tmp,env=env,check=True)
    built=set()
    with ThreadPoolExecutor(int(os.getenv('LEAN_JOBS','2'))) as pool:
        while built!=set(files):
            ready=sorted(m for m in files if m not in built and deps[m]<=built)
            if not ready:sys.exit('Unresolved imports '+str(set(files)-built))
            list(pool.map(compile_one,ready))
            built.update(ready)
    (path/'AllResults.lean').write_text(''.join('import '+m+'\n' for m in sorted(files)))
    compile_one('AllResults')
    with (path/'Audit.lean').open('w') as out,redirect_stdout(out): audit('AllResults',names)
    run=subprocess.run(['lean','-s','65536','Audit.lean'],cwd=tmp,env=env,text=True,stdout=subprocess.PIPE)
    print(run.stdout)
    run.check_returncode()
    seen=set()
    for line in run.stdout.splitlines():
        m=re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
        if not m:continue
        assert m[1] not in seen
        seen.add(m[1])
        if m[3]:assert set(m[3].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
    assert seen==set(names),seen.symmetric_difference(names)
    print('Strict Mathlib audit passed:',len(seen),'theorems in',len(files),'modules')
