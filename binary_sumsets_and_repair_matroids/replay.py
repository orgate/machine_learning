"""Python 3.10+. Clean project build. No updates or edits to the anchor."""
import os, sys, json, re, subprocess as sp, shutil, tempfile, time, hashlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
g=root/'graphic'
sys.path.insert(0,str(g))
import verify_clean as v
if not __debug__ or sys.version_info<(3,10): sys.exit('Use Python 3.10+ without -O')
rev='c44e0c8ee63ca166450922a373c7409c5d26b00b'
run=Path(tempfile.mkdtemp(prefix='run-',dir=root))
print('Logs',run.name,flush=True)
out=run/'olean'; out.mkdir()
src=run/'source'; src.mkdir()
env=os.environ.copy()
def call(args,cwd=root):
    return sp.check_output(args,cwd=cwd,text=True,env=env).strip()
def check(name,args,cwd=root):
    f=run/(name+'.log')
    p=sp.run(args,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=900)
    f.write_text(p.stdout)
    if p.returncode or re.search(r'\bsorryAx\b|declaration uses .sorry.',p.stdout):
        print(p.stdout[-2000:]); raise RuntimeError(str(f))
    print('OK',name,flush=True)
    return p.stdout
check('fingerprints',[sys.executable,str(g/'verify_clean.py'),str(g),'--checks-only'])
if '--python' in sys.argv:
    for f in sorted((g/'checks').glob('*.py'))+[root/'linear_queries.py',root/'regression.py',root/'exhaustive.py']:
        check(f.stem,[sys.executable,str(f)])
    print('PASS Python only');sys.exit()
anchor=Path(os.getenv('LEAN_ANCHOR') or os.getenv('PNP_LEAN_ANCHOR') or (root/'lean-env' if (root/'lean-env'/'lakefile.toml').is_file() else root.parent/'01_complementary_minor_PIT')).expanduser().resolve()
if '--prepared' in sys.argv:
    # Internal replay on a preassembled Linux mathlib source tree.
    lean=shutil.which('lean')
    assert (anchor/'source-revision').read_text().strip()==rev
else:
    if not (anchor/'lake-manifest.json').is_file():
        sys.exit('No Lake manifest. Set LEAN_ANCHOR to the prepared project described in README.md.')
    manifest=json.loads((anchor/'lake-manifest.json').read_text())
    pkg=next(x for x in manifest['packages'] if x['name']=='mathlib')
    dep=anchor/manifest.get('packagesDir','.lake/packages')/'mathlib'
    assert pkg.get('rev')==rev and call(['git','rev-parse','HEAD'],dep)==rev, 'Wrong mathlib revision'
    assert not call(['git','status','--porcelain','--untracked-files=no'],dep), 'Tracked mathlib changes'
    env.pop('LEAN_PATH',None)
    env['LEAN_PATH']=call(['lake','env','printenv','LEAN_PATH'],anchor)
    lean=str(Path(call(['lake','env','lean','--print-prefix'],anchor))/'bin'/'lean')
    check('Lake',['lake','--version'],anchor)
shutil.copy2(anchor/'lake-manifest.json',run)
ver=check('Lean',[lean,'--version'],anchor)
assert 'version 4.19.0,' in ver,ver
(run/'revision.txt').write_text(rev+'\n')
env['LEAN_PATH']=str(out)+os.pathsep+env['LEAN_PATH']
for f in list((g/'lean').glob('*.lean'))+list((root/'extra').glob('*.lean')):
    shutil.copyfile(f,src/f.name)
    if f.parent==g/'lean': assert v.sha(src/f.name)==v.MANIFEST['lean/'+f.name]
def compile_one(n):
    obj=out/(n+'.olean')
    s=check(n,[lean,'-j2','--root='+str(src),'-o',str(obj),str(src/(n+'.lean'))],anchor)
    assert obj.exists()
    for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s):
        assert set(map(str.strip,a.split(',')))-{''}<=v.ALLOWED,(n,a)
    return s
def audit(n,mods,names):
    (src/(n+'.lean')).write_text(''.join('import '+m+'\n' for m in mods)+''.join('#print axioms '+a+'\n#check '+a+'\n' for a in names))
    s=compile_one(n)
    seen=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",s))
    assert set(names)==seen,(set(names)-seen,seen-set(names))
    print(n,len(seen),'axiom reports verified',flush=True)
pending=list(v.ORDER)+['CosetRepair','StarKernel','GraphicBridge','GraphicMetric',
    'PairSpan','PairForm','PairNormal','PairClassification','PairCost']
assert len(pending)==27 and all((src/(n+'.lean')).is_file() for n in pending)
while pending:
    batch=[n for n in pending if not set(re.findall(r'^import (\w+)',(src/(n+'.lean')).read_text(),re.M)).intersection(pending)]
    assert batch,pending
    with ThreadPoolExecutor(int(env.get('JOBS','2'))) as pool: list(pool.map(compile_one,batch))
    pending=[n for n in pending if n not in batch]
audit('AuditBaseline',['Formalization'],v.AUDITS[:2])
audit('AuditStructural',['CoordinateRank','ProjectedOracle'],v.AUDITS)
audit('AuditCoset',['CosetRepair'],['Portfolio.universalRepair_iff','Portfolio.subgroupRepair_iff'])
audit('AuditStar',['StarKernel'],['Portfolio.'+a for a in ['star_missing','star_radius','star_repairs','rankTwoFormulaStar','holeRepair']])
audit('AuditBridge',['GraphicBridge'],['Paper04.StarModel.'+a for a in ['same_repairs','common_cost','common_residual']])
audit('AuditMetric',['GraphicMetric'],['Paper04.StarModel.'+a for a in ['flip_dist','flip_diff','distance_le','lower_iff','metric_radius','metric_coset']])
audit('AuditPairs',['PairCost'],['BinaryPairs.'+a for a in [
    'cover','polar','symm_form','alt','factor','canonical','separate','normal','hole_test',
    'proper_formula','classification','repair','zero_full','period','coordinate_test','coordinate_cost']])
msg='PASS Binary sumsets: 27 modules, 120 axiom reports across separate imports, including universal rank-two classification.'
(run/'PASS.txt').write_text(msg+'\n');print(msg)
