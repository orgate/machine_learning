#!/usr/bin/env python3
"""Paper 04 clean audit: no prior project oleans reused, no source edits.
Run from any location: python3 verify_clean.py /path/to/04_graphic_repair_matroids
"""
import argparse, hashlib, os, re, shutil, signal, subprocess, sys, time
from datetime import datetime
from pathlib import Path
MANIFEST = {'lean/CoordinateAugment.lean': '6b35803d95f611f37c79161c5ce83105ee950f220b18441a2ad662d4b3ac9861', 'lean/CoordinateRank.lean': 'c4eaa9e5c0750fa56bd55b4b97fdf68f938e769b072748e39ab18c73b2ae31ea', 'lean/ForestRank.lean': 'fee28348f4bbbc3036c77702147f87d9869ec2bfa9d6b198cd506b0a03d584ba', 'lean/Formalization.lean': '53ec51b39d8b8ef5d3b523a57394a7bf4d339ecbd64416920cc4f12cbc55b824', 'lean/GraphicIncidence.lean': '9b0f5df52cf73fbe9aef0eb80e69978d592ec80eeb349c4346771dc1792b9c67', 'lean/OccurrenceRank.lean': 'f59ba457555a66fce29413140ddb84a05f9f925bc0ccb37d0561004cbf83eac2', 'lean/Paper04Main.lean': '7279c4891f8b129aeb8405cfa5576fb52c099b6ac3956dd896c4ab1e7b0624a8', 'lean/ParityCover.lean': '3558771d14aabc72ddd753fb5ee96cae6ed6df741c09d3f610a77f521145a4f9', 'lean/PartitionCertificate.lean': '868d2933fdebfe9f012f96ad2b5e5a14ddb080ddcd51ad68b56b964c55da4400', 'lean/ProjectedOracle.lean': 'f4de2c8df71a2e5f5b406f87565f4df361911020226333eee3c2d383b346089b', 'lean/ProjectedRank.lean': '3504fee56609a6d677940996cbd5969b8b59280f1b762e42fb7c6da27a291cc5', 'lean/RadoRank.lean': '7cb37747f1830559d998c025a383f2a4ee6756671a959dcf138133a053428025', 'lean/RankClosure.lean': '7dca28b3bcd4f68220d16dfd5dd3d3bc27d11d3758db9a8f69038cdecd63f91a', 'lean/RepairRank.lean': '46c674ac6644cfb30987401ac2a9fb80bd25012150bba8dc181a6517beb627c3', 'lean/StarCompletion.lean': '9aed3f4bc1a237a0d1798e18bf46084e2968a5b4a7b4bd64ed367df737ca7484', 'lean/StarTight.lean': '15f19b235d07b2b5ee2c4874fca56787a53104e2ee1abaffebb9d0f312a9a95d', 'lean/TransversalCompletion.lean': '26a138078a91684d5eacce7b8ca325db2251484b777aa4c514a5cc8c986fd08b', 'lean/TransversalModel.lean': 'ca58a60cbaa9c6fae2ae84360e96d90c71ff3904cd8f15883befedd09d4ba2a5', 'checks/construct_deepest.py': 'e94cf5813fe91d351fdfa1d7ea511d980fbf654d260d87b6cce749f31531230b', 'checks/deepest_holes.py': '86d61328cd52561caa37f0193fee1db24b7535e035695ad2fcbe01607352424f', 'checks/graphic_incidence.py': 'b45a2c8957975015a72f6ee0258038e89c16a8f58fb52b66bde03c84f92b2f26', 'checks/orbit_completion.py': '5c170d6d988ea4b7148c68f2dc62d9cab016bb6127ddeb435f95f95543839642', 'checks/partition_certificates.py': 'c571a24a40a0112115788e1130c985c79e305b32818a36ea7d90bbe0d14b3b5e'}
ORDER = ['Formalization', 'ParityCover', 'GraphicIncidence', 'RepairRank', 'ProjectedRank', 'ForestRank', 'TransversalModel', 'PartitionCertificate', 'Paper04Main', 'RankClosure', 'OccurrenceRank', 'TransversalCompletion', 'RadoRank', 'StarCompletion', 'CoordinateAugment', 'StarTight', 'CoordinateRank', 'ProjectedOracle']
AUDITS = ['GraphicRepair.parity_mismatch', 'GraphicRepair.repair_lower_bound', 'GraphicRepair.parity_selected', 'GraphicRepair.onePer_universal', 'GraphicRepair.minimum_repairs_iff', 'GraphicRepair.universal_iff', 'GraphicRepair.monotone_cost_certificate', 'GraphicRepair.deep_iff_commonOdd', 'GraphicRepair.radius_certificate', 'GraphicRepair.period_iff_commonZero', 'GraphicRepair.deepest_coset', 'GraphicRepair.free_coordinates_certificate', 'GraphicIncidence.connected_link', 'GraphicIncidence.edgeSum_even', 'GraphicIncidence.link_decomposition', 'GraphicIncidence.even_edgeSum', 'GraphicIncidence.edgeSum_iff_blockParity', 'GraphicIncidence.edgeSum_iff_span', 'GraphicIncidence.representative_eq_iff', 'GraphicIncidence.span_iff_graph_parity', 'GraphicIncidence.fiber_iff_component', 'Paper04.RankModel.extend_aux', 'Paper04.RankModel.indep_subset', 'Paper04.RankModel.residual_rank', 'Paper04.RankModel.basis_exchange', 'Paper04.RankModel.contract', 'Paper04.projected_dimension', 'Paper04.projected_rank_test', 'Paper04.affine_kernel_transfer', 'Paper04.query_budget', 'Paper04.blockMap_surjective', 'Paper04.block_kernel_codimension', 'Paper04.graph_span_eq_kernel', 'Paper04.graph_rank_count', 'Paper04.StarModel.Selection.edgeVectors_eq', 'Paper04.StarModel.Selection.span_reachable', 'Paper04.StarModel.reachable_iff_maximum_span', 'Paper04.PartitionWitness.unhit_block', 'Paper04.PartitionWitness.partition_lower_bound', 'Paper04.StarModel.maximum_blocks_card', 'Paper04.StarModel.reachable_iff_blocks', 'Paper04.StarModel.commonOdd_from_partition', 'Paper04.StarModel.deepest_hole_coset', 'Paper04.StarModel.radius_certificate_graphic', 'Paper04.StarModel.residual_radius_graphic', 'Paper04.StarModel.universal_graphic', 'Paper04.StarModel.monotone_graphic', 'Paper04.RankModel.submodular', 'Paper04.RankModel.closes_sdiff', 'Paper04.RankModel.dominates_trans', 'Paper04.OccurrenceRank.model', 'Paper04.OccurrenceRank.indep_iff', 'Paper04.OccurrenceRank.dominates_iff', 'Paper04.TransversalCompletion.completion_and_tight', 'Paper04.TransversalCompletion.tight_of_localMax', 'Paper04.RadoRank.rho_tight', 'Paper04.RadoRank.rho_submod', 'Paper04.RadoRank.model', 'Paper04.StarModel.completion_proof', 'Paper04.StarModel.maximum_exists', 'Paper04.StarModel.coords_reachable_iff', 'Paper04.StarModel.coords_univ_reachable', 'Paper04.StarModel.commonOdd_exists', 'Paper04.StarModel.deepestTarget_commonOdd', 'Paper04.StarModel.unconditional_radius', 'Paper04.StarModel.unconditional_coset', 'Paper04.StarModel.unconditional_universal', 'Paper04.StarModel.unconditional_monotone', 'Paper04.StarModel.coords_good_iff', 'Paper04.StarModel.coordRho_eq_max', 'Paper04.StarModel.universal_iff_coord_full', 'Paper04.StarModel.repairRank', 'Paper04.StarModel.repair_basis_iff', 'Paper04.StarModel.unconditional_residual', 'Paper04.StarModel.projected_attains', 'Paper04.StarModel.period_iff_projected_rank', 'Paper04.StarModel.period_iff_max_spans', 'Paper04.StarModel.max_rank_count', 'Paper04.StarModel.repairRank_eq', 'Paper04.StarModel.repairRank_full', 'Paper04.StarModel.maximum_tight_colors', 'Paper04.StarModel.partitionOf_tight', 'GraphicRepair.repair_contains_onePer', 'GraphicRepair.repair_dominates', 'Paper04.StarModel.projected_upper', 'Paper04.StarModel.maxBlocks_parity']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo', type=Path)
    ap.add_argument('--seconds', type=int, default=180)
    ap.add_argument('--checks-only', action='store_true', help='check hashes only')
    args = ap.parse_args()
    if args.seconds < 1: ap.error('seconds must be positive')
    repo = args.repo.resolve()
    for rel, digest in MANIFEST.items():
        f = repo / rel
        if not f.is_file() or sha(f) != digest:
            ap.error('Missing or changed file: '+str(f)+'; no source files modified')
    print(f'PASS source fingerprints: {len(MANIFEST)} files', flush=True)
    if args.checks_only: return 0
    anchor = Path(os.getenv('LEAN_ANCHOR') or os.getenv('PNP_LEAN_ANCHOR') or (repo.parent/'lean-env' if (repo.parent/'lean-env'/'lakefile.toml').is_file() else repo.parent.parent/'01_complementary_minor_PIT')).expanduser().resolve()
    if not shutil.which('lake') or not (anchor/'lake-manifest.json').is_file():
        ap.error('Missing lake or mathlib anchor: '+str(anchor))
    run = repo/'checks'/('clean_audit_'+datetime.now().strftime('%Y%m%d_%H%M%S_%f'))
    src = run/'source'; out = run/'olean'; src.mkdir(parents=True); out.mkdir()
    report = run/'report.txt'
    def say(s):
        print(s, flush=True)
        with report.open('a', encoding='utf-8') as f: f.write(s+'\n')
    say('Clean audit: '+str(run))
    say('Anchor: '+str(anchor))
    for rel,digest in MANIFEST.items():
        f=repo/rel
        target = src/Path(rel).name
        shutil.copy2(f,target)
        if sha(target)!=digest: raise RuntimeError('Snapshot hash mismatch: '+str(f))
        say('SHA256 '+rel+' '+digest)
    def execute(name, command, cwd, cap):
        log=run/(name+'.log'); start=time.monotonic(); last=0; timed=False
        say('START '+name)
        with log.open('wb') as f:
            proc=subprocess.Popen(command,cwd=cwd,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
            try:
                while proc.poll() is None:
                    elapsed=time.monotonic()-start
                    if elapsed >= cap: timed=True; break
                    if elapsed-last>=10:
                        say(f'  {name}: {int(elapsed)}s; {log.stat().st_size} bytes'); last=elapsed
                    time.sleep(.2)
            finally:
                if proc.poll() is None:
                    try: os.killpg(proc.pid,signal.SIGTERM)
                    except ProcessLookupError: pass
                    try: proc.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        try: os.killpg(proc.pid,signal.SIGKILL)
                        except ProcessLookupError: pass
                        proc.wait()
        text=log.read_text(encoding='utf-8',errors='replace')
        status='TIMEOUT' if timed else 'FAIL' if proc.returncode else 'PASS'
        if re.search(r'\bsorryAx\b|declaration uses .sorry.',text): status='FAIL'
        for raw in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text):
            if set(x.strip() for x in raw.split(',') if x.strip())-ALLOWED: status='FAIL'
        say(f'{status} {name}: {time.monotonic()-start:.1f}s; exit={proc.returncode}')
        if text: say(text.rstrip())
        return status,text
    version,ver=execute('LeanVersion',['lake','env','lean','--version'],anchor,30)
    if version!='PASS' or 'version 4.19.0' not in ver:
        say('FAIL: expected Lean 4.19.0'); return 1
    # Preserve dependency metadata for reproducibility. No lake update.
    shutil.copy2(anchor/'lake-manifest.json',run/'lake-manifest.json')
    if (anchor/'lean-toolchain').is_file(): shutil.copy2(anchor/'lean-toolchain',run/'lean-toolchain')
    results={}
    for name in ['deepest_holes','construct_deepest','graphic_incidence','partition_certificates','orbit_completion']:
        results['Python '+name]=execute('Python_'+name,[sys.executable,str(src/(name+'.py'))],repo,args.seconds)[0]
    def lean(name):
        cmd=['lake','env','bash','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"','_',str(out),'--root='+str(src),'-o',str(out/(name+'.olean')),str(src/(name+'.lean'))]
        status,text=execute(name,cmd,anchor,args.seconds)
        if status=='PASS' and not (out/(name+'.olean')).is_file(): status='FAIL'
        if status!='PASS': (out/(name+'.olean')).unlink(missing_ok=True)
        return status,text
    for name in ORDER:
        deps=re.findall(r'^import (\w+)',(src/(name+'.lean')).read_text(),re.M)
        if any(dep in ORDER and results.get(dep)!='PASS' for dep in deps):
            results[name]='BLOCKED'; say('BLOCKED '+name); continue
        results[name]=lean(name)[0]
    if all(results.get(name)=='PASS' for name in ORDER):
        for name, imports, decls in [('AuditBaseline', ['Formalization'], AUDITS[:2]), ('AuditStructural', ['CoordinateRank', 'ProjectedOracle'], AUDITS)]:
            audit=src/(name+'.lean')
            audit.write_text('\n'.join('import '+m for m in imports)+'\n'+'\n'.join('#print axioms '+a for a in decls)+'\n'+'\n'.join('#check '+a for a in decls)+'\n',encoding='utf-8')
            status,text=lean(name)
            seen=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",text))
            missing=set(decls)-seen
            if missing: status='FAIL'; say('Missing audit output: '+', '.join(sorted(missing)))
            results[name]=status
    else:
        results['AuditBaseline']=results['AuditStructural']='BLOCKED'
    say('\nFINAL STATUS')
    for name,status in results.items(): say(status+' '+name)
    ok=all(s=='PASS' for s in results.values())
    say('PASS CLEAN STRUCTURAL AUDIT' if ok else 'CLEAN AUDIT INCOMPLETE')
    say('Publication HOLD: novelty, manuscript alignment, executable complexity proof and author review remain separate.')
    say('Report: '+str(report))
    return 0 if ok else 1

if __name__=='__main__': sys.exit(main())
