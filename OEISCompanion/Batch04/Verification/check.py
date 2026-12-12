"""Validate the source hashes, target list and the dependency reports from Lean."""
from pathlib import Path
import hashlib,json,re,sys
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if not __debug__:
    raise SystemExit('Do not run Python with -O.')
d=Path(__file__).resolve().parents[1]
v=d/'Verification'
meta=json.loads((v/'decls.json').read_text())
items=json.loads((d/'Research/claims.json').read_text())
status=json.loads((v/'status.json').read_text())
assert len({x['original'] for x in items})==len(items)==10
assert len({x['oeis'] for x in items})==6
assert sorted(x['target'] for x in items)==sorted(meta['targets'])
src=(d/'OEIS.lean').read_text()
assert set(meta['targets'])==set(re.findall(r'^#print (\S+)$',src,re.M))
# Compare verbatim targets with the two conclusions. Only whitespace and
# qualification of Filter.atTop differ, in addition to the intended negation.
def normalized(s):
    return ''.join(s.replace('Filter.atTop','atTop').split())
ref=json.loads((v/'asymptotic-statements.json').read_text())
assert ref['definition'] in src.split('namespace OeisA34693\n')[1].split('end OeisA34693')[0]
proof=(d/'Greathouse.lean').read_text()
for statement, orig in ref['types'].items():
    negate=statement=='a_isBigO'
    key=('not_' if negate else '')+statement
    expected=('¬ ('+orig+')' if negate else orig)
    actual=re.search(r'^theorem '+key+r' :(.*?) :=\n',proof,re.S|re.M)[1]
    assert normalized(actual)==normalized(expected),(expected,actual)
ns=meta['names']
assert len(ns)==len(set(ns))
for x in items:
    assert x['status'] in {'partial','proved','refuted'}
    assert (d/x['notes']).is_file()
    assert set(x['lemmas'])<=set(ns), x['original']
assert len([c for c in items if c['status']=='proved'])==1
assert len([c for c in items if c['status']=='refuted'])==1
assert all(not p.is_absolute() for p in [Path(x['notes']) for x in items])
sources=['OEIS','LongGapsBetweenPrimes','Greathouse']
for mod in sources:
    p=d/(mod+'.lean')
    assert digest(p)==status[mod]['source_sha256']
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|extern|opaque|admitAx)\b|decide\s+\+native',p.read_text()),mod
    assert status[mod]['exit_code']==0
    assert digest(v/(mod+'.log'))==status[mod]['log_sha256']
assert status['computations_exit_code']==0
assert digest(v/'computations.log')==status['computations_sha256']
assert len(re.findall('^--- ',(v/'computations.log').read_text(),re.M))==6
src+='\n'+(d/'Greathouse.lean').read_text()
assert ns==re.findall(r'^#print axioms (\S+)$',src,re.M)
assert len(ns)==len(re.findall(r'^(?:private )?(?:theorem|lemma)\s+',src,re.M))
assert 'OeisA34693.a_unbounded' in ns and 'OeisA34693.not_a_isBigO' in ns
if len(sys.argv)>1:
    logs='\n'.join(Path(a).read_text() for a in sys.argv[1:])
else:
    logs='\n'.join((v/(s+'.log')).read_text() for s in sources)
assert not re.search(r'(?:^|\s)(?:error|warning):|sorryAx|ofReduceBool|ofReduceNat|trustCompiler',logs,re.M)
for t in meta['targets']:
    assert 'def '+t+' : Prop :=' in logs,t
allowed={'propext','Classical.choice','Quot.sound'}
used=set()
for name in ns:
    pattern=r"'(?:_private\.[\w.]+?\.\d+\.)?"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    dep=re.findall(pattern,logs)
    assert dep,name
    for group in dep: used.update(a.strip() for a in group.split(',') if a.strip())
assert used<=allowed,used-allowed
print(f'{len(ns)} checked declarations including supporting lemmas. Ten target statements in six sequences.')
print('Axioms in their dependency closures:',', '.join(sorted(used)))
print('No proof placeholders or nonstandard axioms in the audited results.')
