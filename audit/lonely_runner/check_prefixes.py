"""Integer-only verifier for the finite prefix comparison. Python 3.9+, no packages."""
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Assertions required")
rows=json.loads(Path(__file__).with_name('prefixes.json').read_text())
assert [r[0] for r in rows]==list(range(2,1000))
B=1<<30
A=10**12
def up(a,b):
    return (a+b-1)//b
witnesses=[]
cnt=0
for k,u,jumps in rows:
    n=k+1
    assert type(k)==int and type(u)==int and 0<u<B and len(jumps)==k
    assert n**6*u**n >= B**n
    # power[t]/A bounds q^(-t) from above. partial[t] is their sum from 1 to t.
    power=[A]
    partial=[0]
    for _ in range(k):
        power.append(up(u*power[-1],B))
        partial.append(partial[-1]+power[-1])
    f=[A]
    j=0
    for i,char in enumerate(jumps,1):
        j+=int(char,16)
        assert 0<=j<i
        # sum from i-j to i-1, general component error p(1-p)
        E=partial[i-1]-partial[i-j-1]
        loss=up(2*(n*f[j]+(n-2)*E),n*n)
        f.append(f[-1]-loss)
        assert 0<f[i]<f[i-1]
        cnt+=1
    witnesses.append((f[-1],k))
assert cnt==499499
lo,arg=min(witnesses)
assert lo*10000>18*A
print('PASS k = 2..999,',len(rows),'ratio inequalities and',cnt,'positive comparison steps')
print('Minimum certified lower-density bound',lo,'/',A,'at k =',arg)
assert 600*1000>577*1001
assert 6*5<37
print('PASS tail comparison for k >= 1000, exponent 6 < 37/5')
