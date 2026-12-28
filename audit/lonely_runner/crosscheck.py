"""Independent finite prefix audit using rational intervals with a different scale."""
import json, pathlib
if not __debug__: raise RuntimeError('Enable assertions')
D=10**18
rows=json.loads(pathlib.Path(__file__).with_name('prefixes.json').read_text())
total=0
best=D
for k,(key,u,code) in enumerate(rows,2):
    assert k==key and len(code)==k
    n=k+1
    # Separate lower bracket on the speed ratio, reciprocal rounded up.
    # No reliance on the 30-bit figures in the schedule.
    l,r=D,10*D
    target=D**n*n**6
    while r-l>1:
        t=(l+r)//2
        if t**n<=target:l=t
        else:r=t
    assert l**n<=target<r**n
    # g(j,i) = sum over the first j speeds in units of speed i.
    # Update from the preceding row by dividing by q and then adding
    # powers for all indices newly entering the prefix.
    x=[D]
    for i in range(k):x.append((x[-1]*D+l-1)//l)
    f=[D]
    past=g=0
    for i,inc in enumerate(code,1):
        curr=past+int(inc,16)
        assert 0<=past<=curr<i
        g=(g*D+l-1)//l+sum(x[i-j] for j in range(past+1,curr+1))
        past=curr
        a=(f[-1]*n*n-2*n*f[curr]-2*(n-2)*g)//(n*n)
        assert 0<a<f[-1]
        f.append(a)
        total+=1
    if a<best:best,where=a,k
assert total==499499 and best*10000>18*D
print('PASS independent recurrence with direct power bracketing',total,'steps')
print('Minimum ending lower bound',best,'/',D,'at k =',where)
