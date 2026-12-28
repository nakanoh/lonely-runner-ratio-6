"""Generate an all-k schedule, using floats only for discovery."""
from math import log, exp
import json
from pathlib import Path
data=[]
for k in range(2,1000):
    n=k+1
    q=exp(6*log(n)/n)
    p=2/n
    rec=[1.]
    u=[q**(-i) for i in range(k+1)]
    j=0
    sched=[]
    def cost(a):
        return rec[a]+(1-p)*(u[i-a]-u[i])*q/(q-1)
    for i in range(1,n):
        while j+1<i and cost(j+1)<cost(j):
            j+=1
        rec.append(rec[-1]-p*cost(j))
        sched.append(j)
    assert rec[-1]>0.0018, (k,rec[-1])
    data.append([k,1+int(2**30/q),''.join(format(y-x,'x') for x,y in zip([0]+sched,sched))])
    assert len(data[-1][-1])==k
Path(__file__).with_name('prefixes.json').write_text('[\n'+',\n'.join(map(json.dumps,data))+'\n]\n')
