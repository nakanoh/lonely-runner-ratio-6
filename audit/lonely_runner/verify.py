"""Exact independent check of the polynomial and scalar certificates. Python >=3.9, standard library."""
from fractions import Fraction as Q
from math import factorial as fac
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions are required")
cfg = json.loads(Path(__file__).with_name("certificate.json").read_text())
c0 = Q(19,4)
A = 1/c0
# Independently reconstruct the endpoint polynomials from the truncated powers.
# Degree <= j, so comparison at j+1 distinct rational nodes is an identity.
P = [list(map(Q,p)) for p in cfg['endpoint_polynomials_low_to_high_in_u']]
assert len(P) == 5
for j,p in enumerate(P,1):
    assert len(p)==j+1
    for i in range(j+1):
        u = Q(i,40*j)
        a = A-u
        t = 1-(5-j)*a
        assert 0 < t <= 1 and t-(j-1)*a > 0
        exact = 1+sum((-2)**r * (t-(r-1)*a)**r/fac(r) for r in range(1,j+1))
        assert exact == sum(x*u**l for l,x in enumerate(p))
    # Entire interval lower bounds, including the positive first-order term for j=5
    neg = sum(min(Q(0),x)/40**l for l,x in enumerate(p) if l)
    if j<5:
        assert p[0]+neg > 0
        print("F",j,"endpoint >=",p[0]+neg)
    else:
        slope = p[1]+40*neg
        assert slope>Q(4,5) and p[0]==Q(721,12380495)>0
        print("F 5 endpoint >=",p[0],"+",slope,"* u")
# ln 10 in a strictly rational enclosure via geometric tail on exponential series.
low,high = map(Q,cfg["log10_interval"])
def partial_exp(z,n):
    return sum(z**i/fac(i) for i in range(n+1))
assert 0<low<high<3
assert partial_exp(low,12)+low**13/fac(13)/(1-low/14) < 10 < partial_exp(high,12)
print("ln(10) in",low,high)
assert [r["m"] for r in cfg["rows"]]==[3,4,2000]
for row in cfg["rows"]:
    m,B,s,b,c = [Q(row[k]) for k in ("m","B","s","loss_limit","uniform_c")]
    N = 10**int(m)
    L,U = low*m, high*m
    K = c0*L+B
    d = A*B-s
    assert L>2 and B>=0 and s>=0 and 0<=d<=K/40 and (A-Q(1,40))*N>2
    assert c0+B/L<=c
    # Monotonicity of (2+(x+s)/2)*(c0*x+B)*exp(-x) follows term by term for x>2.
    assert (2+(U+s)/2)*(c0*U+B)<b*N
    z=s-b
    ez = 1+z + max(Q(0),z)**2/2
    assert isinstance(ez,Q) and ez>0
    survival = P[-1][0]*K + Q(4,5)*d
    assert survival > 1/ez
    print(f"k >= 10^{m}, B={B}, s={s}, c <= {c}, K E < {1/ez}, K F5(1) >= {survival}, gap > {survival-1/ez}")
# Fixed public thresholds and exact comparison to the stated asymptotic coefficients.
assert [Q(row["uniform_c"]) for row in cfg["rows"]] == [Q(577,100),Q(541,100),Q(19,4)]
assert Q(577,100)<14 and Q(541,100)<11 and c0<Q(100,21)<2*partial_exp(Q(1),4)
print("PASS. Rational certificate only. The general interval argument is in proof.md.")
