#!/usr/bin/env python3
"""Integer interval certificate for original k=3,L=7,M=10 first cell.
Arithmetic uses endpoints on the grid 2^-112 Z. Logs are enclosed by
an atanh series with rational remainder; square roots by integer isqrt.
No floating point is used to decide an inequality.
"""
from fractions import Fraction as F
from math import comb, factorial, prod, isqrt, gcd
from collections import defaultdict, Counter
from bisect import bisect_left, bisect_right
from itertools import product
from pathlib import Path
import json,sys
S=1<<112; Z=(0,0); U=(S,S); count=Counter()
def ck(v,k):
    if not v:raise AssertionError(k)
    count[k]+=1
def ceil(a,b):return -((-a)//b)
def rat(x):
    x=F(x); n=x.numerator*S; d=x.denominator; return n//d,ceil(n,d)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def scale(a,n):return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)
def div(a,n):return a[0]//n,ceil(a[1],n)
def mul(a,b):
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return min(v)//S,ceil(max(v),S)
def sq(a):
    l=0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2);return l//S,ceil(max(a[0]**2,a[1]**2),S)
def sqrt_rat(n,d):
    q=isqrt((S*S*n)//d);return q,q+1
def logseries(n,d):
    # log((1+z)/(1-z)), 0<=z<=1/3. 40 terms, explicit tail.
    z=rat(F(n,d));z2=mul(z,z);p=z;s=Z
    for j in range(40):s=add(s,div(scale(p,2),2*j+1));p=mul(p,z2)
    return s[0],s[1]+rat(F(9,4*81*3**81))[1]
L2=logseries(1,3)
def logprime(n):
    k=n.bit_length()-1;v=1<<k;return add(scale(L2,k),logseries(n-v,n+v))
def sieve(nmax):
    sp=[0]*(nmax+1);mu=[0]*(nmax+1);mu[1]=1;logs=[Z]*(nmax+1);pr=[]
    for n in range(2,nmax+1):
        if not sp[n]:sp[n]=n;pr.append(n);mu[n]=-1;logs[n]=logprime(n)
        else:
            p=sp[n];v=n//p;mu[n]=0 if v%p==0 else -mu[v];logs[n]=add(logs[p],logs[v])
        for p in pr:
            if p>sp[n] or p*n>nmax:break
            sp[p*n]=p
    return mu,logs,pr
def trialmu(n):
    a=1;p=2
    while p*p<=n:
        if n%p==0:
            n//=p;a=-a
            if n%p==0:return 0
        p+=1
    return -a if n>1 else a
class Kernel:
    def __init__(self):
        widths=[F(4,5)]*6+[F(1,80)]*4;d=len(widths)-1;sh={F(0):1}
        for w in widths:
            nxt=defaultdict(int)
            for a,c in sh.items():nxt[a]+=c;nxt[a+w]-=c
            sh=dict(nxt)
        knots=sorted(sh);self.kn=[rat(a) for a in knots];self.low=[v[0] for v in self.kn];self.high=[v[1] for v in self.kn]
        self.pol=[];B=[F(0)]*(d+1);den=factorial(d)*prod(widths)
        for a in knots[:-1]:
            for j in range(d+1):B[j]+=F(sh[a])/den*comb(d,j)*(-a)**(d-j)
            P=[B[j]/4+(j+1)*B[j+1] if j<d else B[j]/4 for j in range(d+1)]
            for j in range(d-1):P[j]+=(j+1)*(j+2)*B[j+2]
            self.pol.append([rat(c) for c in P])
    def val(self,t,root):
        if t[1]<=0 or t[0]>=self.high[-1]:return Z
        start=max(0,bisect_left(self.high,t[0])-1);end=min(len(self.pol)-1,bisect_right(self.low,t[1])-1)
        vals=[Z] if t[0]<=0 or t[1]>=self.low[-1] else []
        for j in range(start,end+1):
            v=Z
            for c in reversed(self.pol[j]):v=add(mul(v,t),c)
            vals.append(neg(mul(root,v)))
        return min(v[0] for v in vals),max(v[1] for v in vals)
def cutoff(x,logs,L=7):
    ll=sq(logs[2*x]);rhs=x**(2*L-1)*S;lo,hi=0,x+1
    while hi-lo>1:
        m=(lo+hi)//2;p=m**(2*L)
        if p*ll[1]<=rhs:lo=m
        elif p*ll[0]>rhs:hi=m
        else:raise ArithmeticError('ambiguous cutoff')
    ck(lo**(2*L)*ll[1]<=rhs<(lo+1)**(2*L)*ll[0],'cutoff certified');return lo
def display(a,d=1):
    v=10**12;l=(a[0]*v)//(S*d);h=ceil(a[1]*v,S*d)
    def fmt(n):return ('-' if n<0 else '')+str(abs(n)//v)+'.'+str(abs(n)%v).zfill(12)
    return [fmt(l),fmt(h)]
r=sqrt_rat(3,5);nodes=[div(sub(U,r),2),rat(F(1,2)),div(add(U,r),2)];xs=[]
for t in nodes:
    w=add(U,scale(t,4095));ck(w[0]//S==w[1]//S,'integer Gauss node');xs.append(w[0]//S)
ck(xs==[462,2048,3634],'original first cell');print('xs',xs,flush=True)
mu,logs,pr=sieve(128*max(xs));K=Kernel()
for n in range(1,4097):ck(mu[n]==trialmu(n),'trial factorization')
for r in range(1,50):
    for s in range(r+1,50):
        if gcd(r,s)!=1:continue
        for m in range(1,50):ck(mu[r*m]*mu[s*m]==mu[r]*mu[s]*mu[m]**2*(gcd(m,r*s)==1),'gcd identity')
for a in product(range(-2,3),repeat=4):
    d=sum(v*v for v in a);r=sum(a);A=sum(abs(v) for v in a)
    p=sum(2*a[i]*a[j] for i in range(4) for j in range(i+1,4) if a[i]*a[j]>0);m=-sum(2*a[i]*a[j] for i in range(4) for j in range(i+1,4) if a[i]*a[j]<0)
    ck(2*p==A*A+r*r-2*d and 2*m==A*A-r*r,'signed masses identity')
for ps in [(2,),(2,3),(2,3,5),(2,3,5,7)]:
    q={(1,1):F(1)}
    for p in ps:
        nq={}
        for (r,s),v in q.items():nq[r,s]=v;nq[r*p,s]=-v*F(p,p+1);nq[r,s*p]=-v*F(p,p+1)
        q=nq
    for (r,s),v in q.items():ck(gcd(r,s)==1 and v==mu[r]*mu[s]*prod((F(p,p+1) for p in ps if r*s%p==0),start=F(1)),'finite Euler coefficient')
rows=[];cum=Z;W=0
for x in xs:
    cap=128*x;D=cutoff(x,logs);kv=[Z]*(cap+1)
    for n in range(x+1,cap+1):kv[n]=K.val(sub(logs[n],logs[x]),sqrt_rat(x,n))
    R=Z;diag=Z
    for d in range(D+1,cap//2+1):
        if not mu[d]:continue
        q=Z
        for m in range(2,cap//d+1):
            if kv[d*m]!=Z:q=add(q,mul(logs[m],kv[d*m]))
        a=scale(q,mu[d]);R=add(R,a);diag=add(diag,sq(a))
    E=sq(R);C=sub(E,diag);cum=add(cum,C);W+=x
    ck(C[1]<0,'individual sign certified');ck(cum[1]<0,'cumulative sign certified')
    row={'x':x,'D':D,'R':display(R),'diag_over_x':display(diag,x),'cross_over_x':display(C,x),'cumulative_cross_over_W':display(cum,W)};rows.append(row);print(row,flush=True)
result={'python':sys.version,'bits':112,'log_terms':40,'k':3,'L':7,'M':10,'counts':dict(count),'total':sum(count.values()),'samples':rows,'scope':'Finite exact integer interval certification only.'}
Path(__file__).with_name('exact_certificate.json').write_text(json.dumps(result,indent=2),encoding='utf-8');print(json.dumps(result,indent=2))
