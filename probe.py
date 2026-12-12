"""Deterministic checks for the scaled transfer. Tiny two-level arithmetic
fixture, not a benchmark of shrinking packet layouts or an EF generator."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import comb
import json

def lifts():
    count=wraps=0
    for q in range(2,17):
        for a in range(q):
            for b in range(q-a):
                def score(k,z):
                    return z if z<=k else k-q
                for l,r in product(range(q),repeat=2):
                    assert score(a,l)+score(b,r)<=score(a+b,(l+r)%q)
                    count+=1
                    wraps+=l+r>=q
    return count,wraps

# Two real slots per full packet. Four wires per call. q is jet length.
q=12
nodes=(-1,1)
alpha=4
p=9
def weight(t,k):
    return sum(F(1,2**q)*comb(q+j-1,j)*(-2*t)**j*F(-t,4)**(k+j)
               for j in range(q-k))
d=max(weight(t,k).denominator.bit_length()-1 for t in nodes for k in range(q))
D=1<<d
def whole(x):
    assert x.denominator==1
    return x.numerator
c={t:tuple(whole(D*weight(t,k)) for k in range(q)) for t in nodes}
def dot(t,v):
    return sum(a*b for a,b in zip(c[t],v))
def mono(t,i):
    return tuple(comb(i,j)*t**(i-j)*alpha**j if j<=i else 0 for j in range(q))
for i in range(2*q):
    assert sum(dot(t,mono(t,i)) for t in nodes)==D*int(i==0)
one=(1,)+(0,)*(q-1)
zero=(0,)*q
def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(j+1)) for j in range(q))
def scale(a,k):
    return tuple(v*k for v in a)
def add(a,b):
    return tuple(u+v for u,v in zip(a,b))
def bit(k,a):
    return a if k else add(one,scale(a,-1))

@lru_cache(None)
def W(t,shift):
    # product over {-2,-1,0,1} except the shift, divided by C'(0)=-2
    r=one
    for j in [-2,-1,0,1]:
        if j!=shift:
            r=mul(r,add(mono(t,1),scale(one,-j)))
    return tuple(whole(F(a,-2)) for a in r)

@lru_cache(None)
def packet(t,g,y,x,u,v):
    # For group g: y is row g, x is column 1-g, u targets g, v leaves g.
    # In this two-slot example each tile is a singleton with index j=0.
    # All higher modes vanish and the first mode is just X_g.
    inside=bit(y,scale(W(t,1-2*g),x))
    coeff=scale(W(t,0),2*y-1) if u else inside
    return coeff if not v or x else zero

bits=tuple(product(range(2),repeat=4))
pair=tuple(product(range(2),repeat=2))

def child_coeff(Y,X):
    # A-to-P1 and B-to-P0 form one switched packet. A-to-P0 and B-to-P1
    # each have their own one-real-slot packet. Pinned coefficients are
    # independent of the outer jet variable and act coefficientwise on it.
    out=0
    for t in nodes:
        local=mul(bit(Y[0],scale(W(t,0),X[0])),bit(Y[3],scale(W(t,0),X[3])))
        cross=zero
        for u,v in pair:
            a=packet(t,0,Y[1],X[2],u,v)
            b=packet(t,1,Y[2],X[1],v,u)
            cross=add(cross,mul(a,b))
        out+=dot(t,mul(local,cross))
    return out

C={(Y,X):child_coeff(Y,X) for Y in bits for X in bits}
assert all(a==D*int(Y==X) for (Y,X),a in C.items())
assert d==34

def child(t,g,beta,Y,inject):
    # The other side has arbitrary packet tables produced at the parent.
    out=zero
    for X in bits:
        k=C[Y,X]
        if not k: continue
        vals=one
        for j in range(2):
            u,v=beta[2*j+g],beta[2*j+1-g]
            vals=mul(vals,packet(t,g,X[j],X[2+j],u,v))
        out=add(out,scale(vals,k))
    # Perturb one child at the highest-weight jet coefficient. The correct
    # error size is divisible by 2^(p+d+d). A one-bit reduction can fail.
    if inject is not None and g==0 and t==1 and beta==(0,0,0,0):
        out=add(out,(0,)*(q-1)+(1<<(p+2*d-inject),))
    return out

def matrix(inject):
    # Parent groups have independent row pins, each child contributes D
    # and the common interpolation numerator supplies another D.
    res={(a,b):0 for a in bits for b in bits}
    for t in nodes:
        for beta in bits:
            l=[child(t,0,beta,a,inject) for a in bits]
            r=[child(t,1,beta,b,None) for b in bits]
            for a,x in zip(bits,l):
                for b,y in zip(bits,r):
                    res[a,b]+=dot(t,mul(x,y))
    return res

def root():
    unit=D**3
    mod=unit*(1<<p)
    target={(a,b):unit*int(a[:2]==b[2:] and b[:2]==a[2:]) for a in bits for b in bits}
    plain=matrix(None)
    assert plain==target
    safe=matrix(0)
    assert any(safe[k]!=v for k,v in target.items())
    assert all((safe[k]-v)%mod==0 for k,v in target.items())
    bad=matrix(1)
    failures=[k for k,v in target.items() if (bad[k]-v)%mod]
    assert failures and all((bad[k]-target[k])%mod==mod//2 for k in failures)
    # Arbitrary signed inputs at the four original two-port vertices.
    for trial in range(19):
        def f(i,a):
            return ((trial+7*i+3)*(a[0]+5*a[1]+2)+i)%13-6
        def A(g,a):
            return f(2*g,a[:2])*f(2*g+1,a[2:])
        z=sum(A(0,a)*A(1,b)*w for (a,b),w in safe.items())
        expected=sum(f(0,x)*f(1,y)*f(2,y)*f(3,x) for x in pair for y in pair)
        assert (z-unit*expected)%mod==0
    return dict(child_basis=len(C),root_basis=len(target),signed_networks=19,
                jet_coefficients=q,loss_bits=d,root_scale_bits=3*d,root_modulus_bits=p+3*d,
                one_bit_short_failures=len(failures),first=failures[0])

# Independent truncation check: distribute products with arbitrary odd
# cofactors, truncate by weight after each group and compare full expansion.
def cut():
    tests=pruned=0
    for p0 in range(1,15):
        for mask in range(64):
            full=1
            part=[(0,1)]
            for i in range(6):
                w=1+(i%3)
                a,b=(-1 if (mask>>i)&1 else 3), (2*i+1)*2**w
                full*=a+b
                pruned+=sum(d0+w>=p0 for d0,v in part)
                part=[(d0+e,v*c0) for d0,v in part for e,c0 in ((0,a),(w,b)) if d0+e<p0]
            assert (sum(v for d0,v in part)-full)%(1<<p0)==0
            tests+=1
    return tests,pruned

if __name__=='__main__':
    print(json.dumps(dict(lifts_and_wraps=lifts(),nested=root(),cuts_and_discards=cut()),sort_keys=True))
