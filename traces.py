"""Construct deterministic DIMACS/LRAT challenges. Python 3, no solver.
The preconditions of the generic path lemmas are input clauses. No auxiliary
lemmas are admitted by the checker. All trace additions have positive hints."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

class Proof:
    def __init__(self):
        self.n = 0
        self.base = []
        self.steps = []
        self.rev = defaultdict(list)
        self.units = []
        self.z = self.bit()
        self.given(-self.z)

    def bit(self):
        self.n += 1
        return self.n

    def word(self,w):
        return [self.bit() for _ in range(w)]

    def put(self,cs):
        ref = len(self.base)+len(self.steps)
        if len(cs) < 2:
            self.units.append((ref,cs))
        for x in cs:
            self.rev[x].append((ref,cs))

    def given(self,*xs):
        assert not self.steps
        xs = tuple(dict.fromkeys(xs))
        if not any(-x in xs for x in xs):
            self.base.append(xs)
            self.put(xs)

    def gate(self,f,*xs):
        y = self.bit()
        for row in product((0,1),repeat=len(xs)):
            self.given(*(x if not b else -x for x,b in zip(xs,row)),y if f(*row) else -y)
        return y

    def any(self,xs):
        y = self.bit()
        for x in xs:
            self.given(-x,y)
        self.given(-y,*xs)
        return y

    def equal(self,a,b):
        assert len(a)==len(b)
        for x,y in zip(a,b):
            self.given(x,-y)
            self.given(-x,y)

    def plus(self,a,b):
        assert len(a)==len(b)
        val,carry=[],[self.z]
        for x,y in zip(a,b):
            val.append(self.gate(lambda a,b,c:(a+b+c)%2,x,y,carry[-1]))
            carry.append(self.gate(lambda a,b,c:a+b+c>=2,x,y,carry[-1]))
        return val,carry

    def select(self,y,l,r):
        assert len(l)==len(r)
        out=self.word(len(l))
        for x,t,v in zip(l,r,out):
            self.given(y,-v,x)
            self.given(y,v,-x)
            self.given(-y,-v,t)
            self.given(-y,v,-t)
        return out

    def hints(self,goal):
        seen = set(-x for x in goal)
        queue = list(self.units)
        for x in goal:
            queue.extend(self.rev[x])
        hints=[]
        for ref,cs in queue:
            free = [x for x in cs if -x not in seen]
            if not free:
                return hints+[ref]
            if len(free)==1 and free[0] not in seen:
                seen.add(free[0])
                hints.append(ref)
                queue.extend(self.rev[-free[0]])
        return None

    def show(self,goal,cut=()):
        goal=tuple(dict.fromkeys(goal))
        if any(-x in goal for x in goal):
            return
        h=self.hints(goal)
        if h is None:
            if not cut:
                raise ValueError(('local split insufficient',goal))
            x,*rest=cut
            if x in goal or -x in goal:
                return self.show(goal,rest)
            self.show(goal+(x,),rest)
            self.show(goal+(-x,),rest)
            h=self.hints(goal)
            assert h is not None
        self.steps.append((goal,h))
        self.put(goal)

    def save(self,d,name):
        assert self.steps[-1][0]==()
        with (d/(name+'.cnf')).open('w') as f:
            print('p cnf',self.n,len(self.base),file=f)
            for c in self.base:
                print(*c,0,file=f)
        with (d/(name+'.lrat')).open('w') as f:
            for i,(c,h) in enumerate(self.steps,len(self.base)+1):
                print(i,*c,0,*h,0,file=f)

def assoc(w):
    p=Proof()
    a,b,c=(p.word(w) for _ in range(3))
    ab,lc=p.plus(a,b)
    abc,ld=p.plus(ab,c)
    bc,rc=p.plus(b,c)
    abc2,rd=p.plus(a,bc)
    diff=[p.gate(lambda x,y:x!=y,x,y) for x,y in zip(abc,abc2)]
    p.given(*diff)
    def carries(i):
        return [lc[i],ld[i],rc[i],rd[i]]
    for i in range(w):
        cut=[a[i],b[i],c[i]]+carries(i)
        for bs in product((0,1),repeat=4):
            if sum(bs[:2])!=sum(bs[2:]):
                p.show([v if not q else -v for v,q in zip(carries(i+1),bs)],cut)
        for j in [1,-1]:
            p.show([j*abc[i],-j*abc2[i]],cut)
    for z,x in zip(diff,abc):
        p.show([-z],[x])
    p.show([])
    return p

def pins(w,depth,coordinates):
    p=Proof()
    def arr():
        return [p.word(w) for _ in range(coordinates)]
    def flat(x):
        return sum(x,[])
    v=arr()
    p.given(*flat(v))
    stages=[]
    for _ in range(depth):
        l,r=arr(),arr()
        for a,b,c in zip(v,l,r):
            p.equal(a,p.plus(b,c)[0])
        y=-p.any(flat(l))
        prev=v
        v=[p.select(y,b,c) for b,c in zip(l,r)]
        stages.append((prev,y,v))
    for x in flat(v):
        p.given(-x)
    # If the selected word were zero, all words at the same split
    # would vanish, by a case distinction on the selected branch.
    for prev,y,v in reversed(stages):
        for x in flat(prev):
            p.show([-x],[y])
    p.show([])
    return p

def high(depth,b):
    p=Proof()
    w=b+depth+1
    v=[p.z]*w
    agree=-p.z
    stages=[]
    for k in range(w-1,b,-1):
        l,r=p.word(w),p.word(w)
        s,c=p.plus(l,r)
        p.equal(v,s)
        lh,rh=p.any(l[k:]),p.any(r[k:])
        x=p.bit()
        y=p.gate(lambda a,t,g:(not a) and (t or g),lh,rh,x)
        agree2=p.gate(lambda a,t,g:a and (t==g),agree,x,y)
        nxt=p.select(y,l,r)
        bad=p.any(nxt[k:])
        stages.append((v,l,r,s,c,k,lh,rh,x,y,agree,agree2,nxt,bad))
        v,agree=nxt,agree2
    # Negate the desired conclusion for the one selected terminal.
    p.given(-bad)
    p.given(-agree,*v)
    for v,l,r,s,c,k,lh,rh,x,y,ag,ag2,nxt,bad in stages:
        small=[lh,rh]
        for j in range(k+1,w):
            p.show(small+[-v[j]])
        for j in range(w-1,-1,-1):
            cut=[l[j],r[j],c[j]]
            for z in [c[j],l[j],r[j]]:
                p.show(small+[-z],cut)
        # Selected word small implies both children small.
        for j in range(k,w):
            p.show([bad,-l[j]],[rh,x])
            p.show([bad,-r[j]],[lh,x])
        p.show([bad,-lh])
        p.show([bad,-rh])
        p.show([bad,ag2],[x])
        for z in nxt:
            p.show([bad,-z],[y])
    p.show([])
    return p

def restriction(w,k,b):
    # A word is valid when divisible by 2^b and at most 2^k.
    assert 0<=b<=k and k+2<=w
    p=Proof()
    def both(x,y):
        z=p.bit()
        p.given(-z,x)
        p.given(-z,y)
        p.given(z,-x,-y)
        return z
    def violations(a,j):
        return a[:b]+a[j+1:]+[both(a[j],x) for x in a[b:j]]
    l,r=p.word(w),p.word(w)
    s,c=p.plus(l,r)
    left=violations(l,k)
    y=-p.any(left)
    v=p.select(y,l,r)
    for z in violations(v,k):
        p.given(-z)
    bad=violations(s,k+1)
    p.given(*bad)
    for z in left:
        p.show([-z])
    p.show([y])
    for j in range(w):
        if j<b or j>k:
            p.show([-l[j]])
            p.show([-r[j]])
        elif j<k:
            p.show([-l[k],-l[j]])
            p.show([-r[k],-r[j]])
    for a in (l,r):
        # If one word hits the cap, carries below that column vanish.
        for j in range(b,k):
            p.show([-a[k],-c[j+1]],[l[j],r[j]])
    for z in bad:
        p.show([-z],[l[k],r[k],c[k]])
    p.show([])
    return p

if __name__=='__main__':
    d=Path(sys.argv[1])
    d.mkdir(exist_ok=True)
    for w in [4,8,16]:
        assoc(w).save(d,'assoc'+str(w))
        pins(w,w//2,3).save(d,'pins'+str(w))
        high(w,3).save(d,'path'+str(w))
        restriction(w,w-2,w//4).save(d,'range'+str(w))
