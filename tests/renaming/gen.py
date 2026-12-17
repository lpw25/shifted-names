# Random testing of names's completeness on renamings.
#   python3 gen.py SEED EXPRS MAXGOALS > T.v
# Builds random renaming expressions over the atoms r, s : renaming 0 0
# and t : renaming 1 0, evaluates each under 60 random concrete renamings
# for the atoms (a model of the operations below, on variables (label,
# index)), and groups those that agree on every variable tested.  Each
# pair in a group, both sides mentioning an atom, becomes a goal that
# names must prove; a goal it cannot prove prints INCOMPLETE and the
# goal.  run.sh compiles the result.
import random, sys, itertools
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
LABS=['a','b','c']; FRESH=['d','e']
B=None
# semantics: functions on (lab, idx)
def weaken(x): return lambda v: (v[0],v[1]+1) if v[0]==x else v
def open_(x):
    def f(v):
        if v[0] is B: return (x,0) if v[1]==0 else (B,v[1]-1)
        if v[0]==x: return (x,v[1]+1)
        return v
    return f
def close(x):
    def f(v):
        if v[0]==x: return (B,0) if v[1]==0 else (x,v[1]-1)
        if v[0] is B: return (B,v[1]+1)
        return v
    return f
def ren(x,y):
    def f(v):
        if v[0]==x: return (y,0) if v[1]==0 else (x,v[1]-1)
        if v[0]==y: return (y,v[1]+1)
        return v
    return f
def contract(x,w):
    def f(v):
        if v[0]==x: return w if v[1]==0 else (x,v[1]-1)
        return v
    return f
def liftb(r):
    def f(v):
        if v==(B,0): return v
        u = (B,v[1]-1) if v[0] is B else v
        w = r(u)
        return (B,w[1]+1) if w[0] is B else w
    return f
def liftf(x,r):
    def f(v):
        if v==(x,0): return v
        u = (x,v[1]-1) if v[0]==x else v
        w = r(u)
        return (x,w[1]+1) if w[0]==x else w
    return f
def comp(r,s): return lambda v: r(s(v))
# expressions: (rocq string, N, M, semantic-builder(env)->function)
ATOMS={'r':(0,0),'s':(0,0),'t':(1,0)}
def contract_rocq(x,w,N,M):
    # x sent to w = l^j: the full form with j outputs l and a slot l as a
    l,j=w
    lab='·' if l is B else '"%s"'%l
    pos=''.join('%s; '%lab for _ in range(j))
    return '(⟦ "%s" as a; %s%s as a \\ %s%s as a ⟧ : renaming %d %d)'%(x,pos,lab,pos,lab,N,M)
def gen(N,M,d):
    opts=[]
    if N==M: opts += ['id','weaken','rename','contract','liftf','comp']
    if M==N+1: opts += ['weaken_bound','close','comp']
    if N==M+1: opts += ['open','comp']
    if N>=1 and M>=1: opts += ['lift']
    if d<=0: opts=[o for o in opts if o not in ('comp','lift','liftf')] or ['atom']
    for a,(an,am) in ATOMS.items():
        if (an,am)==(N,M): opts += ['atom']*5
    if not opts: opts=['comp']
    o=random.choice(opts)
    x=random.choice(LABS)
    if o=='atom':
        cands=[a for a,t in ATOMS.items() if t==(N,M)]
        if not cands: return gen(N,M,d)
        a=random.choice(cands); return (a, lambda env,a=a: env[a])
    if o=='id': return ('(identity : renaming %d %d)'%(N,M), lambda env: (lambda v: v))
    if o=='weaken': return ('(⟦ \\ "%s" as _ ⟧ : renaming %d %d)'%(x,N,M), lambda env,x=x: weaken(x))
    if o=='weaken_bound': return ('(⟦ \\ · as _ ⟧ : renaming %d %d)'%(N,M), lambda env: (lambda v: (B,v[1]+1) if v[0] is B else v))
    if o=='open': return ('(⟦ · \\ "%s" ⟧ : renaming %d %d)'%(x,N,M), lambda env,x=x: open_(x))
    if o=='close': return ('(⟦ "%s" \\ · ⟧ : renaming %d %d)'%(x,N,M), lambda env,x=x: close(x))
    if o=='rename':
        y=random.choice([l for l in LABS if l!=x]); return ('(⟦ "%s" \\ "%s" ⟧ : renaming %d %d)'%(x,y,N,M), lambda env,x=x,y=y: ren(x,y))
    if o=='contract':
        ws=[(l,j) for l in LABS for j in range(2)]+[(B,i) for i in range(N)]
        w=random.choice(ws); return (contract_rocq(x,w,N,M), lambda env,x=x,w=w: contract(x,w))
    if o=='lift':
        e=gen(N-1,M-1,d-1); return ('(⟦ · | %s ⟧ : renaming %d %d)'%(e[0],N,M), lambda env,e=e: liftb(e[1](env)))
    if o=='liftf':
        e=gen(N,M,d-1); return ('(⟦ "%s" | %s ⟧ : renaming %d %d)'%(x,e[0],N,M), lambda env,e=e,x=x: liftf(x,e[1](env)))
    if o=='comp':
        K=random.choice([k for k in range(3) if abs(k-N)<=1 and abs(k-M)<=1])
        s=gen(N,K,d-1); r=gen(K,M,d-1)
        return ('(%s ⨾ %s)'%(s[0],r[0]), lambda env,r=r,s=s: comp(r[1](env),s[1](env)))
# random concrete renamings for atoms, built from basic ops with fresh labels too
def rand_ren(N,M,d=4):
    L=LABS+FRESH
    def g(N,M,d):
        opts=[]
        if N==M: opts += ['weaken','rename','contract','id']
        if M==N+1: opts += ['wb','close']
        if N==M+1: opts += ['open']
        if d>0: opts += ['comp']*3
        if N>=1 and M>=1 and d>0: opts.append('lift')
        o=random.choice(opts); x=random.choice(L)
        if o=='id': return lambda v: v
        if o=='weaken': return weaken(x)
        if o=='rename': return ren(x,random.choice([l for l in L if l!=x]))
        if o=='contract':
            ws=[(l,j) for l in L for j in range(2)]+[(B,i) for i in range(N)]
            return contract(x,random.choice(ws))
        if o=='wb': return lambda v: (B,v[1]+1) if v[0] is B else v
        if o=='close': return close(x)
        if o=='open': return open_(x)
        if o=='lift': return liftb(g(N-1,M-1,d-1))
        K=random.choice([k for k in range(3) if abs(k-N)<=1 and abs(k-M)<=1]); s=g(N,K,d-1); r=g(K,M,d-1); return comp(r,s)
    return g(N,M,d)
envs=[{a:rand_ren(n,m) for a,(n,m) in ATOMS.items()} for _ in range(60)]
def tests(N): return [(l,j) for l in LABS+FRESH for j in range(7)]+[(B,i) for i in range(N)]
groups={}
for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 4000):
    N,M=random.choice([(0,0),(1,0),(1,1),(0,1)])
    e=gen(N,M,4)
    try:
        fp=tuple(tuple(e[1](env)(v) for v in tests(N)) for env in envs)
    except RecursionError: continue
    groups.setdefault((N,M,fp),set()).add(e[0])
pairs=[]
for (N,M,fp),es in groups.items():
    es=sorted(es,key=len)
    import re as _re
    for e2 in es[1:]:
        if _re.search(r'\b[rst]\b',es[0]) and _re.search(r'\b[rst]\b',e2): pairs.append((N,M,es[0],e2))
random.shuffle(pairs)
print(len(pairs), file=sys.stderr)
out=['From Stdlib Require Import String StrictProp.',
'From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst NamesTac Renaming.',
'From ShiftedNames.Tests Require Import SameForm.','Open Scope string_scope.','Section S.',
'Variables (r s : renaming 0 0) (t : renaming 1 0).']
for k,(N,M,a,b) in enumerate(pairs[:int(sys.argv[3]) if len(sys.argv)>3 else 300]):
    out.append('Goal (%s : renaming %d %d) = %s.\nProof. first [names; same_form | match goal with |- ?g => idtac "INCOMPLETE %d" g end; admit]. Admitted.'%(a,N,M,b,k))
out.append('End S.')
print('\n'.join(out))
