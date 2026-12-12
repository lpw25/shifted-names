# Goal families for timing names (run by run.sh): python3 gen.py FAMILY N
import sys
fam, n = sys.argv[1], int(sys.argv[2])
def x(i): return '"x%04d"' % i
hdrA = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Names SingleNames.
Open Scope string_scope.
Section S. Context {T : nat -> Type}.
'''
hdrL = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.
Section S.
'''
hdrC = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names VMap Context Single SingleSubst SingleNames.
From ShiftedNames.Core Require CtxNorm.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.
Section S.
'''
hdrK = hdrC.replace('SingleNames.', 'SingleNames Renaming.')
hdrT = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Tele TeleRel Single SingleSubst SingleNames.
From ShiftedNames.Core Require TeleNorm.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.
Section S.
'''
hdrU = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Names VMap Usage SingleNames.
From ShiftedNames.Core Require UsageNorm.
Open Scope string_scope.
Section S.
'''
hdrR = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames Renaming.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.
Section S.
'''
hdrF = '''From Stdlib Require Import String StrictProp NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames.
From ShiftedNames.Examples Require Import SystemF.
Open Scope string_scope.
Section S.
'''
def lnest(items):
    s = items[0]
    for it in items[1:]: s = '(%s ⨾ %s)' % (s, it)
    return s
def tail(extra=''):
    return f'''{extra}Time names. intros _; exact I.
Time Qed.
End S.
'''
if fam == 'D':
    a = lnest(['⟦ %s := (f %d%%N) ⟧' % (x(i), i) for i in range(1, n+1)])
    print(hdrA + f'Lemma L {{N}} (f : BinNums.N -> T N) (P : adj T N N -> Prop) : P ({a}) -> True.\nProof.\n' + tail())
elif fam == 'PC':
    a = lnest(['⟦ %s := (f %d%%N); %s := (f %d%%N) ⟧' % (x(1), 2*i, x(2), 2*i+1) for i in range(1, n+1)])
    print(hdrA + f'Lemma L {{N}} (f : BinNums.N -> T N) (P : adj T N N -> Prop) : P ({a}) -> True.\nProof.\n' + tail())
elif fam == 'PN':   # an opaque term under a chain of n pairs (payloads shown)
    a = lnest(['⟦ %s := (f %d%%N); %s := (f %d%%N) ⟧' % (x(1), 2*i, x(2), 2*i+1) for i in range(1, n+1)])
    print(hdrL + f'Lemma L (M : tm 0) (f : BinNums.N -> tm 0) (P : tm 0 -> Prop) : P (subst ({a}) M) -> True.\nProof.\n' + tail())
elif fam == 'SN':   # n nested substitutions on an opaque term
    t = 'M'
    for i in range(1, n+1): t = '(subst ⟦ %s := (f %d%%N) ⟧ %s)' % (x(i), i, t)
    print(hdrL + f'Lemma L (M : tm 0) (f : BinNums.N -> tm 0) (P : tm 0 -> Prop) : P {t} -> True.\nProof.\n' + tail())
elif fam == 'VR':   # a variable through a chain of renamings
    a = lnest(['⟦ %s as (fvar %s 0) ⟧' % (x(i), x(i+1)) for i in range(1, n+1)])
    print(hdrL + f'Lemma L (P : tm 0 -> Prop) : P (subst ({a}) (tvar (fvar {x(1)} 0) : tm 0)) -> True.\nProof.\n' + tail())
elif fam == 'VT':   # a variable through a chain of substitutions by variables (converted)
    a = lnest(['⟦ %s := (tvar (fvar %s 0)) ⟧' % (x(i), x(i+1)) for i in range(1, n+1)])
    print(hdrL + f'Lemma L (P : tm 0 -> Prop) : P (subst ({a}) (tvar (fvar {x(1)} 0) : tm 0)) -> True.\nProof.\n' + tail())
elif fam == 'VA':   # a variable through a chain ending in an atom (stuck lookup)
    a = lnest(['⟦ %s := (tvar (fvar %s 0)) ⟧' % (x(i), x(i+1)) for i in range(1, n+1)] + ['s'])
    print(hdrL + f'Lemma L (s : sub 0 0) (P : tm 0 -> Prop) : P (subst ({a}) (tvar (fvar {x(1)} 0) : tm 0)) -> True.\nProof.\n' + tail())
elif fam == 'NS':   # substitutions nested in payloads, depth n
    t = 'u0'
    for i in range(1, n+1): t = '(subst ⟦ %s := %s ⟧ u)' % (x(i), t)
    print(hdrL + f'Lemma L (M u u0 : tm 0) (P : tm 0 -> Prop) : P (subst ⟦ "y" := {t} ⟧ M) -> True.\nProof.\n' + tail())
elif fam == 'MV':   # a term with n variables substituted by an n-entry substitution
    t = '(tconst 0)'
    for i in range(n, 0, -1): t = '(tapp (tvar (fvar %s 0)) %s)' % (x(i), t)
    a = lnest(['⟦ %s := (tconst %d) ⟧' % (x(i), i) for i in range(1, n+1)])
    print(hdrL + f'Lemma L (P : tm 0 -> Prop) : P (subst ({a}) ({t} : tm 0)) -> True.\nProof.\n' + tail('Time cbn. '))
elif fam == 'MO':   # a term with n opaque subterms substituted (n nodes, one adjustment)
    t = '(tconst 0)'
    for i in range(n, 0, -1): t = '(tapp (g %d%%N) %s)' % (i, t)
    a = lnest(['⟦ %s := (tconst %d) ⟧' % (x(i), i) for i in range(1, n+1)])
    print(hdrL + f'Lemma L (g : BinNums.N -> tm 0) (P : tm 0 -> Prop) : P (subst ({a}) ({t} : tm 0)) -> True.\nProof.\n' + tail('Time cbn. '))
elif fam == 'FC':   # System F: n term and n type substitutions alternating on an opaque term (each type substitution commuted inside)
    t = 'M'
    for i in range(1, n+1): t = '(tsubst b%d (subst a%d %s))' % (i, i, t)
    args = ' '.join('(a%d : sub 0 0 0) (b%d : tsub 0 0)' % (i, i) for i in range(1, n+1))
    print(hdrF + f'Lemma L (M : tm 0 0) {args} (P : tm 0 0 -> Prop) : P {t} -> True.\nProof.\n' + tail())
elif fam == 'MB':   # n opaque subterms under n binders, one 3-entry substitution (the lifted adjustments cbn leaves)
    t = '(g _ 0%N)'
    for i in range(n, 0, -1): t = '(tlam (tapp (g _ %d%%N) %s))' % (i, t)
    a = lnest(['⟦ %s := (tconst %d) ⟧' % (x(i), i) for i in range(1, 4)])
    print(hdrL + f'Lemma L (g : forall N, BinNums.N -> tm N) (P : tm 0 -> Prop) : P (subst ({a}) ({t} : tm 0)) -> True.\nProof.\n' + tail('Time cbn. '))

elif fam == 'LE':   # label variables a0..a7, no facts: n entries a(k+1) := a(k), each followed by a weakening of a(k); every look-up keeps a step
    labs = ' '.join('a%d' % k for k in range(8))
    a = lnest(['⟦ a%d := (tvar (fvar a%d 0)) ⟧ ⨾ ⟦ \\ a%d as _ ⟧' % ((i + 1) % 8, i % 8, i % 8) for i in range(n)])
    print(hdrL + f'Lemma L ({labs} : label) (M : tm 0) (P : tm 0 -> Prop) : P (subst ({a}) M) -> True.\nProof.\n' + tail())
elif fam == 'LX':   # label variables, y_i < x: n entries y_i := x, then n weakenings on c_i; every look-up of x keeps the first weakening
    ys = ['y%d' % i for i in range(n)]; cs = ['c%d' % i for i in range(n)]
    a = lnest(['⟦ %s := (tvar (fvar x 0)) ⟧' % y for y in ys] + ['⟦ \\ %s as _ ⟧' % c for c in cs])
    hs = ' '.join('(H%d : label_lt %s x)' % (i, y) for i, y in enumerate(ys))
    print(hdrL + f'Lemma L (x {" ".join(ys)} {" ".join(cs)} : label) {hs} (M : tm 0) (P : tm 0 -> Prop) : P (subst ({a}) M) -> True.\nProof.\n' + tail())

# Contexts, telescopes, relation goals, usage vectors, renamings.
def cchain(base, ents):
    s = base
    for e in ents: s = '%s & %s' % (s, e)
    return s
if fam == 'CX':     # exchange: n entries in descending label order, sorted
    c = cchain('G', ['%s ~ (f %d%%N)' % (x(i), i) for i in range(n, 0, -1)])
    print(hdrC + f'Lemma L (G : ctx (tm 0)) (f : BinNums.N -> tm 0) (P : ctx (tm 0) -> Prop) : P ({c})%ctx -> True.\nProof.\n' + tail())
elif fam == 'CL':   # look-up of the innermost-but-n entry, closed
    c = cchain('G', ['%s ~ (f %d%%N)' % (x(i), i) for i in range(1, n+1)])
    print(hdrC + f'Lemma L (G : ctx (tm 0)) (f : BinNums.N -> tm 0) : has (N := 0) ({c})%ctx (fvar {x(1)} 0) (f 1%N).\nProof.\nTime names.\nTime Qed.\nEnd S.\n')
elif fam == 'TL':   # telescope look-up of the first of n entries
    c = 'G'
    for i in range(1, n+1): c = 'tcons %s %s (f %d%%N)' % (('(%s)' % c) if i > 1 else c, x(i), i)
    print(hdrT + f'Lemma L (G : tele (T := tm)) (f : BinNums.N -> tm 0) (P : option (tm 0) -> Prop) : P (tval ({c}) {x(1)} 0) -> True.\nProof.\n' + tail())
elif fam == 'RW':   # relation goal: σ weakened past n entries
    a = lnest(['σ'] + ['⟦ \\ %s as _ ⟧' % x(i) for i in range(1, n+1)])
    c = cchain('Δ', ['%s ~ (f %d%%N)' % (x(i), i) for i in range(1, n+1)])
    print(hdrK + f'Context (P : ctx (tm 0) -> tm 0 -> tm 0 -> Prop) {{KP : Kit P}}.\nLemma L Γ Δ (σ : sub 0 0) (f : BinNums.N -> tm 0) : σ ∷ Γ ⇒[P] Δ -> {a} ∷ Γ ⇒[P] ({c})%ctx.\nProof.\nintros.\nTime names.\nassumption.\nTime Qed.\nEnd S.\n')
elif fam == 'RB':   # relation goal: σ under n binders
    a = 'σ'
    for i in range(1, n+1): a = '⟦ %s | R \\ %s | R[%s] ⟧' % (x(i), x(i), a)
    c1 = cchain('Γ', ['%s ~ (f %d%%N)' % (x(i), i) for i in range(1, n+1)])
    c2 = cchain('Δ', ['%s ~ (f %d%%N)' % (x(i), i) for i in range(1, n+1)])
    print(hdrK + f'Context (P : ctx (tm 0) -> tm 0 -> tm 0 -> Prop) {{KP : Kit P}}.\nLemma L Γ Δ (σ : sub 0 0) (f : BinNums.N -> tm 0) : σ ∷ Γ ⇒[P] Δ -> {a} ∷ {c1} ⇒[P] ({c2})%ctx.\nProof.\nintros.\nTime names.\nassumption.\nTime Qed.\nEnd S.\n')
elif fam == 'UX':   # usage vectors: n entries in descending against ascending label order
    u1 = 'u'; u2 = 'u'
    for i in range(n, 0, -1): u1 = '(ucons %s %s r)' % (u1, x(i))
    for i in range(1, n+1): u2 = '(ucons %s %s r)' % (u2, x(i))
    print(hdrU + f'Context {{R : Type}} {{RS : PoSemiring R}} {{RL : PoSemiringLaws R}}.\nLemma L (u : use) (r : R) : {u1} = {u2}.\nProof.\nTime names.\nTime Qed.\nEnd S.\n')
elif fam == 'US':   # usage vectors: one atom shifted along each of n labels, summed in two orders
    def sh(i): return '(ucons u %s rzero)' % x(i)
    u1 = sh(1)
    for i in range(2, n+1): u1 = '(uadd %s %s)' % (u1, sh(i))
    u2 = sh(n)
    for i in range(n-1, 0, -1): u2 = '(uadd %s %s)' % (u2, sh(i))
    print(hdrU + f'Context {{R : Type}} {{RS : PoSemiring R}} {{RL : PoSemiringLaws R}}.\nLemma L (u : use) : {u1} = {u2}.\nProof.\nTime names.\nTime Qed.\nEnd S.\n')
elif fam == 'UT':   # usage vectors: one atom's tail along each of n labels, summed in two orders
    def tl(i): return '(utail %s u)' % x(i)
    u1 = tl(1)
    for i in range(2, n+1): u1 = '(uadd %s %s)' % (u1, tl(i))
    u2 = tl(n)
    for i in range(n-1, 0, -1): u2 = '(uadd %s %s)' % (u2, tl(i))
    print(hdrU + f'Context {{R : Type}} {{RS : PoSemiring R}} {{RL : PoSemiringLaws R}}.\nLemma L (u : use) : {u1} = {u2}.\nProof.\nTime names.\nTime Qed.\nEnd S.\n')
elif fam == 'RA':   # RN's renamings written as adjustments
    a = lnest(['⟦ %s \\ %s ⟧' % (x(i), x(i+1)) for i in range(n, 0, -1)])
    print(hdrR + f'Lemma L (M : tm 0) (P : tm 0 -> Prop) : P (subst {a} M) -> True.\nProof.\n' + tail())
elif fam == 'RN':   # a term renamed through n renamings x_i to x_(i+1)
    r = 'identity'
    for i in range(1, n+1): r = '(⟦ %s \\ %s ⟧ ⨾ %s)' % (x(i), x(i+1), r)
    print(hdrR + f'Lemma L (M : tm 0) (P : tm 0 -> Prop) : P (rename {r} M) -> True.\nProof.\n' + tail())
