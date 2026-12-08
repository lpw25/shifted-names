# Statements whose substitutions' instances are found by type class
# search (run by run.sh).
#   python3 gen.py syn S              a syntax of S sorts (module SynS)
#   python3 gen.py stmt S FAM n R M   R definitions, each with n
#                                     substitutions; M = named | search
# Sort i's family t<i> has the scopes of sorts 0..i: a variable of sort
# i, a binder of each sort j <= i, a subterm of each sort j < i, and a
# pair of its own terms.  FAM: OWN (the last sort's own substitution,
# Subst), ON (sort 0's in the last sort's family, SubstOn), MIX (the two
# alternating).
import sys

def ns(i, pre='N'): return ' '.join('%s%d' % (pre, k) for k in range(i + 1))
def fam(i, last=None):
    # t<i> at N0..Ni, the scope of sort [last] replaced
    args = ['N%d' % k for k in range(i + 1)]
    if last is not None: args[last] = last_name(last)
    return '(t%d %s)' % (i, ' '.join(args))
def last_name(k): return 'K%d' % k

def syn(S):
    out = ['''From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
Import ListNotations.
''']
    for i in range(S):
        out.append('Inductive t%d (%s : nat) : Type :=' % (i, ns(i)))
        out.append('| v%d (v : var N%d)' % (i, i))
        for j in range(i + 1):
            args = ['N%d' % k for k in range(i + 1)]; args[j] = '(S N%d)' % j
            out.append('| b%d_%d (b : t%d %s)' % (i, j, i, ' '.join(args)))
        for j in range(i):
            out.append('| s%d_%d (u : t%d %s) (w : t%d %s)' % (i, j, j, ns(j), i, ns(i)))
        out.append('| a%d (u w : t%d %s).' % (i, i, ns(i)))
        imp = '{%s}' % ns(i)
        out.append('Arguments v%d %s v.' % (i, imp))
        for j in range(i + 1): out.append('Arguments b%d_%d %s b.' % (i, j, imp))
        for j in range(i): out.append('Arguments s%d_%d %s u w.' % (i, j, imp))
        out.append('Arguments a%d %s u w.' % (i, imp))
        out.append('Definition t%d_s : fam %d := mkfam [%s] t%d.\n' % (i, S, '; '.join(str(k) for k in range(i + 1)), i))
    out.append('Definition sig := [%s].\n' % '; '.join('t%d_s' % i for i in range(S)))
    for i in range(S):
        res = ' '.join('(first %s)' % ('(second ' * k + 'L' + ')' * k) for k in range(i + 1))
        kw = 'Fixpoint'
        out.append('%s kl%d [g K L] (f : sub sig t%d_s g K L) (t : t%d @ K) : t%d %s :=' % (kw, i, i, i, i, res))
        out.append('  match t with')
        out.append('  | v%d v => at_var %d f v%d v' % (i, i, i))
        for j in range(i + 1): out.append('  | b%d_%d b => b%d_%d (kl%d (up %d f) b)' % (i, j, i, j, i, j))
        for j in range(i): out.append('  | s%d_%d u w => s%d_%d (on f kl%d u) (kl%d f w)' % (i, j, i, j, j, i))
        out.append('  | a%d u w => a%d (kl%d f u) (kl%d f w)' % (i, i, i, i))
        out.append('  end.\n')
    ks = 'tt'
    for i in reversed(range(S)): ks = 'pair kl%d %s' % (i, ks) if ks == 'tt' else 'pair kl%d (%s)' % (i, ks)
    out.append('Definition ks : klts sig sig := %s.' % ks)
    cs = 'tt'
    for i in reversed(range(S)):
        cs = '@pair (ctor t%d_s %d) %s (fun K v => v%d v) %s' % (i, i, 'unit' if cs == 'tt' else '_', i, cs if cs == 'tt' else '(%s)' % cs)
    out.append('Definition cs : ctors sig 0 := %s.\n' % cs)
    out.append('#[export] Instance syn : Syn sig ks cs.\nProof. kleisli_syntax. Qed.')
    return '\n'.join(out)

def stmt(S, famk, n, R, mode):
    top = S - 1
    out = ['''From ShiftedNames.Core Require Import Adjustment Indexed Names Single SingleSubst NamesLaws SingleNames.
From Bench Require Import Syn%d.
''' % S]
    if mode == 'named':
        for i in range(S):
            o = ' '.join('N%d' % k for k in range(i))
            out.append('#[export] Instance own%d %s : Subst (t%d %s) _ := _.' % (i, o, i, o))
            for j in range(i):
                others = ['N%d' % k for k in range(i + 1) if k != j]
                out.append('#[export] Instance on%d_%d %s : SubstOn (t%d %s) (fun N%d => t%d %s) := _.'
                           % (i, j, ' '.join(others), j, ' '.join('N%d' % k for k in range(j)), j, i, ns(i)))
        out.append('')
    lower = ' '.join('N%d' % k for k in range(top))
    ownT = '(t%d %s)' % (top, lower)
    others0 = ' '.join('M%d' % k for k in range(1, top + 1))
    onT = '((fun %s N0 => t%d N0 %s) %s)' % (others0, top, others0, ' '.join('_' for _ in range(top)))
    def own(t): return '(@subst %s _ _ _ _ a %s)' % (ownT, t)
    def on(t): return '(@subst_on (t0) _ _ %s _ _ _ b %s)' % (onT, t)
    for r in range(R):
        t = 'x'
        for k in range(n):
            if famk == 'OWN' or (famk == 'MIX' and k % 2 == 0): t = own(t)
            else: t = on(t)
        binders = '(%s : nat) ' % ns(top)
        binders += '(a : adj %s N%d N%d) ' % (ownT, top, top)
        if top > 0: binders += '(b : adj t0 N0 N0) '
        out.append('Time Definition d%d %s(x : t%d %s) : t%d %s :=\n  %s.' % (r, binders, top, ns(top), top, ns(top), t))
    return '\n'.join(out)

if sys.argv[1] == 'syn': print(syn(int(sys.argv[2])))
else: print(stmt(int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]))
