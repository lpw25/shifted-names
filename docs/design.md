# Design: substitutions with good extraction

This document describes the current development in `theories/`: what users
write, how adjustments are represented, how the operations work, and what
they cost. The history of the design is in `design-history.md` and in the
git log.

## Goals

- Users define their syntax as an indexed inductive `term : nat → Type`
  and write **one** function, a Relative.v-style Kleisli extension, plus a
  handful of laws proved by routine induction.
- The library gives `subst : adj term N M → term N → term M` with all
  the substitution laws, for every syntax. An adjustment's terms are of
  any scope: a term carries a payload, an adjustment from its own scope.
- Payloads and their lazy adjustments are invisible to users.
- No fuel anywhere: not at runtime, not in goals.
- Adjustments are canonical: equal meaning implies Leibniz equality, so
  goals only ever contain `subst a t` on canonical adjustments.
- Extracted OCaml looks like hand-written code: binary numbers, native
  labels, no runtime validity checks, and costs proportional to the data
  touched.

## The user interface

A syntax is its families, each with the sorts of variable it has, and one
Kleisli function per family, structural on terms: at a variable
`at_var`, under a binder `up`, on a subterm of a family inside `on`. All
of it is ordinary Rocq: the syntax is a list (`syntax n`, each family
`Fam` with the numbers of its sorts) bundled with the functions and the
variables' constructors (`Syn`, each a tuple in the sorts' order), the
laws a lemma (`Lawful`) proved by one tactic (`lawful`), and each
substitution's instance that lemma given to `lawful_subst`. The λ-calculus
(`Examples/Lambda.v`):

```coq
Definition tm_s : fam 1 := Fam [0] tm.
Definition lam_sig : syntax 1 := [tm_s].

Fixpoint kl [g K L] (f : sub lam_sig 0 g K L) (t : tm @ K) : tm @ L :=
  match t with
  | tvar v => at_var 0 f tvar v
  | tconst n => tconst n
  | tapp t1 t2 => tapp (kl f t1) (kl f t2)
  | tlam b => tlam (kl (up 0 f) b)
  end.

Definition lamS := Syn lam_sig kl (@tvar).

Lemma lam_laws : Lawful lamS.
Proof. lawful. Qed.

#[export] Instance tm_subst : Subst tm _ := lawful_subst lam_laws.
```

Declare the scope as a non-uniform *parameter*
(`Inductive tm (N : nat) := ... | tlam (b : tm (S N))`), not an index.
Constructors then store no scope.

Substitution `subst a t` is by the sort's
`Subst` instance, the library's substitution of the sort by an
adjustment (`lawful_subst`); a sort's substitution in another family is
`subst_on a t`, by a `SubstOn` instance (`lawful_subst_on`, or
`lawful_subst_on_fam` for a family no sort's own, given its function's
laws). Each instance is declared once from the laws; the sort and its
scopes are read off the instance's type as it is declared. Their laws
(identity, lifting, composition, weakening past other sorts' binders, commuting across
sorts) and `names` on it are in `docs/sorts.md`. `Examples/Lambda.v` is a
complete client: the λ-calculus with open, close and instantiation and
their inverse laws; `SystemF.v`, `Regions.v` and `CBPV.v` have several
sorts and families.

### Context forms

Adjustments are written and printed as context forms. Contexts list their
innermost entry first, and the bound label is written `·`.

    ⟦ a as x; y := u⟨| r ⟩ | Γ \ a as x | Γ[σ] ⟧             (full form)
    ⟦ ·; a; y := u | σ ⟧                                     (short form)

- **Full form.** The input context sends each input to a slot (`a as x`),
  to a term (`y := u`), or, written alone, to the output written alone in
  the same position among those (`⟦ a \ b ⟧` renames `a` to `b`,
  `⟦ a; b \ b; c ⟧` `a` to `b` and `b` to `c` at once). The
  output context declares slots, `a as x`, or positionally just `a`.
  `| Γ` names the rest of the input context, and `| Γ[σ]` (or `| Γ`) the
  rest of the output context with `σ` applied to it. Without them the
  tail is the identity. What follows `as` is always a slot, never a
  variable: a variable is reached through the output that gives it, so
  a contraction of `x` onto `y` is `⟦ x as a; y as a \ y as a ⟧`. A
  contraction onto a variable that is not written out (`y ^ n` with `n`
  symbolic, an opaque `w`, `rn_var r w`) has no form: it stays a
  substitution, `⟦ x := tvar w ⟧`.
- **Short form.** Only an input context: a label alone is a lift (in both
  contexts, linked), `x := u` a substitution, `| σ` the tail. `⟦ · | σ ⟧`
  is `σ` under a binder (`lift σ` abbreviates it), `⟦ x := u ⟧`
  substitutes, `⟦ · := u ⟧` instantiates.
- **Terms.** A substituted term `x := u` is in the scope of its entry
  (the output scope, in a full form), with the identity payload: its
  variables, bound and named, are the entry's. `x := u⟨| r ⟩` gives a
  term `u` of any scope `K` the payload `r : adj term K M`, an adjustment
  from `u`'s scope to the entry's, and `u⟨ c ⟩` is `u⟨| ⟦ c ⟧ ⟩`. A
  payload is applied lazily: `u⟨| r ⟩` means `subst r u`.
- **Slots** are positions in the output context: `slot K` for `K`
  output entries, innermost first. `y as a` binds a name for a position,
  and inputs refer to slots by those names. A slot means its position in
  whichever form it is used in, so nothing written is ill-defined; names
  are just the easy way to write them. Tail names are local: the output
  context's type records which name the input used, and the form demands
  its own.
- **Variables** print as their label with a superscript index, `x`, `x¹`
  … `x⁹`, `x ^ n`; bound variables as `·`, `·¹`, …

Composition is `⨾`, in diagrammatic order (`a ⨾ b` is `a`, then `b`, so
`subst b (subst a t) = subst (a ⨾ b) t`), and the identity is `⟦⟧`. Concrete context forms
compute, so closed equations hold by `vm_compute` (`Tests/CoreTests.v`).

### The `names` tactic (`Core/HNorm.v`, `Core/Names.v`)

A development gets `names` by importing `Core/NamesTac.v`, which defines
it once from the passes of the files it imports (the core's, contexts',
telescopes', renamings' and usage vectors'), called in a fixed order;
none of them is a hook another file sets.

`names` normalises; it does not close goals (`names; reflexivity` or
`names; easy` does, as in the examples; the tests use `names;
same_form`, from `theories/Tests/SameForm.v`, which closes `x = y` only
when both sides print the same, where `reflexivity` would also accept a
form `names` should have rewritten; `Tests/ExampleForms.v` checks the
examples' showcase equations so). It knows nothing about any term language: `subst` is
an abbreviation for the Kleisli extension of the library's `apply` at the
top, users push it through their own constructors with `cbn` (**a
rule: `names` never pushes a substitution through a constructor
itself, and no tactic built on it should either**), and a
library contributes monad laws (a rewrite database) and, from the
syntax's instances, its substitution law. `names` makes one pass:

0. writes what `cbn` leaves of a substitution, the syntax's own `kleisli`,
   as the class's (`syntax_fold`, one `change` per syntax);
1. rewrites with `names_pre` to a fixpoint: going under a binder lifts
   the adjustment (`kleisli (apply a) (ext_under e) = kleisli (apply (lift
   a)) (ext_shift e)`, and the same for `apply` on a variable);
2. writes a substitution `subst a t` (and `apply a ext_here v` as `cbn`
   leaves it) as the core node `csubst L a t`, which carries the syntax's
   law `L` (`Names.SubstLaw`), read from the instances: by conversion,
   read by the normaliser through the syntax's reader (`read_sub`);
3. normalises (`names_norm`). Chains of nodes `subst b (subst a t)` first fuse
   into one, `subst (a ⨾ b) t` (the law's `sl_comp`, one application per
   chain). The rewrites below are then made together, in one traversal
   of the goal and one proof (`rewrite_many`). For each node not inside
   an adjustment, it converts `a` (`Conv.aconvn`): a term that is a variable `tvar w` with a
   payload `W` becomes a look-up of `w` through `W` (shown, when `w` is
   written out, as a contraction followed by `W`:
   `⟦ x as a; w as a \ w as a ⟧ ⨾ W`), and
   a term that is a substitution `csubst L c u` becomes `u` with `c` in
   its payload (`u⟨| W ∘ c ⟩`), all the way down through the `c`s. A node
   on a variable, `csubst L a (tvar v)`, is the look-up of `v` through
   `a`: the normal form of the converted `a` is followed from `v` once
   (`HNorm.follow`, through `HShow.hlook_showD`, which follows an atom
   with a definition through it), to a variable `w`
   (giving `tvar w`), a term `u` with a payload `b` (giving `csubst L b
   u`), or `w` looked up through the rest `b` of the word, say an atom
   (giving `csubst L b (tvar w)`); the law's `sl_res` makes the rewrite.
   Any other node's converted adjustment is normalised and shown, and the
   law's `sl_rel` makes the rewrite, in the nodes with that adjustment
   only. Every other adjustment built from context forms, `⨾`, `⟦⟧`,
   `at_scope` and `share` (anything else is an atom) is rewritten to its
   normal form (`docs/hnorm.md`), shown as context forms. In a node's
   adjustment, each shown entry with a payload `x := u⟨| b ⟩` is rendered
   as `x := subst b u`, shared definitions included, so that the payloads
   the normaliser worked on are substitutions again, which reductions
   outside `names` can work on; a node whose adjustment shows as the
   identity becomes its term (`docs/names.md`);
4. evaluates `apply_var a v` left in the goal in the same way as a node
   on a variable (for an adjustment of any family, with no law);
5. writes the nodes back as `subst a t` (`names_post`, Ltac2's `change`): by conversion, as
   the law's `sub`, in one traversal and with no proof.

Each step's output needs nothing from the steps before it: step 3 leaves
no substitution or variable in a normalised adjustment's terms, and what
a node on a variable becomes is a variable, or a node whose term is not a
variable or a substitution and whose adjustment is part of a normal form;
the payloads of a normal form are normal forms, so materialising makes only
normal nodes. A second `names` changes nothing in the examples
(`Examples/Lambda.v`, `Examples/STLC.v`, `Tests/NamesTests.v`).

`names in H` does the same to a hypothesis. `names apply c`
(`Core/NamesTac.v`, `Tests/ApplyTests.v`) is `apply c` up to
`names`. The arguments of `c` that a later one or its conclusion
depends on, not given, are holes. `c`'s conclusion and the goal are
walked together while their heads agree, and a hole is filled only
where the goal gives it one solution: an argument that stands alone
where the goal has a term (`Δ` in `Δ ⊢ …`) is that term; an adjustment
`σ` that `c` concludes with as `subst σ (subst p t)`, where the goal
has `subst g t`, is `p`'s inverse followed by `g`, read off a table of
the context forms' inverses (an opening's is the closing, an entry's
pre-inverse a weakening, a weakening's post-inverse the contraction);
past a weakening, `⟦ x := ?r | … ⟧`, the most general solution, with
`?r` left to the user. This is what an induction hypothesis under an
opened binder needs: it concludes `subst σ (subst ⟦ · \ x ⟧ B)`, the
goal `subst ⟦ · \ x ⟧ (subst (lift ρ) B)`, and they meet only at
`σ := ⟦ x \ · ⟧ ⨾ lift ρ ⨾ ⟦ · \ x ⟧`, which unification cannot find;
it is written `⟦ x | R \ x | R[ρ] ⟧` (`⟦ x | ρ ⟧`), the form `names`
reads a lift in. Where the two still differ, they are unified
up to conversion, as `apply` does (the statement's head unfolded once
when it is another constant, never the goal's); a part that does not
convert is proved equal to the goal's by `names`, and the goal moved
along that equation, a cast on that part only. Then `c` is applied and
its premises are left as goals, after `names`. A binder case is
`intros x; names apply IH; assumption`, with no substitution and
no cast written. The opening's label is left a hole: any label solves
the conclusion, and `names apply` does not pick one; it is a goal after
the premises, which the user's tactic closes (here `assumption`, with
the `x` in the context), or a premise's context entry fixes by
unification. Arguments that only premises mention are given
(`names apply (IH _ _ _ _ _ (env_under …))`). Like `names`, it never pushes a substitution through a
constructor: an induction hypothesis concluding `subst ρ (all A B)` is
the user's `cbn in H` first. Its design is in
[names-apply.md](names-apply.md).

`names_eq` (`Tests/NamesEqTests.v`) is the hole-filling part of
`names apply` on its own: on a goal `l = r` whose sides have holes, it
fills in those with one solution as above (an adjustment between known
ones, `p ⨾ ?σ ⨾ q = g`, as `p`'s pre-inverse, `g`, `q`'s post-inverse;
a term under known adjustments; usage; a bare hole), looking on the
left, or on the right when only it has holes, then proves the parts
that still differ by `names` and the rest by conversion. A label hole
is an atom: left when any label does, found when the sides differ
otherwise. It fails when a hole is not found or the sides differ in
normal form.

The laws `sl_rel` and `sl_res` are about results related by `drel
(lawbase tvar sub)` (`Conv`): a variable with a payload `W` against
where `W` sends it, `subst c u` with a payload `W` against `u` with `W ∘ c`,
and `u` with `c` against `subst c u` with the identity, also inside payloads
(an entry changed after an atom changes the payloads of the atom's
terms) and in steps. `sl_rel` says adjustments whose results on each
variable are related give the same substitution; `sl_res` says that
related results of two adjustments on two variables give the same term
when the variables are substituted. `SingleNamesLaws.v` proves both
(`sub_rel`, `sub_res`) by showing that each step keeps the term a
well-scoped result gives (`rv_le`): a payload at depth `d` is its
substitution then a shift (`lroot`), and a step inside a payload keeps
the payload scoped because a variable result is related only to itself
(`drel_inl`).

For each adjustment, steps 3 to 5 reify the syntax as it is written, with no
reduction (label, adjustment and term atoms, `share`d definitions as
atoms with their definitions, and the order facts `label_lt x y` in the
context), as an expression with binary indices (`HShow.aexpN`): the
reifier follows the denotations of context forms (`octx_den` and the
rest), and the kernel checks by conversion that the expression denotes
the adjustment. A context form with an entry it cannot read (a variable
that is not a literal) is an atom. It then
computes its normal form with `HNorm` and turns it into an expression
with shared definitions (`HShow.hshowD`, proved sound: `hshowD_sound`),
all in the VM. The result is built as a term directly: its scope indices
are found by unification over index variables, definitions are bound by
`share`, and term atoms appear as they were written. The rewrite's proof
binds each definition once (`Names.chain_intro`) and checks the
expressions against both sides by conversion. In what the kernel checks,
the environments are Braun trees indexed by the binary indices
(`HShowB`), so that looking up an atom is logarithmic, and lists of
facts are proved as balanced trees. Terms are read with their scope, so
the rendering finds the scopes of payloads from them. An adjustment
whose normal form cannot be shown (for example one whose scopes the
rendering cannot find) is left as it is. A node on a variable, and
step 4, read the result off `HNorm`'s lookup (`hlookB_var`,
`hlookB_term`, `hlookB_look`); step 3's conversion is proved to relate
the two adjustments variable by variable (`Conv.conv_sound`), and
materialising is proved the same way, by one theorem about the rendering
as data (`MatShow.mat_rel`), with the display's check taking shared
variables related to the shown definitions (`MatShow.show_rel`); the law
turns these into equal substitutions.

Every comparison between labels goes through `lcmp`, which knows concrete
labels, the bound label (the greatest), and the context's facts closed
under transitivity (`docs/comprehension.md`, "Labels and the order
table"). The normal form is `HNorm`'s: equal adjustments in every
comprehension model get the same one, and it is sound for the library's
adjustments (`docs/comprehension.md`). When two labels are not ordered,
the normal form keeps the steps that may interact, so adjustments equal
only for some order between them get different normal forms.

## Representation

`Core/Repr.v`. Targets name output variables directly. The only thinnings
stored on nodes are weakenings, kept as counts.

```
nadj    = NAdj (root : counts) (entries : atrie entry)
entry   = Entry h (targets : kseq target) (len : nat) (p : nat)
target  = TVar y j        -- j relative to the counts above
        | TBind u ρ       -- a term with a pending adjustment ρ of its variables
```

- **An entry for label `h`** sends `hᵢ` to its `i`-th target for `i < len`,
  and to `h₍ᵢ₋len₊p₎` (relative to the base) beyond: pass-through.
- **Counts** (`Counts.v`). A count map is a default plus exceptions: per
  label, `None` (unused below) or how far the outputs used below start
  above the parent's base. Every non-empty set of indices factors uniquely
  as `k + J` with `0 ∈ J`, and weakenings compose by addition, so counts
  are canonical. A count map carries a strict proof that no exception
  repeats the default, so every count map is canonical.
- **Annotated structures** (`Based.v`, `Skew.v`, `ATrie.v`). Every node of
  the label trie and of each skew-binary tree carries the minimum of the
  counts below it, relative to its parent. Elements are stored relative to
  the base of the node holding them, so moving a subtree only changes its
  top. A skew sequence keeps one base at its head, and the trees of its
  spine are all stored relative to it.
- **The root** is the global weakening. A label without an entry is the
  identity relative to it, so weakening is an O(1)-path update at the root.
- **Payloads.** `ρ` in `TBind u ρ` is an adjustment from `u`'s scope; its
  root takes the place of a leaf's counts. The raw terms are `{K & term
  K}`, and a scoped adjustment's payloads are scoped from their term's
  scope into the output scope (`Scoped.v`).

### Normal form

`nlocal` (Repr.v) is the one-level normal form:

- entries are keyed by their label;
- an entry is present iff it is not the identity relative to the root;
- the last target is not what pass-through would give (strip);
- every node's counts are exactly the minimum below;
- gap entries record labels whose root count is not attained.

`nwf` (Deep.v) is this at every level, through payloads. It is *defined* as
a structural boolean check `nwfc`, so a proof of it lives in SProp
(`Strict.v`). Records pairing an adjustment with that proof are equal
exactly when their data are equal. Each part of the normal form is
determined by the meaning (`napply`), which gives canonicity.

## Operations

### Point operations (`Point.v`)

- `nidentity`: an empty trie over the uniform root.
- `weaken h a`: add 1 to the root's `h`-count.
- `extend h t a`: cons `t` onto `h`'s targets. The root is lowered to the
  minimum with `t`'s uses (`lower`), and everything below moves up by the
  difference, which `cexcess` computes from `t`'s labels alone; gap entries
  are added where needed. Then `t` goes onto `h`'s entry. For a variable
  target the label trie is updated incrementally (`ATrie.aupd`):
  - on the way down, each node on the path is lowered to an envelope the new
    entry stays above (`y_j` and `h_0`), moving its children up at those
    labels only;
  - on the way up, each node's counts are recomputed at the labels `h` and
    `y` from its children (`araise`);
  - the entry's frame is known only lazily, so the target is shifted into
    it with `ldval`.
  A payload target uses every label, so it goes through `aupdate`,
  which rebuilds the path. Consing onto the entry's skew sequence lowers
  the head base at `t`'s labels and moves the O(log n) trees by the
  difference; only merging two trees builds a new node over them.
- `lift h a := extend h (TVar h 0) (weaken h a)`.

Each has a meaning theorem and keeps `nwf`.

### Composition (`Compose.v`)

`compose a b` is `b` followed by `a`. A variable result goes where `a` sends
it, and a payload `(u, ρ)` becomes `(u, a ∘ ρ)`.

**`a` as a pure shift above thresholds.** Let `a`'s entry for `y` be
`(len_y, p_y)` over root `w` (with no entry, `(0, 0)`). Then, for an absolute
input `y_j` with `j ≥ θ_y := len_y`, `a(y_j) = y_(j − θ_y + τ_y)`, where
`τ_y := w_y + p_y`. So above the thresholds `θ`, `a` acts as
`unshift τ ∘ shift θ`, given by two count maps.

**The traversal** recurses structurally over `b`'s trie, its sequences and
its payloads (no fuel). It carries the absolute base and the *blocking
map*: the thresholds of the labels whose minimum use below the node is
under them (`Prune.v`).

- When the blocking map is empty, the node is **moved**: only its counts
  change, and nothing below it is visited.
- Otherwise:
  - leaves are looked up in `a`;
  - payloads recurse;
  - counts are rebuilt with the smart constructors.

Per label `h`:

- **Entry in `b`, pass-through start `s` at or above `θ_h`.** Map the
  targets. The composite pass-through is `s − θ_h + τ_h`.
- **Entry in `b`, `s` below `θ_h`.** `b`'s mapped targets are consed onto
  `a`'s targets from `s` on (`kapp`, after an O(log n) skew drop `kdrop`),
  and the pass-through becomes `τ_h`.
- **Entry only in `a`.** `a`'s entry with its first `W_h` targets dropped
  (`kdrop`, O(log n)).
- **Neither.** The identity relative to `τ + W`, with a gap entry where the
  new root drops below it.

A composite whose last target equals pass-through is stripped. The check is
O(log n), and the entry is rebuilt only when the strip fires.

`compose_spec`: for `nwf` inputs, the composite is `nwf` and means
`rcomp a ∘ napply b`. It is proved by strong induction on nesting depth.

### Lookup and substitution (`Lookup.v`, `GApply.v`)

`aget_with` and `knth_with` pass what they find to a continuation, with
its location as a strict proposition. The guard checker therefore sees a
found payload's adjustment as a subterm, so `apply` recurses structurally
into payloads. Scoping proofs are built from the location proofs, so
nothing is tested at runtime.

The base a lookup reaches is the sum of the counts on its path. It is kept
as a **lazy base** (`lbase`): an absolute map, with node counts and payload
roots stacked on top. `ldval` reads one label's count of it, and
`lcounts`, its meaning, appears only in specifications. A variable lookup
never merges count maps.

Under `d` binders, `apply` does offset arithmetic on `d`; it never computes
a `lift`.

## Costs

Notation:

- `|y|`: the length of label `y`'s key (one count-map or trie lookup);
- `n`: the size of the adjustment;
- `m`: the number of exceptions in the count maps involved.

**Count-map operations.** A pointwise operation (`Trie.mmerge`, with a
mode per operation and default) only walks the overlap of the two maps'
exceptions. Exceptions that only one map has are kept or dropped whole
when the other map's default allows it, which it does for the defaults
`None` and `Some 0` that occur, except that `cadd` and `cplus` map the side
whose other default is `Some 0`. So an operation with a small map, like a
single label's count or a delta at a few labels, costs O(size of the small
map · its key lengths).

| Operation | Cost |
|---|---|
| `apply` on a variable (lookup) | O((\|h\| + log n) · \|y\|): trie path, sequence path, then one label read off the lazy base |
| `apply` on a payload result | the lookup, then `kleisli` over the payload term, looking up its variables lazily over the payload's base |
| weaken `y` | O(\|y\|) at the root |
| extend `h` with a variable `y_j` | O((\|h\| + log n) · (\|h\| + \|y\|)): the root and the trie path patched at `h` and `y`, the cons onto `h`'s sequence; plus, amortised, merging two trees of the sequence |
| extend `h` with a payload | O(\|h\| · m): the payload uses every label, so the root drops everywhere and the path is rebuilt |
| lift `y` | as weaken plus extend with `y_0` |
| compose | below |

A cons that merges two trees of the sequence builds a node over them,
whose counts cover both. That is amortised (a merge of size `w` happens
once every `w` conses), and a program that keeps consing onto one old
version can repeat an expensive merge.

Composition costs:

- a's thresholds, `τ` and the blocking tree, once: O(|a| log |a|);
- per visited node: filtering the blocking map, O(|blocking| · |y|), plus
  the smart constructors' count merges, which walk the overlap of the
  children's maps;
- per visited leaf: one lookup in `a`;
- per `b`-entry whose pass-through reaches `a`'s targets: O(len of the
  `b` entry + log n);
- per level, that is the top and each **visited** payload: finishing the
  composite costs O(|a| · (log n + m)). This covers adding `a`-only entries
  (O(log n) each, by `kdrop`), the identity starts, identity removal and
  gaps.

Composing with a weakening or a lift visits only the paths to uses below
the thresholds.

Overall, composition costs O((P + 1) · E_a · c + V · c′ + L · ℓ), with
`E_a` the number of `a`'s entries, `P` the visited payloads of `b`, `V` and
`L` the visited nodes and leaves, `ℓ` a lookup in `a`, and `c`, `c′` the
per-entry and per-node costs above.

**Known cost above the ideal:** a visited payload costs O(|a|) to finish.
Its composite `a ∘ ρ` contains `a`'s entries, which are rebuilt rather than
shared with `a`'s trie. Sharing would only help in typical cases: the root
is a global minimum, and when the composite discards part of `a` (a dropped
prefix holding a payload target, which uses every label), the root
can change at any number of labels, which then all have to be checked.
So the worst case is O((P + 1) · E_a) under this normal form either way.

## Extraction

`Extraction/Extraction.v`:

- `nat` and extension witnesses become Zarith integers; `ext_depth` is the
  identity;
- realizers for the `Nat` comparisons, `div2`, `min`, and the key functions
  `string_key` and `key_label` on native strings;
- the lookups' type-only section variables are erased.

`tests/extraction/run.sh` extracts the λ example's substitution, compiles it
against Zarith and runs a smoke test (open/close round trips, instantiation
under binders, key round trips).

## Status

Everything above is implemented and proved with no admits. `Print
Assumptions` is closed for:

- `compose_spec`;
- `subst_compose` and `subst_identity` (through the λ example's
  `subst_subst` and `subst_id`);
- `topen_tclose` and `tclose_topen`;
- `subst_rel`, the law `names` uses, and the λ example's theorems proved
  with `names`, among them the de Bruijn substitution lemma
  (`inst_inst`), whose terms have bound variables.
