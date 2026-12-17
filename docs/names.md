# `names`: its steps, what could be simpler, and how complete it is

This note covers three things:
- the steps the `names` tactic takes now;
- what could be simplified;
- what can be said about its completeness.

The design summary in `docs/design.md` covers the same pipeline more
briefly. The benchmark figures are in the last section.

## Vocabulary

**Adjustment.** An adjustment `a : adj T N M` sends each variable of
scope `N` to a *result*. A result is either:
- a variable of scope `M`; or
- a term `u : T K` together with a *payload* `ρ : adj T K M`, meaning
  "`u`, substituted by `ρ`".

The notation `x := u⟨| ρ ⟩` writes such an entry, and `x := u` is the
case where `ρ` is the identity.

**Normal form.** The normaliser (`HNorm`) represents an adjustment as a
*word*: a list of steps, each an entry, a weakening or an atom. Every
entry's payload is itself a word. Words are hash-consed in a state, so a
payload that occurs many times is stored once.

**Display.** The display (`HDisplay`) writes a word back as an expression
over context forms, `⨾` and shared definitions (`share r := … in`). It
has two ways to show entries:
- **One cell at a time.** An entry is shown over the rest of the word,
  with its payload visible: `⟦ x := u⟨| p ⟩ | rest ⟧`.
- **A run.** A run of entries whose payload is exactly the rest of the
  word after the run is shown as a composition, with no payloads visible:
  `⟦ x1 := u1; …; xk := uk ⟧ ⨾ rest`.

A cell that is referred to more than once is shown once, as a shared
definition.

**Lifts and renamings.** The word of a lift `⟦ h | a ⟧` is the entry
`h ↦ h₀`, then `a`, then a weakening of `h` at the end. Cell by cell,
that would show as an entry sending `h` to `h⁰` over the rest
`a ⨾ ⟦ \ h as _ ⟧`. A last pass
(`HDisplay.post`) takes the final weakening off the rest when that is a
matter of syntax (`unwk`, on expressions of at most 64 nodes, so the
pass stays linear). The renderer then shows `⟦ h | a ⟧`, `⟦ ·; · | a ⟧`
for two lifts, and `⟦ x | Γ \ y | Γ[a] ⟧` for a renaming. Two more
rewrites in the same pass (`pushin`, `tlook`) make openings, closings
and renamings show as written rather than as a weakening followed by
their entries: a run of entries at labels known distinct from a
weakening's is moved inside it (`kd_pop_push`), and a look-up through the
identity is a variable. So `⟦ · \ x ⟧ ⨾ ⟦ x | a ⟧` shows as
`⟦ · | G \ x | G[a] ⟧`, not a weakening by `x` followed by an entry
sending `·` to `x⁰` (`Tests/NamesTests.v`, `shown_open` and after).
The same rewrites show a contraction, a weakened entry sent to a
variable written out, as one full form with slots: `⟦ x := tvar y ⟧`
shows as `⟦ x as a; y as a \ y as a ⟧`, and `⟦ x := tvar y² ⟧` as
`⟦ x as a; y; y; y as a \ y; y; y as a ⟧` (`HDisplay.contr`).
Renamings, entries onto variables over weakenings only and each output
taken once, are one form of two entries or more, `⟦ x; y \ y; z ⟧`
(`HDisplay.rform`): its outputs are put in the order of its entries, or
its entries in the order of its outputs, moving only past labels known
distinct, so that each entry takes the output in its position, and
slots are used when neither can be. A form's variables are written
past the outputs before them, so its size is quadratic in its entries:
a run of more than 16 renamings (`rmax`) is shown as nested renamings
instead, `⟦ x | Γ \ y | Γ[⟦ y | Γ \ z | Γ[…] ⟧] ⟧` (`rnestf`, linear),
and nothing inside a longer run is shown as a form of renamings when
that cannot be done. What follows `as` is always a slot: an entry on a
variable that is not written out (`y ^ n` with `n` an atom, an opaque
`w`) stays a term entry. An entry onto a variable looked up through an atom has no form
of its own: it is shown as the entry onto the variable followed by
the atom when the rest ends in the same atom (`stripc`, so
`⟦ x \ y ⟧ ⨾ s` shows as written), or moved back inside the lift
the normal form pushed it out of (`pullrun`, so
`⟦ · | ⟦ x \ · ⟧ ⨾ t ⟧` shows as written). A shared definition can
hide the atom these look for; the display is then made without
sharing (`HDisplay.display`). What is still left is kept as written
([todo.md](todo.md), item 4).
`HDisplaySound` proves the pass sound in every comprehension model
consistent with the facts.

**Variables and index atoms.** A named variable `fvar x i` is read with
its index split into a numeral and an *index atom*: `i` is `S` applied
`n` times to `O`, or to any other `nat` term `j`, which is then an atom
(the same term, the same atom, as for labels). So `x ^ S (S j)` is
`x ^ (j + 2)`, and `x ^ (j + 1)` (`Nat.add`, not `S`) is `x ^ (k + 0)`
for an atom `k`. A look-up of `x ^ (j + n)` passes an entry of another
label whatever `j` is, and an entry of `x` when `n` is not 0 (taking one
off `n`); a weakening of `x` adds one to `n`. Met by `x ^ (j + 0)`, an
entry of `x` stops the look-up, as a step on a label unordered with `x`
does: the node is left as a look-up through that entry and the rest.
Bound variables have index atoms too, with the same rules on `·`.
`bvar i H` carries a proof `H : Nat.ltb i K` for its scope `K`. Steps
change a bound variable's index and its scope together: a weakening of
`·` adds one to both, an entry of `·` takes one from both, and other
steps change neither. So `names` writes a result `· ^ (j + n')` in
scope `K'` with the proof `H` it read for `· ^ (j + n)` in scope `K`,
when `K = S^a B` and `K' = S^a' B` for the same `B` with
`a' - n' = a - n`: both `Nat.ltb`s reduce to the same one, and the kernel
checks it by conversion. The proofs are those read in the same node,
their bases compared as written and, failing that, up to head reduction
of the scope terms (a scope `succ N`, `succ` a definition, against
`S N`; the goal itself is not reduced). When none fits, the node is
left unread; as a variable's scope is convertible with its
adjustment's, that needs bases equal only by more than head reduction. The record form
`mk_var (mk_rvar None i) H` is read the same way.

## The steps

`names` makes one pass over the goal. Each step runs once, over the whole
goal, and its output needs nothing from the steps before it.

The tactic is defined once, in `Core/NamesTac.v`, which imports every
pass and calls them in a fixed order (`names_with`): relation goals
(`SingleNames.names_rel`, with the kinds of `Renaming.v` and
`TeleNorm.v`); maps of contexts and look-ups (`CtxNorm`, `TeleNorm`);
nodes under binders (`binder_pass`); the pass below
(`SingleNames.names_pass`); then relation goals again, renamings
(`Renaming.rn_show`) and usage vectors (`UsageNorm.use_pass`). None is
a hook another file sets; each looks first for what it works on, so a
pass with nothing to do costs one look. The looks are cheap:
- They take the goal as it is (`Names.goal_now`), not through
  `Control.goal`, which first walks the whole goal to normalise its evars.
- The look-ups of contexts and of telescopes are found in one walk.
- The usage-vector pass looks only at the goal's head and arguments.
- `rn_show` runs only when the pass read a `noterm` in its input, since
  only a renaming carries one (`SingleNames.names_pass_rn`).
- The pass looks for `rn_var` (step 1) and for a substitution; only
  when it finds none does it look for what else it reads (`var_at`,
  `amorph`, `rn_var` again only if it was there).

`NamesTac` exports `SingleNames`, so a development imports `NamesTac`
alone.

0. **The user's `cbn`.** This is not part of `names`. Substitution is the
   user's Kleisli function along `gsub`, so `cbn` pushes it through the
   syntax's constructors, and `names` knows nothing about them.
1. **Variables looked up through renamings** (`Names.names_rn`). A
   variable `rn_var r w` with `w` written out (a variable `reify_var`
   reads: `fvar x i` with a literal or atom label and index, a bound
   variable) is `w` looked up through `r`, as `apply_var r w` is (step
   4); nested, `rn_var r₂ (rn_var r₁ w)` is `w` looked up through the
   composite of `r₁` and `r₂` (`RenamingBase.sends_compose`). It is
   read so before normalising, in one rewrite (`rewrite_many`),
   proved by lemmas, not by conversion: the look-up's denotation,
   `RRename` of a variable taken from the reflected word, is not
   convertible with `RRename (var_raw (rn_var r w))` while `r` has
   atoms, as `rn_var` is a match stuck on them.
   It is evaluated through the normal form of the composite
   at `noterm`, read from `w` as step 3.3 reads a node on a variable
   (`hlook_showDN`, through the atoms' definitions, so a `share` is
   looked up through as its definition): to the variable it gives
   (`sends_var`), or, when
   `w` reaches an atom or a label the facts do not decide, to
   `rn_var r' w'`, with `w'` what the look-up has reached and `r'` the
   rest of the normal form (`sends_look`), split at its composites
   into nested `rn_var`s, the first innermost, as step 6 shows them
   (`rn_var_compose`). So `rn_var ⟦ \ x as _ ⟧ (fvar x 0)` is `fvar x 1`
   for a label atom `x`, `rn_var (⟦ \ "x" as _ ⟧ ⨾ r) (fvar "y" 0)` is
   `rn_var r (fvar "y" 0)`, and `rn_var ⟦ \ y as _ ⟧ (fvar x 0)` with
   nothing known of `x` and `y` stays. A variable inside one is
   evaluated first, so `apply_var a (rn_var r w)` is `apply_var a`
   at a written variable, which step 4 evaluates.

   A variable that is not written out, `rn_var r v` with `v` an atom, is
   left: there is nothing to look up. The rest of the goal is not
   written before normalising: what passes once did, emptying what
   `cbn` leaves, commuting substitutions of two sorts and writing
   nodes, is now the reading below.
2. **Reading.** The normaliser reads the goal's substitutions itself, in
   its own traversal, through a reader the syntax's tactic gives it
   (`Names.reader`; `SingleNames.read_sub`). At a subterm, the reader
   says which node it is, `csubst L a t` with the syntax's law `L`
   (`Names.SubstLaw`, the library's `subst_law`, from the syntax's
   `Lawful` laws read off the user's instances) or `fsubst FL a t` for another family with its law
   `FL` (`Names.FamLaw`: `fl_rel`, `fl_id`, `fl_comp`; the library's
   `gfam_law`), and why it is that node:
   - the user's function along `asub` or `gsub` is its node by
     conversion, at the function's own family; so is a sort's declared
     substitution `subst a t` (`NamesLaws.Subst`, an instance from the
     laws, `lawful_subst`) or `subst_on a t` on another family
     (`NamesLaws.SubstOn`, `lawful_subst_on`), read as the function
     along `asub` or `gsub` its instance unfolds to;
   - a variable of a passive sort under one is the variable;
   - a sort's variable at a renaming, `tv M (rn_var r w)` (a weakening
     `tv K (rn_var ⟦ \ x as _ ⟧ w)` among them), is the substitution
     `rename r (tv N w)`, by its lemma, not by conversion (section 3 of
     "Completeness", "Variables that are not written out"), and shown
     as the variable again after (step 6);
   - what `cbn` leaves under binders (the function along `up`s of a
     `gsub`, along `narrow f`, which `on` leaves, a variable's `var_at`,
     or the adjustment's morphism at a variable) is the substitution at
     the root: the adjustment lifted past the sort's own binders, its
     payloads weakened past the others', shown as those sorts'
     substitutions by a shift mapped over it, one map a sort
     (`pmap_tsubst ⟦ \ · as _ ⟧ a`). The emptying lemma's proof comes with
     the node.
   - for a syntax of several sorts, the reader reads the whole stack of
     substitutions at a subterm, sorted by the commuting laws: a
     substitution of one sort outside one of another is pushed inside,
     its payloads mapped (`tsubst b (subst a t) = subst (pmap_tsubst b a) (tsubst b t)`),
     or the two swapped when neither's payloads have the other's sort
     (see `docs/sorts.md`). The normaliser is given the stack level by
     level, with one proof for the top, in which each stack its steps
     mention is bound once by a `let` (`share_stack`, through
     `let_sharing`, which `term_sharing` also uses). Two things keep a
     stack normal after one pass (`stack_views`):
     - a level read by conversion has as its node's term the level under
       it as the goal has it (not as the reader reads it at the root), so
       what the level is rewritten to (its term, when its adjustment shows
       as the identity) contains the level under it as written, and that
       level's own rewrite still applies: `rename ⟦⟧ (tsubst (to_adj ⟦⟧) t)`
       is `t`, not `tsubst (to_adj ⟦⟧) t`;
     - a level on a variable it leaves as it is (a variable of another
       sort) is that variable, so the level over it is on the variable
       (passive in its turn, or a node on a variable, evaluated), and is
       rewritten to its node even when normal: `rename r (tsubst (to_adj s)
       (rsubst_tm (to_adj s') (tmvar v)))` is `rename r (tmvar v)`.

   Nothing else is written in the goal first. The normaliser composes each
   reading's proof with its own (`eq_trans`, and `f_equal` through a
   chain), and its rewrites start from the node, not from the user's
   form, which stays only in the goal: the kernel checks the conversion
   once, against the goal, and never retypes the user's form.
3. **Normalise** (`names_norm`). This covers every node that is not inside
   an adjustment, and every other adjustment that is not inside one.
   Nodes on variables go first. A shared adjustment is handled once.

   Each chain of nodes `subst aₙ (… (subst a₁ t))` is read as one node
   `subst (a₁ ⨾ … ⨾ aₙ) t`, with one application of `fch_fuse` per chain (the
   chain is data, `fchain`; the law's `sl_comp` proves the fusion);
   a chain of another family's nodes by `ffch_fuse` (`fl_comp`).

   Each rewrite below is collected rather than made at once. At the end
   they are made together (`rewrite_many`): one traversal abstracts the
   goal over every occurrence, and one term `Q` gives the old goal from
   the new by an `eq_ind_r` per equation, with motives that mention
   only variables. A node inside another's term is rewritten in a
   further round. Before this, each rewrite traversed the goal and
   type-checked a motive the size of the goal.

   For each node `csubst L a t`:
   1. **Reify** `a` syntactically, with no reduction. Labels,
      adjustments and terms become atoms, and `share` definitions are
      kept. Terms are read with their scope. Order facts `label_lt x y`
      come from the context.
   2. **Convert** (`Conv.aconvn`). This acts on the terms *inside* `a`,
      the values of its entries:
      - a term that is a substitution, `x := subst c u`, becomes `u` with `c`
        in its payload;
      - a term that is a variable, `x := tvar w`, becomes a look-up of
        `w` through its payload;
      - a term that is a sort's variable at a renaming, `x := tvar
        (rn_var r v)` with `v` not written out, is read as outside an
        adjustment (step 6's "Variables computed from one"), as
        `rename r (tvar v)`, so it becomes `tvar v` with `to_adj r` in
        its payload. This term's fact (`nf_cons`) is proved by the
        reading's proof (`RenamingBase.tv_rn_var`, under `f_equal`), not
        by conversion: the two are not convertible while `v` or `r` is
        opaque.

      This goes all the way down: the terms of each `c` are converted
      too (a nested `rn_var` is a further term, converted in the next
      round).
   3. **If `t` is a variable `v`**, normalise the converted expression and
      follow it from `v` once (`HNorm.follow`, through
      `HShow.hlook_showD`). The normalisation is the one step 3.4 makes
      (`HNorm.normD`): an atom with a definition, a `share` or a map
      `pmap h a` (`to_adj ⟦ \ x as _ ⟧`, say), is followed through its
      definition, so `subst (to_adj r ⨾ to_adj ⟦ \ "x" as _ ⟧ ⨾
      ⟦ "x" := u ⟧) (tvar "y")` is `rename r (tvar "y")`. With no
      definition among the atoms, the look-up is `HShow.hlook_show`, as
      before, and needs no facts for them (`HShowB.hlook_showDN`,
      `dfacts`). There are three outcomes:
      - a variable `w`, so the node becomes `tvar w`;
      - a term `u` with a payload `b`, so it becomes `csubst L b u`;
      - `w` looked up through the rest `b` of the word, say an atom, so
        it becomes `csubst L b (tvar w)`.

      The rewrite is the law's `sl_res`.
   4. **Otherwise**, normalise and display. The rewrite is the law's
      `sl_rel`, and it applies to the nodes with that adjustment only.
      A node whose adjustment shows as the identity becomes its term
      (`sl_id`).
   5. **Materialise while rendering.** Each entry the display shows with
      a payload, `x := u⟨| r ⟩`, is rendered as `x := subst r u`, in the
      syntax's own substitution, in the shared definitions and payloads
      too; a shared definition stays one. The results of 3.3 are rendered
      the same way. See "What could be simpler", section 1.

   A node of another family, `fsubst FL a t`, is the same with
   the family's `fl_rel` and `fl_id`; its term is never a variable of
   the syntax, so 3.3 does not arise. Its adjustment's terms are the
   syntax's, converted and materialised as for the syntax's nodes.

   An adjustment `pmap h a` (`GPMap.v`, its terms mapped by `h`) is read
   by `reify_pmap`: `a` is reified on its own, its terms
   and atoms are put, mapped, at the end of the node's tables, and
   `pmap h a` is an atom with that definition. Its equation is not by
   conversion, as a shared definition's is, but `aedenB_map` (the
   denotation commutes with the map), with the tables checked by the
   kernel. Inside it, a `share` or another `pmap` leaves it an atom.
   An atom `x` of `a` mapped is shown as `pmap h x`, except a renaming
   (`x : adj noterm N M`): mapped by any `h` (it has no payloads) it is
   shown as `to_adj x` (`Names.pmap_atom`, `RenamingBase.pmap_noterm`;
   the renamings' base definitions come before `Names`), so a renaming's
   payloads mapped by another sort's substitution (pushed in by the
   commuting law, or weakened under another sort's binder,
   `to_adj s <&> h`) are `to_adj s`, and the node is a `rename`.

   An adjustment outside a node, such as one side of `a ⨾ b = c`, is
   reified, normalised and displayed the same way; so is a map
   `pmap h a` of one (`to_adj` of a renaming written with forms) or of
   a map (`to_adj s <&> h`, shown as `to_adj s`), but not a map of an
   atom alone, which is its own normal form. It is not converted
   or materialised, because it has no law to justify that, and it is
   rewritten by equality (`adj_eq`). The proof is built by the same
   code as a node's, with no conversion and equality for the relation
   (`shown_proof`; "What could be simpler", section 2).
   Before this step, nodes under binders that use the bound variable,
   in the function argument of `map` and the like, are normalised under
   the binder by a congruence (`binder_pass`; section 3 of
   "Completeness").
4. **`names_apply`.** This handles `apply_var a v` left in the goal, for
   an adjustment of any family, with no law. It uses step 3.3's
   read-back (`look_var`, `look_term`) with its own final lemmas.
5. **`names_post`.** The nodes go back to `subst a t`. This needs no lemma:
   `csubst L a t` is the law's `sub` at `a t` by conversion. It is
   Ltac2's `change` with the pattern of a node, each match replaced by
   the body of `sub` (read once, by unfolding the constant `sub` on its
   own) at the match's `N M a t`; `change` finds the matches and checks
   the conversion itself. A node `fsubst FL a t` goes back to the
   family's substitution the same way. For the core's laws, the body
   has the laws' tuple's function and the syntax's family where the
   user wrote their own; `user_funs` reads those off (`kl`, `tm`), so
   the result is the user's function along `asub` or `gsub`, the form
   the notations print. When the sort has a `Subst` instance for that
   substitution, or the family a `SubstOn` instance, the body is its
   `subst` or `subst_on` instead (`SingleNames.sub_render`, which
   `names` passes to `Names.names_post`), so results read `subst a t` and `tsubst a t` as the user's notations
   elaborate them. What step 3
   rewrites to it already builds this way. A
   materialised term under a shared definition's binder is in the
   syntax's form too; step 3 reads it back as a node (`as_node`), so a
   second `names` sees the same goal.
6. **Variables shown** (`SingleNames.var_show`). A substitution left on
   a variable that is not written out, `subst a (tv K v)`, whose
   adjustment is a renaming (no terms; its atoms, if any, renamings
   `to_adj r`), is shown as the variable `a` sends `v` to: the inverse
   of step 2's reading of `tv M (rn_var r v)`.
   `a`'s normal form is split at its composites, each step shown as a
   function on variables, the first innermost:
   - a weakening `⟦ \ x as _ ⟧` or `⟦ \ · as _ ⟧` as `rn_var` of it,
     in the form `names` leaves an adjustment in (its class methods
     unfolded; it prints as written) (`RenamingBase.subst_wk_tv`,
     `subst_wkb_tv`);
   - an atom `to_adj r` as `rn_var r` (`rename_var`);
   - any other renaming `a'` (`⟦ x \ y ⟧`, `⟦ · | to_adj r ⟧`, …) as
     `rn_var r'`, `r'` being `a'` at `noterm` with `to_adj` taken off
     its atoms (`rn_unmap`), by the equation `to_adj r' = a'`, which
     this step proves by the pass on it alone, once per adjustment
     (`subst_ren_tv`);
   - a composite by `subst_compose_tv`.

   This holds inside an adjustment of a substitution too: an entry's
   term shown materialised, `⟦ y := subst ⟦ \ x as _ ⟧ (tvar v) ⟧`, is
   shown `⟦ y := tvar (rn_var ⟦ \ x as _ ⟧ v) ⟧`, which step 3.2 reads
   back as it was. They are looked for only when step 3.2 kept a
   variable's term as a term in an entry (`v` not written out), which
   may be shown so (`rb_mvar`, noted as the term is read, not as it is
   materialised: a test there, on each entry shown, cost 0.25% of
   PN 30); the user's `⟦ y := subst a (tvar v) ⟧` is one.
   So `subst ⟦ \ x as _ ⟧ (tvar v)` is `tvar (rn_var ⟦ \ x as _ ⟧ v)`,
   `subst (⟦ \ x as _ ⟧ ⨾ ⟦ \ y as _ ⟧) (tvar v)` is
   `tvar (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ v))`,
   `rename r (tvar v)` and `subst (to_adj r) (tvar v)` are
   `tvar (rn_var r v)`, and `rename (⟦ \ x as _ ⟧ ⨾ r) (tvar v)` is
   `tvar (rn_var r (rn_var ⟦ \ x as _ ⟧ v))`. Why this rule: it is a
   function of the adjustment's normal form, so there is one form per
   meaning; read again (step 2), it is that normal form, so a second
   `names` leaves it as it is and both ways of writing are decided; and
   the pieces are what a proof writes (`has_cons_cases` gives
   `rn_var ⟦ \ x as _ ⟧ v`, a constructor for variables takes
   `tv (rn_var r v)`).
   A substitution with terms, or by an atom that is not a renaming,
   stays a substitution, as the result depends on `v`. Each display is
   a rewrite proved by the lemmas above, none by conversion. A goal with
   no `subst` costs one look; otherwise one traversal of the goal, which
   in a substitution looks in its term, not in its adjustment or its
   instance, which are large. When step 3.2 kept a variable's term in an
   entry, the matcher (`Pattern.matches_subterm`) finds them in the
   adjustments too. Only then: the adjustments are most of the goal,
   not yet shared, and any traversal of them is costly: one in Ltac2
   made `names` with `Qed` up to 31% costlier (MO 10, in instructions),
   and one by the matcher (or by `change`'s, as `occurs` does) took
   0.1 s on RA 120.

**Nested substitutions, in two positions.** Step 3 handles both:
- a substitution applied to the *result* of another, `subst b (subst a t)`, the
  node's own term being a node, is fused first (`fch_fuse`, from the
  law's `sl_comp`);
- substitutions used as *values inside* an adjustment, as in
  `⟦ x := u [c] ⟧`, are converted (3.2).

Fusing used to be a rewrite in step 1 (`subst_compose`), one
`autorewrite` step per node, each traversing the goal: quadratic on a
chain. The two are the same law, at the node and at a single variable:
- the per-variable form of `subst b (subst a t) = subst (a ⨾ b) t` is `nbase`, which says
  `subst c u` with payload `W` is `u` with payload `W ∘ c`;
- step 3.2 applies `nbase` with `W` the entry's payload.

**What the kernel checks.** Each rewrite's proof is built directly, as a
term:
- The normaliser's and display's results are checked by `vm_compute`
  casts.
- The reified expressions are checked against the goal by conversion.
  Their environments are Braun trees, so each lookup is logarithmic.
- Shared definitions are bound once (`chain_intro`).
- Materialisation adds one theorem application per shared definition and
  one for the root (see below).
- The checks the VM makes are stated with the number of terms and atoms
  as numerals, not as `List.length` of the term table: otherwise the VM
  compiles every term in the table to count them.

**Keeping the proofs cheap to build and check.** Three rules, each found
by measuring (below):
- *No data in quotations.* Each proof's skeleton is a closed definition
  (`g_adj_mat`, `g_var_term`, …), elaborated and checked once when the
  library compiles, and applied to its data with `app`. Only its head is
  elaborated, with the syntax's type, which records the universe
  constraints. As Ltac2 quotations with the data antiquoted, the
  elaborator walked the term table and the facts as trees at every use.
- *Every large term written once.* The kernel types each argument of an
  application, with no memory of terms it has typed. The conversion
  facts are one lemma application each (`nf_cons`, `vf_cons`), and the
  term table, the labels and every tail of the facts' list are bound once
  by `let`s around them (`with_tails`); passed to each fact, the table
  was typed once per fact.
- *Types that match syntactically.* The kernel first compares a proof's
  type with the expected one syntactically, sharing included. If that
  fails it reduces, and its fast comparison of two closures walks them
  whole, with no shortcut for shared subterms. So statements about the
  facts use one named predicate (`nfactP`, `vfactP`), and each fact is a
  cons step (`nf_cons`) whose type is a literal instance, not `P x` for a
  predicate `P` (as `Forall_cons` would have it), which the kernel would
  reduce, walking the term table once per fact.

### Why one pass is enough

- After step 3, no normalised adjustment has a term that is a
  substitution or a variable.
- A node on a variable becomes one of three things:
  - a variable;
  - a node whose term is neither a variable nor a substitution, and whose
    adjustment is part of a normal form;
  - a stuck node `csubst L b (tvar w)`, whose adjustment is part of a
    normal form and stops the look-up of `w` at once.
- The payloads of a normal form are themselves normal forms. So
  materialising makes only nodes that step 3 would leave unchanged.

Running `names` twice changes nothing in `Examples/Lambda.v`,
`Examples/STLC.v`, `Tests/NamesTests.v` and the stuck-lookup tests. This
was checked by running each file with a second `names` that fails on any
change. It is not proved.

## What could be simpler

### 1. Materialising while displaying (done)

**What it is.** The renderer, which turns the displayed expression into
a Gallina term, can also produce it as *data*: `MatShow.madj`, a mirror
of the context forms, with a case for anything left as it is (an atom, a
shared variable). The data has two meanings:
- `mden`, the adjustment as shown, with `x := u⟨| r ⟩`;
- `mmat`, the same with each such entry as `x := subst r u` (the law's
  `sub`), except where something is applied after it: the side of `⨾`
  applied first, the tail of a context form with outputs, and a short
  form with a lift.

One theorem, proved once, relates the two meanings variable by variable
(`MatShow.mat_rel`). The goal gets the second meaning, built by Ltac2
(`dconv`, which writes `subst r u` in the syntax's own form). The proof
applies the theorem once to the root and once to each shared definition
(`def_rel`). The kernel checks each application by computing the two
meanings of the data.

The shared variables in the output stand for the *materialised*
definitions, while the display's proof needs each to equal its *shown*
definition. So `show_rel` (and `term_rel`, `look_rel` for nodes on
variables) accept shared variables that are only related to the shown
definitions. Their proofs build the shown definitions' values themselves
(`olds`), so those values never appear in a proof `names` makes. This
needs shared variables only where nothing is applied after them, and
each definition to use only the ones before it; `safeN` checks both, by
the VM. When it fails, the node is shown with its payloads.

Per node, the proof is the display's proof as before, with the shared
definitions bound once, plus one application of `mat_rel` per shared
definition and one for the root.

**What went wrong first.** Three earlier versions proved
materialisation piece by piece, and each was superlinear for the reasons
Gross et al. give for proof-producing rewriting (*Accelerating
Verified-Compiler Development with a Verified Rewriting Engine*,
appendix A):
- A post-pass with one lemma per constructor and per shared level. Each
  lemma took its subterms explicitly, so the proof restated the old and
  new adjustments about eleven times (their A.2 and A.3).
- Materialising in step 3 against the raw denotation `aedenB`. A raw
  adjustment cannot express `subst r u`, because `sub` needs a scoped
  adjustment, so each materialised term had to be a new entry in the
  term environment with its own fact. Sharing those by `let` made
  checking quadratic: the kernel substitutes into a `let` body's type once
  per `let` (their A.4).
- On the Ltac2 side, per-entry tables searched as lists, and `closenl`
  once per shared level.

The standard design, which this follows, keeps the denotation in the
domain where the transformation is a theorem, and makes each use one
theorem application checked by computation and conversion.

**Measured.** Tactic time + `Qed`, with and without materialising, on
the same code:

| family | n | materialising | not |
|---|---|---|---|
| PN (nested shared definitions) | 30 | 1.2 + 0.7 s | 1.1 + 0.6 s |
| | 60 | 3.6 + 1.7 s | 3.2 + 1.4 s |
| SN | 100 | 2.9 + 1.0 s | 2.7 + 1.0 s |
| NS | 30 | 1.4 + 1.1 s | 1.1 + 1.4 s |
| VA | 300 | 3.1 + 2.8 s | 2.3 + 3.6 s |

The earlier versions took 9.5 + 4.5 s (post-pass) and 22.7 + 15.2 s
(step 3 against the raw denotation) on PN 60.

### 2. One route for proving a normalisation (done)

There are two ways a normalised adjustment is rewritten into the goal:
- **Inside a node** `csubst L a t`, by `sl_rel`. Its premise is a
  relation between `a` and its normal form, variable by variable, after
  conversion.
- **Elsewhere** (an adjustment equation, or an adjustment under an opaque
  function), by `adj_eq`. Its premise is plain equality of the two
  adjustments' raw representations.

Both call the same normaliser and display. The proof plumbing they
duplicated, about 40 lines each in `conv_one` and `show_adj_with`, is
now one set of functions both use:
- `render_shown`, the rendering of a normal form;
- `show_check`, the VM check of the normal form;
- `defs_hd`, the facts for the atoms' definitions;
- `shown_proof`, the `share` chain and the lambda that assembles the
  soundness proof: the shared definitions' list, the atom environment
  with them, its equalities, the conversion's facts (none outside a
  node), the facts for the definitions and for the shared definitions.
  It takes the final lemma (`g_adj` in a node, `g_show` elsewhere)
  applied to its other arguments, and what is made of the result
  (`adj_eq` elsewhere).

So the second route is the first with no conversion and equality for the
relation. Going further, running adjustments outside nodes through
`conv_one` itself, would need a law, which a family with no
substitution does not have, and a `g_adj` generalised over the relation,
so it is not done. The three materialised cases of `conv_one` (the
node's adjustment, a payload, the rest of a look-up) share their
plumbing the same way (`mat_proof`); for that, the `_mat` lemmas of
`NamesLaws` take the atom environment `Ae0` after the computed checks.
The proof terms are the same as before, but for one empty list less for
a node on a variable that the normal form renames (`g_var_var` now
fixes the shared definitions to none, as `g_lvar` does).

### 3. `names_apply` (done)

**What it is.** `names_apply` handles goals that mention `apply_var a v`
directly, for example in `Tests/NamesTests.v`:

```coq
apply_var (⟦ · \ x ⟧ : adj T (S N) N) bvar0 = Rename x
```

There, `T` is any family of terms with no substitution and no law.
Without a law there are no nodes, so this cannot go through step 3.

**What changed.** Its code repeated step 3.3's read-back and proof
assembly for the variable and term outcomes, about 50 lines. The
read-back is now shared (`look_var`, `look_term`), parametrised by the
final lemma: `g_lvar` and `g_lterm` here, `g_var_var` and `g_var_term`
in step 3.3, which also pass the conversion's facts. `names_apply`
keeps only the reification and the final step (`apply_var_rename`,
`apply_var_bind`); its proofs are unchanged.

### Smaller points

- **The law.** `SubstLaw` has three fields: `sl_var`, `sl_rel` and
  `sl_res`. `sl_rel` follows from `sl_res` given extensionality of
  substitution in the variables. That trades one field for another.
- **Ltac2 hygiene.** `Control.plus` leaves choice points: a later
  failure re-runs everything after every earlier `plus`, which is
  exponential. All uses are now `attempt`, built on `Control.case`, which
  leaves none. Any new code should use `attempt` too.

## Completeness

Completeness can be argued at three levels. The first two are
mechanised.

### 1. Adjustments (mechanised)

For adjustment expressions built from context forms, `⨾`, `⟦⟧` and
atoms, the normaliser decides equality in every comprehension model
consistent with the order facts. This is `HRefine.hn_eq_order_correct`,
from `CSound.cn_sound` and `CComplete.cn_complete`; the term model is the
normaliser's own words.

The display is a function of the normal word. So when two sides of `a =
b` are equal in all such models, they have the same normal word and the
same display, and `names; reflexivity` closes the goal.

With index atoms, a comprehension model also gives each index atom `j`
the value `csym j h x` of `h ^ j` (`Comp.csym`); its law is that it
ignores pops of labels known distinct from `h`. A model with a number
`ρ j` for each atom is an instance of this kind (`Comp.cinst`), and
concrete models are those. The term model reads `csym j h` as the stuck
look-up, so completeness holds as before, for these models: it treats
an index atom as opaque, as it does a label atom. It is complete for
equality at every number `j` only where that is the same thing, which
it is not always (section 3).

**Renamings** (`Core/RenComplete.v`). A comprehension model may read an
atom as any endomorphism, so the theorem above says nothing about
atoms that range only over renamings (`Renaming.v`). For those:
- *The fragment* (`afrag`): concrete labels (the bound label and named
  labels, no label atoms), no index atoms, no term atoms, and entries
  whose value is a variable, possibly shifted (`TVarE`, `TShiftE`; not
  a look-up through an adjustment, `TLookE`).
- *The claim* (`ren_complete`). Two expressions of the fragment that are
  equal however their atoms are read as raw adjustments of a family
  with no terms (raw renamings, unscoped) have the same normal word.
  So `hn_eq_t`, the decision `names` uses, proves them equal
  (`ren_complete_decision`; `ren_complete_noterm` for the family
  `{K & noterm K}` that `names` reads renamings in).
- *The proof* is a separation lemma (`probe_eq`): from two normal words
  it builds renamings for the atoms under which the words differ at
  some variable unless they are the same. Each renaming sends what its
  atom reads to one label `zs` fresh for the words, with a tag in the
  index (Cantor pairing):
  - a variable of the words, at atom `n`, becomes `zs` tagged
    `Done [n]`, and `Done d` passes every later step, collecting the
    atoms it meets;
  - `zs` tagged `Pend (n :: p)` is sent by atom `n` to `Pend p`, or,
    when `p` is empty, back to the variable of the words it carries.

  `Done []` gives the words' atoms; `Pend` with the first `j` atoms
  reads what the words do after their `j`-th atom. On concrete labels a
  normal word looks a variable up either to a variable or to a variable
  read through a suffix starting at an atom (`good`), which comes out
  tagged with that suffix's atoms. So, from the last atom backwards,
  each stretch between two atoms has the same look-ups in both words,
  and a stretch with no atom is determined by its look-ups (`seg_ext`:
  a normal stretch on concrete labels is sorted, so its entries and
  weakenings can be read off one label at a time). Raw adjustments are
  finite data, so the renamings act only below bounds computed from
  the two words.
- *Scoped atoms* (`Core/RenScoped.v`). An atom `r : renaming N M` is
  not any raw renaming: it sends `· ^ i`, `i ≥ N`, to
  `· ^ (i - N + M)`, and the other variables into scope `M`. So "equal
  for every instantiation by renamings of the atoms' types" is a weaker
  hypothesis than the one above, and the renamings built there move
  bound variables beyond an atom's scope. It still implies equal normal
  words (`ren_complete_scoped`; `ren_complete_renaming` for
  `Renaming.v`), for expressions typed by their atoms' scopes (`aty`,
  the types of the scoped primitives). A normal word of a typed
  expression is read within scopes (`wsc`, kept by the normaliser,
  `norm_wsc`): a variable in scope meets each atom within that atom's
  scope (`wsc_in`), and a bound variable out of scope only passes on to
  the next atom, or to the end, with its index shifted (`wsc_tail`). So
  the probing renamings can be scoped (`srho`: an atom tags only the
  bound variables in its scope, and sends a tag back only to a variable
  in its output scope); the stretch after an atom is determined by what
  it does with the variables in scope, and by its type for the others.
- *Not covered.* Label atoms (an equation that needs a case split on
  labels is not decided, see section 3), index atoms, `TLookE` entries
  and term atoms. `tests/renaming/run.sh` tests the scoped case at
  random. What is left is in [todo.md](todo.md), item 2.

### 2. Substitutions on opaque terms (mechanised)

**The fragment.** Terms built from opaque term atoms `u : T K` (each with
its scope), literal variables, and substitution `subst a t`, with
adjustments as in level 1.

**The claim.** For two nodes on the same atom or on literal variables,
the outputs of `names` are syntactically equal exactly when the two sides
are equal in the free substitution algebra over the atoms. Being initial,
that algebra validates exactly the equations that hold in every syntax.

**The proof** (`Core/CFree.v`).
- The free algebra's terms are named variables `hᵢ`, atoms and `t [a]`;
  its adjustments the identity, adjustment atoms, composition, the
  weakening `p_h` and the pairing `⟨σ, t⟩_h`. Its equations (`teq`,
  `seq`) are the σ-calculus's, one copy per label, with the labels the
  facts order commuting: projection and pairing are inverse
  (`p_h ∘ ⟨σ, t⟩_h = σ`, `h₀ [⟨σ, t⟩_h] = t`, `⟨p_h, h₀⟩_h = id`), a
  pairing composed is the pairing of the composites, substitution is an
  action of composition, and `hᵢ [p_h] = hᵢ₊₁`.
- `names` converts a substitution into a term before normalising: into
  a variable it is a look-up through the substitution, into a term with
  a payload it composes with the payload (`push`, `conv_t`). The result
  is an expression of level 1.
- Each equation holds in every comprehension model under the conversion
  (`free_model_sound`, one induction on the derivation), and in the term
  model an expression means its normal form (`CComplete.tm_norm_all`).
  So two terms equal in the free algebra have the same normal form
  (`free_complete_t`, and `free_complete_a` for adjustments). In
  particular `u [a] = u [b]` for an atom `u` only when `a` and `b` have
  the same normal word (`free_atom_payload`).
- The converse is soundness, which every proof `names` builds gives, in
  every syntax.

What is stated about `names` itself rather than proved: that its
reading of a goal (the reifier, in Ltac2) and its conversion of
payloads (`lawbase`'s three relations) are this conversion. The proofs
it builds check the first; the second is `Conv.conv_sound`.

### 3. What is not covered, and why

- **Equations that need a case split on labels.**
  - *Example.* `⟦ x; y | a ⟧ = ⟦ y; x | a ⟧`, lifting `a` past a
    binder for `x` and one for `y`, in either order
    (`NamesTests.lift_free_comm_cases`). It holds for all `x` and `y`:
    - if `x = y`, the two sides are the same;
    - if not, lifts on different labels commute.

    But no single normal form covers both cases.
  - *Why.* The normaliser's models (comprehension models) allow two
    labels with no order fact between them to be unrelated, so steps on
    them do not commute. Concrete labels are always equal or ordered, so
    the equation holds in every concrete model but not in every
    comprehension model.
  - *Workaround.* The user case-splits with `label_compare_spec x y`,
    which adds `x = y`, `label_lt x y` or `label_lt y x` to the context,
    and `names` then decides each case. (Many equations that look as if
    they need this do not. For example, `subst ⟦ y \ x ⟧ (subst ⟦ x \ y ⟧ t) = t`
    and opening a binder as `y` and then renaming `y` to `x` both go
    through without a split, and `STLC.v` no longer case-splits.)
  - *Possible fix.* Do the case split inside `names`. That is at most
    three cases per pair of unordered labels that matter, so exponential
    in the number of such pairs.
- **Variables that are not written out.**
  - *Example.* `subst ⟦ x := u ⟧ (tvar v)` for `v : var N` a variable of the
    context. The result depends on whether `v` is `x`, which is not
    known.
  - *What happens.* The node is treated like a node on an opaque term:
    its adjustment is normalised, but the node is not evaluated. So
    `subst a (tvar v) = subst b (tvar v)` is decided when `a` and `b` have the
    same normal form. It is not decided when they agree only on the one
    variable `v`.
  - *Variables computed from one (done).* A sort's variable at a
    renaming, `tvar (rn_var r v)`, is read as the substitution it is,
    `rename r (tvar v)`; so `tvar (rn_var ⟦ \ x as _ ⟧ v)` (what
    `Context.has_cons_cases` gives) is `subst ⟦ \ x as _ ⟧ (tvar v)`
    and `tvar (rn_var ⟦ \ · as _ ⟧ v)` is `subst ⟦ \ · as _ ⟧ (tvar v)`.
    The node takes part in chains and evaluation
    like any other: under `σ` it fuses
    (`subst (⟦ \ x as _ ⟧ ⨾ σ) (tvar v)`), and under `⟦ x := u ⟧` it is
    `tvar v`. What is left a substitution by a renaming is shown as the
    variable again (step 6), so `names` leaves
    `tvar (rn_var ⟦ \ x as _ ⟧ v)` and `tvar (rn_var r v)`.
    - *Why a lemma.* For an opaque `v` the two sides are not
      convertible, so the reading is not by conversion: `rn_var` has a
      lemma (`RenamingBase.tv_rn_var`), stated for any `Subst T tv`,
      whose right side is a substitution the reader then reads as usual
      (`SingleNames.var_read`). The view's proof is the lemma, composed
      with the substitution's reading.
    - *How it is found.* The reader, at a subterm that is not a
      substitution, looks at its last argument: when that is an
      application of a function in `SingleNames.var_laws` (a fixed list), with the
      lemma's number of arguments, the sort's instance is found from
      the term's family by instance search (`Subst T _`, once per family
      and call), and the subterm must be the lemma's left side
      (`tv K (f ā)`, or the constructor `tv` unfolds to). A subterm
      with no such argument costs a head comparison; a goal with no
      substitution of the core is looked through once more, for the
      functions, before `names` decides it has nothing to read. The
      functions are a fixed list: `rn_var` and its lemma are in
      `Core/RenamingBase.v`, which `Names` and `SingleNames` load
      (`Renaming.v` re-exports it).
    - *As an adjustment's entry.* `⟦ y := tvar (rn_var r v) ⟧` is read
      the same way (step 3.2): its term is `tvar v` with the payload
      `to_adj r`, which composes with what follows, so, with the labels `"x"` and `"y"`,
      `subst ⟦ "y" := tvar (rn_var ⟦ \ "x" as _ ⟧ v) ⟧ (rename ⟦ \ "x" as _ ⟧ t)`
      and `rename ⟦ \ "x" as _ ⟧ (subst ⟦ "y" := tvar v ⟧ t)` have one normal
      form, `subst ⟦ "y" := tvar (rn_var ⟦ \ "x" as _ ⟧ v) | ⟦ \ "x" as _ ⟧ ⟧ t`
      (the payload shown as the variable, step 6), and
      `subst ⟦ "x" := u ⟧ (subst ⟦ "y" := tvar (rn_var ⟦ \ "x" as _ ⟧ v) ⟧ t)` is
      `subst ⟦ "y" := tvar v; "x" := u ⟧ t`. Only a node's adjustment is
      read so: outside a node (`a ⨾ b = c`) adjustments are compared by
      equality, and `⟦ y := tvar (rn_var r v) ⟧` and the entry `tvar v`
      with the payload `to_adj r` are different adjustments, which agree
      only under a substitution. A goal that had `rn_var`
      may leave a renaming to show (step 6 and `Renaming.rn_show`) even
      with `noterm` not written, `r` being an atom.
    - *What is not shown.* A contraction onto a variable that is not
      written out (`y ^ n` with `n` symbolic, an opaque `w`, or
      `rn_var r w` that does not evaluate): what follows `as` in a form
      is a slot, never a variable, and such a variable is not the
      output of any form, so the entry stays a term,
      `⟦ x := tvar (y ^ n) ⟧`, and a renaming `rename r (subst ⟦ x :=
      tvar (y ^ n) ⟧ t)` stays a substitution, `subst (⟦ x := tvar
      (y ^ n) ⟧ ⨾ to_adj r) t`. The same holds of an entry whose
      variable is looked up through an atom, `⟦ x := subst r (tvar y) ⟧`
      or `⟦ x := tvar (rn_var r y¹) ⟧`: it stays as written.
- **Substitutions under a binder that uses the bound variable.**
  - *Example.* `map (fun z => subst ⟦ x := tvar z ⟧ t) l`. The node
    `subst ⟦ x := tvar z ⟧ t` mentions the bound `z`.
  - *Why.* A rewrite cannot abstract a subterm that mentions a bound
    variable, so the pass only takes closed nodes. A node under a binder
    that does not mention the binder is fine. Normalising the body with
    `z` a local variable gives `∀ z, B z = B' z`, and
    `(fun z => B z) = (fun z => B' z)` from it is functional
    extensionality.
  - *What is done.* Two cases need no extensionality, and `names` takes
    both:
    - *The function argument of an operation with a congruence for
      pointwise equal functions*, `map f l = map g l` from
      `∀ z, f z = g z` (`map_ext`, proved by induction on `l`).
      Before the pass, each closed application `F p̄ (fun z => B) q̄`
      of an operation listed in `SingleNames.binder_congr` (`map`,
      `flat_map` and `filter`) whose body uses `z` is
      rewritten as a whole (`binder_pass`): `B z` is normalised by
      `names` itself with `z` a local variable (`Constr.in_context`, on
      the goal `B z = ?r`, `?r` then `B' z`), and the congruence at
      `fun z => (that proof)` gives the equation. Nested binders are
      taken by the run on the body. The list is fixed (`names` has no
      hooks); another operation is added to it there, its congruence
      stated as `map_ext` is. A goal with none of the listed operations pays
      one look (by the matcher) for each, and one look in all when it
      has no `fun` (`Tests/BinderTests.v`).
    - *The quantifiers of a hypothesis*, `names in H` for
      `H : ∀ x̄, Q x̄`: `Q x̄` is normalised with `x̄` local variables
      (on the goal `Q x̄ -> ?r`), and `fun x̄ => e x̄ (H x̄)` replaces
      `H`, at `∀ x̄, Q' x̄`. The binders opened are the leading ones
      that are variables, not premises; a premise ends them, and what
      follows it is normalised as an implication, so a quantifier after
      a premise (`∀ x, A x -> ∀ y, B x y`) is not opened. In the goal,
      `intros` does the same.
  - *What is not.* Any other binder: a `fun` under an operation with no
    congruence listed, or one whose congruence is not `map_ext`'s
    shape (several binders at once, as `fold_right`'s
    `fun a acc => …`, or a premise such as `In z l`), and `∃` and other
    binders in a proposition, where only an equivalence would do.
- **Adjustments that are equal only as substitutions.**
  - *Example.* `⟦ · := (subst r u) | a ⟧` and `⟦ · := u⟨| r ⟩ | a ⟧`
    send the bound variable to the same term, but are different
    adjustments: an adjustment is data, a map from variables to
    variables or to terms with payloads. So `names` does not prove them
    equal, and an equation between them is false. Inside `subst … t`
    the two are the same, and `names` proves `subst … t = subst … t`.
    `Examples/Interp.v` met this. Weakening an environment of values
    weakens each value, so the substitution an environment means,
    `esub (ewk x ρ)`, has entries `subst ⟦ \ x as _ ⟧ q`, where
    `⟦ x | esub ρ ⟧` has `q` with a weakening payload.
  - *Workaround.* State such a fact at every variable,
    `srel (fun K => eq) σ τ` (`ScopedRel.v`), and use it through
    extensionality, `subst_seq`. That is proved for each syntax by
    induction on terms, in six lines.
  - *Possible fix.* Extensionality as a library theorem for lawful
    syntaxes, from the square law (`SingleLaws.kl_eq`), as
    `SingleNamesLaws.asub_rv` already does for results equal at every
    depth.
- **Equations that hold for every value of an index atom, but not for
  an opaque one.**
  - *Example.* `subst ⟦ x := (tvar (x ^ j)) ⟧ (tvar (x ^ j))` and
    `subst ⟦ x := (tvar (x ^ 0)) ⟧ (tvar (x ^ j))`
    (`IndexTests.opaque`, `CComplete.opaque_instances`). At `j = 0` both
    are `x ^ 0`; at `j = k + 1` both are `x ^ k`. But for an opaque `j`
    both are stuck at the entry of `x`, with different payloads, so they
    have different normal forms (`CComplete.opaque_normal_forms`).
  - *Why.* Complete normal forms for every `j` would need case trees on
    `j` (the `k`-th entry read at `j = k`, the rest at `j ≥ m`), with an
    η rule for a redundant case. Labels are treated the same way: an
    equation that holds only by a case split is not decided.
  - *Workaround.* `destruct j` first; `names` decides each case.
- **Index arithmetic other than `S`.** `j + 1` is an atom of its own,
  not `S j`: `x ^ (j + 1)` and `x ^ S j` are different variables to
  `names` (decided: not supported; `j + 1` does not compute to `S j` for an
  opaque `j`, and `names` does not reason about `Nat.add`).
- **Atoms equal only up to computation.**
  - *Example.* An atom `f (1 + 1)` against `f 2`.
  - *Why.* Atoms are compared syntactically: no reduction happens when
    reifying. So these two are different atoms, and an equation that
    needs them equal is not decided.
  - *Workaround.* The user normalises those subterms first.

## Benchmarks

The families below run on the current branch ("now"), on 86e4e1f
(before step 3 rewrote all nodes at once, step 5 became a conversion and
the proofs were built by the rules above) and on the commit before the
single-pass work (20ed942, "old").
`tests/bench/names/run.sh FAMILY N…` runs them. The goals have the form
`P (…) -> True`, so `names` has one rewrite to make. Times are tactic
time + `Qed`; for MO and MV, `cbn` comes first and is not counted. A dash
means not measured. "Rewrite by type" is the figure before the
variable-path fix described under "Problems found". Timings on this
machine vary by about 10% between runs.

| family | n | now | 86e4e1f | old |
|---|---|---|---|---|
| D: chain of n singletons, adjustment only | 100 | 0.18 + 0.16 s | 0.19 + 0.17 s | 0.44 + 0.12 s |
| | 1000 | 3.0 + 1.3 s | 3.3 + 1.7 s | 4.5 + 2.4 s |
| PC: chain of n pairs | 50 | 0.94 + 0.84 s | 0.98 + 0.94 s | 1.4 + 1.1 s |
| PN: an opaque term under a chain of n pairs | 30 | 0.65 + 0.40 s | 1.2 + 0.74 s | — |
| | 60 | 2.0 + 1.5 s | 3.6 + 1.7 s | — |
| VR: a variable through n renamings | 300 | 1.2 + 0.15 s | 1.6 + 0.20 s | 2.4 + 0.34 s |
| VT: a variable through n `x := tvar y` | 10 | 0.14 + 0.01 s | 0.15 + 0.04 s | 35 s |
| | 100 | 0.57 + 0.10 s | 0.68 + 0.47 s | — |
| | 300 | 1.6 + 0.41 s | 2.1 + 2.7 s (rewrite by type: 18.5 s) | — |
| VA: as VT, ending in an atom (a stuck look-up) | 300 | 1.5 + 0.45 s | 3.1 + 2.8 s | n = 5: 1.7 s |
| NS: substitutions nested n deep in a payload | 10 | 0.18 + 0.04 s | 0.29 + 0.10 s | 2.8 + 2.0 s |
| | 30 | 0.40 + 0.36 s | 1.4 + 1.1 s | — |
| | 60 | 1.6 + 1.2 s | 4.6 + 5.4 s | — |
| SN: n nested substitutions on an opaque term | 30 / 100 | 0.34 + 0.09 / 3.2 + 0.82 s | 0.54 + 0.21 / 2.9 + 1.0 s | n = 4: > 100 s |
| MO: n opaque subterms under one n-entry substitution | 10 / 20 | 0.81 + 0.08 / 3.2 + 0.33 s | 1.4 + 0.20 / 8.0 + 1.1 s | n = 7: > 150 s |
| MV: n variables under one n-entry substitution | 10 / 20 | 0.64 + 0.13 / 3.6 + 0.47 s | 1.5 + 0.31 / 8.5 + 1.4 s | n = 7: > 150 s |

**Against 485ac17** (the tactic just after it was optimised, before the
work on several sorts), run alternately on one machine, best of three;
tactic + `Qed`, with `cbn` first for MV and MO:

| family | n | 485ac17 | ed1d49f | now |
|---|---|---|---|---|
| D | 100 / 300 | 0.18 + 0.16 / 0.72 + 0.33 s | 0.20 + 0.17 / 0.67 + 0.33 s | 0.20 + 0.17 / 0.69 + 0.33 s |
| PC | 50 | 1.07 + 0.93 s | 1.14 + 0.87 s | 1.19 + 0.89 s |
| PN | 30 / 60 | 0.70 + 0.46 / 2.3 + 1.7 s | 0.68 + 0.57 / 2.25 + 2.08 s | 0.61 + 0.61 / 2.23 + 2.08 s |
| SN | 30 / 100 / 200 | 0.41 + 0.12 / 3.6 + 0.93 / 12.6 + 3.5 s | 0.15 + 0.06 / 0.65 + 0.20 / 1.80 + 0.41 s | 0.10 + 0.06 / 0.31 + 0.31 / 0.77 + 0.54 s |
| VR | 300 | 1.37 + 0.16 s | 0.28 + 0.12 s | 0.16 + 0.12 s |
| VT | 100 / 300 | 0.64 + 0.11 / 1.76 + 0.43 s | 0.27 + 0.11 / 0.69 + 0.42 s | 0.16 + 0.18 / 0.55 + 0.42 s |
| VA | 300 | 1.71 + 0.46 s | 0.68 + 0.43 s | 0.56 + 0.43 s |
| NS | 30 / 60 | 0.46 + 0.42 / 1.67 + 1.46 s | 0.63 + 0.15 / 1.38 + 0.27 s | 0.23 + 0.14 / 0.66 + 0.27 s |
| MV | 10 / 20 | 0.11 + 0.76 + 0.11 / 0.18 + 4.2 + 0.61 s | 0.12 + 0.27 + 0.08 / 0.09 + 0.92 + 0.34 s | 0.11 + 0.21 + 0.08 / 0.10 + 0.74 + 0.26 s |
| MO | 10 / 20 | 0.02 + 0.77 + 0.10 / 0.14 + 3.8 + 0.42 s | 0.11 + 0.19 + 0.03 / 0.15 + 0.73 + 0.07 s | 0.11 + 0.07 + 0.03 / 0.16 + 0.16 + 0.08 s |
| MB | 10 / 20 | — | 0.34 + 0.62 + 0.17 / 1.90 + 1.47 + 0.59 s | 0.34 + 0.37 + 0.21 / 1.86 + 0.77 + 0.53 s |

ed1d49f is the version before the normaliser read substitutions itself
(the reading passes then rewrote the goal first); "now" is with the
reader, both columns from one paired run (best of three).

On a syntax of several sorts, FC (System F: `M` under n pairs
`tsubst bᵢ (subst aᵢ ·)`, each type substitution commuted inside the term
substitutions before it) was read by passes over the goal until 5861970,
and is now read by the reader, which sorts the stack itself:

| FC | n | 5861970 | now |
|---|---|---|---|
| | 5 | 1.39 + 0.27 s | 0.89 + 0.26 s |
| | 10 | 7.45 + 1.27 s | 3.00 + 1.05 s |
| | 20 | 71.5 + 9.2 s | 16.3 + 6.2 s |

Written out, the reader's proof repeats the stacks at each step (FC 10
1.6 s, FC 20 14.9 s); bound once by `let`s, it is the times above. The
functions in a commuting step's proof (`fun k u => …`, a display and a
proof for each payload) are built with `Names.lam_in`, which closes the
body over its variables without type checking it: built by `refine` in
`Constr.in_context`, the body was type checked, which was half of FC's
time (FC 20 32.9 s; FC 5's `Qed` was then 0.38 s). The examples of several sorts compile in 3.65 s (System F,
from 3.77 s) and 3.81 s (Regions, from 4.00 s).

The `Qed` times move by up to 50 ms from one run to the next with the
garbage collector, and with what the tactic allocated before them: with
the reader, the tactic allocates less, and SN 100's `Qed` reads 0.31 s
against ed1d49f's 0.20 s, VT 100's 0.18 s against 0.11 s, MB 10's 0.21 s
against 0.17 s; with the collector all but off
(`OCAMLRUNPARAM=s=64M,o=1000`), the same proofs check in 0.21 / 0.21,
0.115 / 0.104 and 0.171 / 0.167 s (now / ed1d49f; SN 200 0.43 / 0.40 s),
the kernel's work the same. An earlier change read the same way (VT 100
with the default settings 0.27 + 0.11 s, its previous version 0.19 +
0.18 s; with a larger minor heap, both 0.21 + 0.11 s). What is slower: PN's `Qed` (its nodes carry the
law, nine arguments, and the scopes of `first (restr …)`), MO 10's `cbn` (it now stops at `var_at`), and D's tactic by the
probes for the core's substitutions (about 2 ms each at D 100). Nested substitutions' terms are shared by `let`s in the proofs
(`term_sharing`), which took NS 60's `Qed` from 3.5 s to 0.28 s, and the
node pass tests heads before reading a term (`node_cand`).

Step 2 was `autorewrite` with the syntax's hints, and most of SN, MO and
MV (SN 100 2.8 of 3.2 s, MO 20 2.4 of 3.2 s, MV 20 2.5 of 3.6 s). With
the law read from the syntax's instances, step 2 is `change`: SN 100 0.68 + 0.18 s, SN 200
2.0 + 0.34 s (about 14 s before), MO 20 1.3 + 0.06 s, MV 20 1.4 + 0.36 s,
NS 60 0.69 + 1.2 s.

Earlier recorded baselines were D100 at 0.46 + 0.35 s, D300 at 1.5 +
1.1 s and D1000 at 6.5 + 4.6 s.

**Problems found.**
- **Ltac2 traversals of labels (fixed).** Labels are string literals,
  and they are most of a goal: PN 60's goal after step 3 is 191k nodes,
  140k of them `String`, `Ascii`, `bool`, `positive` and `nat`
  constructors. An Ltac2 traversal costs 5–15 µs a node, so every pass
  over the goal (finding nodes, abstracting occurrences, `names_post`)
  now skips literals (`is_lit`).
- **`autorewrite` per node (open).** Each step of `autorewrite` finds
  one instance, abstracts its occurrences and type-checks a motive the
  size of the goal: 50–100 ms a step on SN 200, MO 20 and MV 20. Step 3
  no longer rewrites this way (above), and step 5 no longer rewrites at
  all; step 2 no longer does either, now that the law is read from the
  syntax's instances (above). The lifting rewrites of step 1 still are
  `autorewrite`.
- **Exponential backtracking (fixed).** `Control.plus` leaves a choice
  point, so a failure after it re-ran the code that followed every
  earlier `plus`, including the reifier's. This is what made the old
  version's VT and MO figures explode. All uses are now `attempt`, built
  on `Control.case`.
- **The type of a large proof (fixed).** The rewrite for a node on a
  variable took the type of its whole proof term. `Constr.type`
  type-checks it, which cost 6–7 s at VT 200. The proof is now asserted
  without a check and rewritten from the hypothesis, as the other
  rewrites already were (`rewrite_by`).
- **Exponential materialisation (fixed).** This was behind SN, MO and
  MV. See "What could be simpler", section 1.
- **The VM compiling the term table (fixed).** The display's checks
  were stated with `List.length` of the term table, so the VM compiled
  every term to count them. NS's table holds its nested terms, so this
  was quadratic: NS 30's `Qed` went from 4.6 s to 1.1 s once the checks
  were stated with the counts as numerals (the kernel relates the two by
  conversion, which only walks the list).
- **Superlinear per-node rewriting (fixed in steps 3 and 5).** MO and MV
  grew faster than their output (MO 10 → 20: 1.7 → 9.4 s): each node was
  rewritten separately, and each rewrite traversed the goal. Step 3 now
  rewrites all nodes together; what remains is step 2 (above).
- **Elaborating quotations (fixed).** Building each proof as an Ltac2
  quotation with the term table and the facts antiquoted had the
  elaborator walk them as trees: 2.5 s of NS 60's 3.2 s in step 3. Now
  closed definitions (rules above).
- **Typing the term table per fact (fixed).** NS 60's `Qed` was 4.5 s, 3.3 s
  of it the conversion facts: the kernel typed the term table (quadratic
  as a tree, on NS) once per fact, and reduced each fact's predicate. Now
  1.2 s (rules above). The same fix took VT 300's `Qed` from 2.7 to 0.41 s
  and VA 300's from 2.8 to 0.45 s.
- **Superlinear deep nesting (fixed).** The `Qed` side was the VM issue
  and the per-fact typing above. On the tactic side, the term table
  compares a new term with each entry in turn (`tbl_add`; variables are
  keyed by name). Keying the rest was measured and is not worth it: the
  comparison is `Constr.equal`, native and fast, and a key computed in
  Ltac2 costs more than the scan (VT 300: reification 0.33 s in all).
- **Typing each lift (fixed).** On a term under `k` binders, what `cbn`
  leaves is `a` lifted `k` times (`⇑⇑…a`); emptying a descent wrote the
  lifts with a quotation each, typing the growing term every time: 0.62 s
  for one substitution 20 binders deep, 5 s of `names`' 6.3 s on MB 20
  (`tests/bench/names`, family MB). The lift is now elaborated once and
  instantiated (`liftn_c`): MB 20 1.7 s, MB 30 3.6 s (21 s before).
- **Failing patterns before each nested payload (fixed).** The node
  pass tests each node's adjustment for substitutions with the matcher
  before converting it (an Ltac2 traversal of an adjustment with nothing
  in it costs far more: without the test, VR 300 took 0.60 s, not
  0.29 s). When `cbn`'s residue is in the goal, the test tried the
  laws' forms (`lsub`, `gfsub`) first, which are not there before
  `names`, so each level of nesting paid two whole traversals before
  `asub` matched: on NS 60's goal, that pass was 2.0 s. With the user's
  forms first, a nested one stops the test at once: 0.5 s. Without the
  residue the pass tested only the user's forms already, so the NS
  family itself is unchanged.

### Index atoms

Reading `x ^ (j + n)` with an index atom (the `follow` case, the extra
field in values, the index table) was measured against the commit
before it (749e205), each family twice, alternating (tactic + `Qed`,
seconds):

| family | n | before | after |
|---|---|---|---|
| D | 300 | 0.69 + 0.30 | 0.72 + 0.31 |
| PN | 60 | 2.00 + 1.64 | 1.94 + 1.65 |
| SN | 100 | 0.40 + 0.25 | 0.39 + 0.25 |
| VR / VT / VA | 300 | 0.23 / 0.65 / 0.65 + 0.12 / 0.46 / 0.49 | 0.23 / 0.64 / 0.63 + 0.12 / 0.46 / 0.53 |
| NS | 60 | 0.38 + 0.22 | 0.38 + 0.22 |
| MV / MO | 20 | 0.81 / 0.32 + 0.28 / 0.07 | 0.85 / 0.33 + 0.30 / 0.07 |
| RA | 240 | 1.45 + 1.34 | 1.41 + 1.28 |
| RN | 120 / 240 / 300 | 0.63 / 1.38 / 2.24 + 0.49 / 1.40 / 2.13 | 0.64 / 1.55 / 2.16 + 0.50 / 1.35 / 2.10 |
| US / UX / RB | 320 / 100 / 100 | 0.51 / 0.11 / 0.02 + 0.09 / 0.03 / 0.04 | 0.51 / 0.11 / 0.02 + 0.09 / 0.03 / 0.04 |

RN 240's tactic is the one difference above noise, and it is not a
cost that grows: RN 120 and RN 300 are unchanged or faster, and the
step that takes RN's time, the VM run of `hshowDN` on the node, takes
the same time in both on the same term (0.70 s), read back or not.

### Look-ups that keep a step

A look-up keeps a step when it meets a step it cannot pass: one on a
label not known distinct from the looked-up one, that is, a label
variable with no order fact. With concrete labels only, no look-up keeps
a step except at an atom, where the payload is the rest of the word,
built at once, so none of the families above has one. Two families with
label variables do:

- **LE**: eight label variables `a0`…`a7` with no facts, `n` entries
  `a(k+1) := a(k)` each followed by a weakening of `a(k)`. Every look-up
  keeps a step and walks to the end of the word to build its payload
  (`renU` in `proto/comprehension/hcost.py`), so `HNorm` is quadratic.
- **LX**: label variables `x`, `yᵢ` and `cᵢ` with facts `yᵢ < x`; `n`
  entries `yᵢ := x`, then `n` weakenings on the `cᵢ`. Every look-up of
  `x` passes the entries and keeps the same weakening, the first, with
  the same payload (`advX` in `hcost.py`).

| family | n | tactic + `Qed` |
|---|---|---|
| LE | 100 / 200 | 0.38 + 0.23 / 0.70 + 0.50 s |
| LX | 50 / 100 | 0.17 + 0.17 / 0.32 + 0.20 s |

(Elaborating the statements themselves takes longer than `names`: LE
200 about 7 s, LX 100 about 9 s; this is not counted.)

**Memoising payloads per label and cell (measured, not done).** A
look-up's payload depends only on its label and on the cell where it
keeps its first step, not on the index, so it can be memoised on that
pair. A prototype (`follow` with the memo in the hash-consing table, a
map from the cell's id to the payloads found there, unverified, outside
the library) gives the same normal forms as `HNorm`; its cost under
`vm_compute`, against `HNorm`'s (user time, seconds):

| family (`hcost.py`) | n | `HNorm` | memoised |
|---|---|---|---|
| `advX` (as LX) | 200 / 400 / 800 | 0.018 / 0.09 / 0.31 | 0.008 / 0.04 / 0.14 |
| `advL` (`m` labels each of three kinds, `m²` facts) | 99 / 198 | 0.06 / 0.48 | 0.004 / 0.013 |
| `renU` (as LE) | 200 / 1000 | 0.044 / 1.1 | 0.044 / 1.1 |
| `chain`, `blocked`, `absorbL`, `wideWE`, `payL`, `advC`, `advN`, `manyB` | | | unchanged |

The memo is hit only when several look-ups of one label keep their first
step at one cell: in `hcost.py`'s families that happens in `advL` and
`advX` alone, in every other family each such look-up keeps its first
step at a cell of its own. In `names`, LX 100's two runs of the
normaliser (the tactic's and `Qed`'s) would save about 0.02 s of
0.52 s, and LE nothing. Where look-ups that keep a step cost time, as
in LE, the time is the walk to the end of the word after the first kept
step, to find steps that can still be passed; a memo per label and cell
does not shorten it. Shortening it needs a summary per cell of the
labels still to come (the `fast` lookups of `hcost.py`), which every
`hcons` would pay for, in families with no such look-up too. So neither
is in `HNorm`.
