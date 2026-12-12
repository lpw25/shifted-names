(** * The laws [names] uses

    The substitution laws ([SubstLaw], [FamLaw]), the nodes [csubst] and
    [fsubst], and the lemmas behind the proofs the [names] tactic builds
    ([Names]). *)
From Stdlib Require Import NArith List String Arith Bool StrictProp.
Open Scope bool_scope.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Indexed Syntax Normalise HConcrete HShow Braun HShowB Conv MatShow GPMap.
From ShiftedNames.Core Require HNorm.
Import ListNotations.

(** ** Syntaxes

    A syntax is a family of terms [term K] (with the bound variables of
    scope [K]), its variables [tv] and its substitution [sub].  A
    substitution [t [a]], as [names] sees it, is the node [csubst L a t],
    which carries [term], [tv], [sub] and the law [L] that lets [names]
    evaluate and change payloads, as arguments [names] reads and passes
    on, never unfolds: substituting into a variable gives what the
    adjustment sends it to ([sl_var]), and substitutions whose results on
    each variable are related by
    [drel (lawbase tv sub)] are equal ([Conv]): a term that is a
    substitution [u [c]] with [u] with [c] in its payload, a term that is
    a variable with a look-up through its payload, a term with a payload
    [u⟨c⟩] with [u [c]], also inside payloads and in steps.  A syntax's
    substitution is the node by conversion ([SingleNames]'s step 2);
    after, the node is [sub] again, by conversion ([names_post]). *)
Record SubstLaw (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
  : Prop := {
  sl_var : forall N M (a : adj term N M) (v : var N),
    sub N M a (tv N v) = Indexed.eval (tv M) (fun K ρ u => sub K M ρ u) a v;
  sl_rel : forall N M (a a' : adj term N M),
    (forall v : var N, drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
    forall t, sub N M a t = sub N M a' t;
  sl_res : forall N N' M (a : adj term N M) (v : var N) (a' : adj term N' M) (v' : var N'),
    drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v')) ->
    sub N M a (tv N v) = sub N' M a' (tv N' v');
  sl_id : forall N (t : term N), sub N N identity t = t;
  sl_comp : forall N M P (a : adj term M P) (b : adj term N M) (t : term N),
    sub M P a (sub N M b t) = sub N P (compose a b) t }.

(** A sort's substitution, as the user declares it: its terms [T], its
    variables [tv], its substitution [subst a t] and their laws; the
    context library finds the instance from [T]. *)
Class Subst (T : nat -> Type) (tv : forall K, var K -> T K) := {
  subst : forall {N M}, adj T N M -> T N -> T M;
  subst_law : SubstLaw T tv (@subst) }.

Arguments subst {T tv _ N M} a t.

Definition csubst {term tv sub} (L : SubstLaw term tv sub) {N M} (a : adj term N M) (t : term N) : term M :=
  sub N M a t.

(** A chain of substitutions [t [a₁] … [aₙ]] as data: applied one after
    the other ([fch_apply]), it is one substitution by the composite
    ([fch_comp]); one lemma, proved once ([fch_fuse]). *)
Inductive fchain {term : nat -> Type} : nat -> nat -> Type :=
| FOne {N M} (a : adj term N M) : fchain N M
| FCons {N K M} (a : adj term N K) (rest : fchain K M) : fchain N M.
Arguments fchain term : clear implicits.

Fixpoint fch_apply {term tv sub} (L : SubstLaw term tv sub) {N M} (l : fchain term N M) : term N -> term M :=
  match l in fchain _ N M return term N -> term M with
  | FOne a => fun t => csubst L a t
  | FCons a rest => fun t => fch_apply L rest (csubst L a t)
  end.

Fixpoint fch_comp {term} {N M} (l : fchain term N M) : adj term N M :=
  match l in fchain _ N M return adj term N M with
  | FOne a => a
  | FCons a rest => compose (fch_comp rest) a
  end.

Lemma fch_fuse {term tv sub} (L : SubstLaw term tv sub) {N M} (l : fchain term N M) (t : term N) :
  fch_apply L l t = csubst L (fch_comp l) t.
Proof.
  revert t; induction l as [N M a|N K M a rest IH]; intros t; cbn [fch_apply fch_comp]; [reflexivity|].
  rewrite IH; unfold csubst; apply (sl_comp _ _ _ L).
Qed.

Lemma csubst_rel {term tv sub} (L : SubstLaw term tv sub) {N M} (a a' : adj term N M) :
  (forall v : var N, drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, csubst L a t = csubst L a' t.
Proof. apply (sl_rel _ _ _ L). Qed.

(** A node substituting into a variable, evaluated from what its
    adjustment's result is related to: a variable, a term with its
    payload (as a node), or the result of another node on a variable.
    [names] recognises a term that is a variable syntactically: [tv K w],
    or what [tv] unfolds to. *)
(** A rendering with shared definitions, as data: [nest] gives the
    rendering, and [chain_intro] proves a property of it from one of its
    root, the definitions as variables, with one step for each.  (The
    proof [names] builds mentions each definition once.) *)
Inductive chain {T : nat -> Type} {N M : nat} : Type :=
| CRoot (b : adj T N M)
| CShare {K L} (d : adj T K L) (k : adj T K L -> chain).
Arguments chain T N M : clear implicits.

Fixpoint nest {T N M} (c : chain T N M) : adj T N M :=
  match c with CRoot b => b | CShare d k => Indexed.share d (fun r => nest (k r)) end.

Fixpoint chain_all {T N M} (P : adj T N M -> Prop) (c : chain T N M) : Prop :=
  match c with CRoot b => P b | CShare d k => forall r, adj_raw r = adj_raw d -> chain_all P (k r) end.

Lemma chain_intro {T N M} (P : adj T N M -> Prop) (c : chain T N M) : chain_all P c -> P (nest c).
Proof.
  induction c as [b|K L d k IH]; cbn [chain_all nest]; [exact (fun H => H)|].
  intros H; rewrite share_eq; apply IH, H; reflexivity.
Qed.


(** A node substituting by the identity is its term. *)
Lemma node_id {term tv sub} (L : SubstLaw term tv sub) {N} (t : term N) : csubst L identity t = t.
Proof. apply (sl_id _ _ _ L). Qed.

(** Another family [T] substituted by the syntax's adjustments ([tsub],
    computations by values, terms by types, …): adjustments whose results
    are related substitute alike, the identity does nothing, and two
    substitutions are one by the composite.  Its nodes, [fsubst], have no
    variable of the syntax as their term, so only these are needed. *)
Record FamLaw {term tv sub} (L : SubstLaw term tv sub) (T : nat -> Type)
    (tsub : forall N M, adj term N M -> T N -> T M) : Prop := {
  fl_rel : forall N M (a a' : adj term N M),
    (forall v : var N, drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
    forall t, tsub N M a t = tsub N M a' t;
  fl_id : forall N (t : T N), tsub N N identity t = t;
  fl_comp : forall N M P (a : adj term M P) (b : adj term N M) (t : T N),
    tsub M P a (tsub N M b t) = tsub N P (compose a b) t }.

(** Substitution of one sort's variables in another family, as the user
    declares it: [A]'s substitutions (by its [Subst] instance) acting on
    [T]'s terms, and their laws (types substituted in terms, values in
    computations). *)
Class SubstOn (A : nat -> Type) {tvA : forall K, var K -> A K} {SA : Subst A tvA} (T : nat -> Type) := {
  subst_on : forall {N M}, adj A N M -> T N -> T M;
  subst_on_law : FamLaw (@subst_law A tvA SA) T (@subst_on) }.

Arguments subst_on {A tvA SA T _ N M} a t.

(** Two substitutions of [T] are one, by the composite. *)
Lemma subst_on_comp {A tvA SA T} (I : @SubstOn A tvA SA T) {N M P} (c : adj A M P) (b : adj A N M) (t : T N) :
  @subst_on A tvA SA T I M P c (@subst_on A tvA SA T I N M b t) = @subst_on A tvA SA T I N P (compose c b) t.
Proof. exact (fl_comp _ _ _ (@subst_on_law A tvA SA T I) N M P c b t). Qed.

(** An adjustment's payloads mapped twice, by maps whose composite is
    [f]: mapped by [f]. *)
Lemma pmap_fuse {T V U : nat -> Type} (h : forall K, V K -> U K) (g : forall K, T K -> V K)
    (f : forall K, T K -> U K) (E : forall K u, h K (g K u) = f K u) {N M} (a : adj T N M) :
  pmap h (pmap g a) = pmap f a.
Proof. rewrite pmap_pmap; exact (pmap_ext _ _ E a). Qed.

Definition fsubst {term tv sub} {L : SubstLaw term tv sub} {T tsub} (FL : FamLaw L T tsub) {N M}
    (a : adj term N M) (t : T N) : T M :=
  tsub N M a t.

Lemma fsubst_rel {term tv sub} {L : SubstLaw term tv sub} {T tsub} (FL : FamLaw L T tsub) {N M} (a a' : adj term N M) :
  (forall v : var N, drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, fsubst FL a t = fsubst FL a' t.
Proof. apply (fl_rel _ _ _ FL). Qed.

Lemma fnode_id {term tv sub} {L : SubstLaw term tv sub} {T tsub} (FL : FamLaw L T tsub) {N} (t : T N) :
  fsubst FL identity t = t.
Proof. apply (fl_id _ _ _ FL). Qed.

(** A chain of the family's substitutions, as [fch_apply]. *)
Fixpoint ffch_apply {term tv sub} {L : SubstLaw term tv sub} {T tsub} (FL : FamLaw L T tsub) {N M}
    (l : fchain term N M) : T N -> T M :=
  match l in fchain _ N M return T N -> T M with
  | FOne a => fun t => fsubst FL a t
  | FCons a rest => fun t => ffch_apply FL rest (fsubst FL a t)
  end.

Lemma ffch_fuse {term tv sub} {L : SubstLaw term tv sub} {T tsub} (FL : FamLaw L T tsub) {N M}
    (l : fchain term N M) (t : T N) :
  ffch_apply FL l t = fsubst FL (fch_comp l) t.
Proof.
  revert t; induction l as [N M a|N K M a rest IH]; intros t; cbn [ffch_apply fch_comp]; [reflexivity|].
  rewrite IH; unfold fsubst; apply (fl_comp _ _ _ FL).
Qed.

Lemma node_look {term tv sub} (L : SubstLaw term tv sub) {N M K} (a : adj term N M) (v : var N) (b : adj term K M)
    (w : var K) :
  drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw b) (var_raw w)) ->
  csubst L a (tv N v) = csubst L b (tv K w).
Proof. apply (sl_res _ _ _ L). Qed.

(** The first variable sent to [t], the rest by [a]. *)
#[local] Transparent in_bound.
Lemma in_bound_here {T : nat -> Type} {N M} (t : target T M) (a : adj T N M) :
  rapply (adj_raw (in_bound t a)) (var_raw (@bvar (S N) 0 stt)) = rtarget_result (to_target t).
Proof. unfold in_bound; cbn [adj_raw]; rewrite rapply_push_inner; reflexivity. Qed.
#[local] Opaque in_bound.

Lemma node_target {term tv sub} (L : SubstLaw term tv sub) {N M} (a : adj term N M) (v : var N) (t : target term M) :
  drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (rtarget_result (to_target t)) ->
  csubst L a (tv N v) = match t with Rename w => tv M w | Bind u b => csubst L b u end.
Proof.
  intros H; rewrite (node_look L a v (in_bound t a) bvar0) by (rewrite in_bound_here; exact H).
  unfold csubst; rewrite (sl_var _ _ _ L); unfold Indexed.eval.
  pose proof (in_bound_here t a) as E; destruct t as [w|K u b]; cbn [to_target rtarget_result] in E.
  - match goal with |- context [apply_var ?x ?y] => rewrite (apply_var_rename x y w E) end; reflexivity.
  - match goal with |- context [apply_var ?x ?y] => rewrite (apply_var_bind x y u b E) end; reflexivity.
Qed.

Lemma node_var {term tv sub} (L : SubstLaw term tv sub) {N M} (a : adj term N M) (v : var N) (w : var M) :
  drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (inl (var_raw w)) -> csubst L a (tv N v) = tv M w.
Proof. apply (node_target L a v (Rename w)). Qed.

Lemma node_term {term tv sub} (L : SubstLaw term tv sub) {N M} (a : adj term N M) (v : var N) K (u : term K)
    (b : adj term K M) :
  drel (lawbase tv sub) (rapply (adj_raw a) (var_raw v)) (inr (existT term K u, adj_raw b)) ->
  csubst L a (tv N v) = csubst L b u.
Proof. apply (node_target L a v (Bind u b)). Qed.

(** The facts the conversion uses: a substitution [u [c]] in the term
    table, with [u] and [c] (reified as [C]) there too; a variable.  Named,
    so that every statement about them is the same term: the kernel
    compares those syntactically, the term table by pointer. *)
Definition nfactP (term : nat -> Type) (sub : forall N M, adj term N M -> term N -> term M)
    (Le : braun label) (Te : braun {K & term K}) (Ae : braun (radj {K & term K})) : N * (N * aexpN) -> Prop :=
  fun '(k, (k', C)) => exists K M (c : adj term K M) (u : term K),
    adj_raw c = aedenB Le Te Ae C /\ bnth Te k' = Some (existT term K u)
    /\ bnth Te k = Some (existT term M (sub K M c u)).

Definition vfactP (term : nat -> Type) (tv : forall K, var K -> term K)
    (Le : braun label) (Te : braun {K & term K}) : N * (lexp * N) -> Prop :=
  fun '(k, (h, i)) => exists K (w : var K),
    bnth Te k = Some (existT term K (tv K w)) /\ var_raw w = mk_rvar (ldenB Le h) (N.to_nat i).

(** Converting: the facts [aconv] uses, from the terms as written. *)
Lemma nest_fact {term tv sub} (L : SubstLaw term tv sub) Le Te Ae (C : aexpN) K M (l : fchain term K M) (u : term K) k k' :
  adj_raw (fch_comp l) = aedenB Le Te Ae C -> bnth Te k' = Some (existT term K u) ->
  bnth Te k = Some (existT term M (fch_apply L l u)) ->
  exists K M (c : adj term K M) (u : term K), adj_raw c = aedenB Le Te Ae C /\ bnth Te k' = Some (existT term K u)
    /\ bnth Te k = Some (existT term M (sub K M c u)).
Proof.
  intros H1 H2 H3; exists K, M, (fch_comp l), u; split; [exact H1|split; [exact H2|]].
  rewrite H3, fch_fuse; reflexivity.
Qed.

Lemma var_fact {term tv sub} (L : SubstLaw term tv sub) (Le : braun label) (Te : braun {K & term K}) k h i K (w : var K) :
  bnth Te k = Some (existT term K (tv K w)) -> var_raw w = mk_rvar (ldenB Le h) (N.to_nat i) ->
  exists K (w : var K), bnth Te k = Some (existT term K (tv K w)) /\ var_raw w = mk_rvar (ldenB Le h) (N.to_nat i).
Proof. intros H1 H2; exists K, w; split; [exact H1|exact H2]. Qed.

(** The facts as a list, one cons per fact: each step's type is a literal
    instance of the same statement, so the kernel checks it syntactically
    (with the shared term table compared by pointer).  [Forall_cons] with
    the predicate as a lambda would have it check [P x] against each
    fact's statement by reduction, walking the term table each time. *)
Lemma nf_nil {term} (sub : forall N M, adj term N M -> term N -> term M) Le Te Ae :
  Forall (nfactP term sub Le Te Ae) nil.
Proof. constructor. Qed.

Lemma nf_cons {term tv sub} (L : SubstLaw term tv sub) Le Te Ae (C : aexpN) K M (l : fchain term K M) (u : term K) k k' nf :
  adj_raw (fch_comp l) = aedenB Le Te Ae C -> bnth Te k' = Some (existT term K u) ->
  bnth Te k = Some (existT term M (fch_apply L l u)) ->
  Forall (nfactP term sub Le Te Ae) nf ->
  Forall (nfactP term sub Le Te Ae) ((k, (k', C)) :: nf).
Proof. intros H1 H2 H3 H; constructor; [exact (nest_fact L Le Te Ae C K M l u k k' H1 H2 H3)|exact H]. Qed.

Lemma vf_nil {term} (tv : forall K, var K -> term K) (Le : braun label) (Te : braun {K & term K}) :
  Forall (vfactP term tv Le Te) nil.
Proof. constructor. Qed.

Lemma vf_cons {term tv sub} (L : SubstLaw term tv sub) (Le : braun label) (Te : braun {K & term K}) k h i K (w : var K) vf :
  bnth Te k = Some (existT term K (tv K w)) -> var_raw w = mk_rvar (ldenB Le h) (N.to_nat i) ->
  Forall (vfactP term tv Le Te) vf ->
  Forall (vfactP term tv Le Te) ((k, (h, i)) :: vf).
Proof. intros H1 H2 H; constructor; [exact (var_fact L Le Te k h i K w H1 H2)|exact H]. Qed.

Lemma conv_rel {term} (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf Le Te Ae (A B : radj {K & term K}) f e :
  Forall (nfactP term sub Le Te Ae) nf ->
  Forall (vfactP term tv Le Te) vf ->
  A = aedenB Le Te Ae e -> aedenB Le Te Ae (aconvn nf vf f e) = B ->
  forall v, drel (lawbase tv sub) (rapply A v) (rapply B v).
Proof.
  intros Hn Hv -> <- v.
  refine (drel_mono _ _ (cbase_lawbase tv sub) _ _ (aconvn_sound nf vf tv sub Le Te Ae Hn Hv f e v)).
Qed.

(** The same for one variable, whose result in the converted adjustment
    is [r]. *)
Lemma conv_res {term} (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf Le Te Ae (A : radj {K & term K}) f e v r :
  Forall (nfactP term sub Le Te Ae) nf ->
  Forall (vfactP term tv Le Te) vf ->
  A = aedenB Le Te Ae e -> rapply (aedenB Le Te Ae (aconvn nf vf f e)) v = r ->
  drel (lawbase tv sub) (rapply A v) r.
Proof. intros Hn Hv HA <-; exact (conv_rel tv sub nf vf Le Te Ae A _ f e Hn Hv HA eq_refl v). Qed.

(** ** The proofs [conv_one] makes, as closed terms

    Each proof is one of these applied to its data ([app], no
    elaboration): they are elaborated and checked once, here.  Writing
    them as Ltac2 quotations instead had the elaborator walk the data
    (the term table, the facts) each time, as a tree: on NS 60, 2.5 s of
    the 3.2 s step 3 took.  [A = aedenB Le Te Ae e] (the reification of a
    node's adjustment) and the like are left to the kernel's conversion
    check, made once, at [Qed]. *)

Section Glue.
Local Notation P term := {K & term K}.

(** A node's adjustment, normalised and shown materialised. *)
Definition g_adj_mat (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (Ae0 : braun (radj (P term))) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (defs : list (option aexpN)) (shN : list aexpN) (rN : aexpN) (N0 : nat)
    (hl : lfacts_okB Le l)
    (ht : hshowDN (order_of l) (List.length te) (List.length ae) defs (aconvn nf vf fuel e) = Some (shN, rN))
    (hm : safeN (N.of_nat (List.length te)) (N.of_nat (List.length ae)) shN rN = true)
    (hd : Forall2 (fun x od => match od with Some d => x = aedenB Le Te Ae0 d | None => True end) ae defs)
    (hLe : Le = bof le) (hTe : Te = bof te) (hA0 : Ae0 = bof ae)
    (hn : Forall (nfactP term sub Le Te Ae0) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (rs : list (radj (P term))) (Ae' : braun (radj (P term))) (hAe' : Ae' = bof (ae ++ rs))
    (hs : Forall2 (fun z d => forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' d) v) (rapply z v)) rs shN)
    (R : radj (P term)) (hr : forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' rN) v) (rapply R v))
    (v : var N0) :=
  DTrans _ _ _ _ (conv_rel tv sub nf vf Le Te Ae0 _ _ fuel e hn hv eq_refl eq_refl (var_raw v))
    (DTrans _ _ _ _ (show_rel tv sub le te ae rs Le Te Ae0 Ae' hLe hTe hA0 hAe' l defs (aconvn nf vf fuel e) shN rN
                       hl ht hm hd hs (var_raw v))
       (hr (var_raw v))).

(** The same, not materialised. *)
Definition g_adj (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (defs : list (option aexpN)) (shN : list aexpN) (rN : aexpN) (N0 : nat)
    (hl : lfacts_okB Le l)
    (ht : hshowDN (order_of l) (List.length te) (List.length ae) defs (aconvn nf vf fuel e) = Some (shN, rN))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (hd : Forall2 (fun x od => match od with Some d => x = aedenB Le Te Ae d | None => True end) ae defs)
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) (v : var N0) :=
  conv_rel tv sub nf vf Le Te Ae _ _ fuel e hn hv eq_refl
    (hshowDB_sound le te ae rs Le Te Ae hLe hTe hAe l defs (aconvn nf vf fuel e) shN rN hl ht hd hs)
    (var_raw v).

(** A node on a variable that the normal form renames. *)
Definition g_var_var (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (h' : lexp) (j : N)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h i = Some (VSVarN h' j))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf) :=
  conv_res tv sub nf vf Le Te Ae _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl
    (hlookB_var le te ae rs Le Te Ae hLe hTe hAe l (aconvn nf vf fuel e) h i h' j hl hres).

(** A node on a variable that the normal form sends to a term, its
    payload shown materialised. *)
Definition g_var_term_mat (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (Ae0 : braun (radj (P term))) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (u : N) (shN : list aexpN) (rN : aexpN) (x : P term)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h i = Some (VSTermN u (shN, rN)))
    (hm : safeN (N.of_nat (List.length te)) (N.of_nat (List.length ae)) shN rN = true)
    (hLe : Le = bof le) (hTe : Te = bof te) (hA0 : Ae0 = bof ae) (hx : bnth Te u = Some x)
    (hn : Forall (nfactP term sub Le Te Ae0) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (rs : list (radj (P term))) (Ae' : braun (radj (P term))) (hAe' : Ae' = bof (ae ++ rs))
    (hs : Forall2 (fun z d => forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' d) v) (rapply z v)) rs shN)
    (R : radj (P term)) (hr : forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' rN) v) (rapply R v)) :=
  DTrans _ _ _ _ (conv_res tv sub nf vf Le Te Ae0 _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl eq_refl)
    (DTrans _ _ _ _
       (term_rel tv sub le te ae rs Le Te Ae0 Ae' hLe hTe hA0 hAe' l (aconvn nf vf fuel e) h i u shN rN x hl hres hx hm hs)
       (pay_rel _ x _ _ hr)).

(** The same, not materialised. *)
Definition g_var_term (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (u : N) (shN : list aexpN) (rN : aexpN) (x : P term)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h i = Some (VSTermN u (shN, rN)))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) (hx : bnth Te u = Some x) :=
  conv_res tv sub nf vf Le Te Ae _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl
    (hlookB_term le te ae rs Le Te Ae hLe hTe hAe l (aconvn nf vf fuel e) h i u shN rN x hl hres hs hx).

(** A node on a variable that the normal form looks up through the rest,
    shown materialised. *)
Definition g_var_look_mat (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (Ae0 : braun (radj (P term))) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (g : lexp) (j : N) (shN : list aexpN) (rN : aexpN)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h i = Some (VSLookN g j (shN, rN)))
    (hm : safeN (N.of_nat (List.length te)) (N.of_nat (List.length ae)) shN rN = true)
    (hLe : Le = bof le) (hTe : Te = bof te) (hA0 : Ae0 = bof ae)
    (hn : Forall (nfactP term sub Le Te Ae0) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (rs : list (radj (P term))) (Ae' : braun (radj (P term))) (hAe' : Ae' = bof (ae ++ rs))
    (hs : Forall2 (fun z d => forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' d) v) (rapply z v)) rs shN)
    (R : radj (P term)) (hr : forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' rN) v) (rapply R v)) :=
  DTrans _ _ _ _ (conv_res tv sub nf vf Le Te Ae0 _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl eq_refl)
    (DTrans _ _ _ _
       (look_rel tv sub le te ae rs Le Te Ae0 Ae' hLe hTe hA0 hAe' l (aconvn nf vf fuel e) h i g j shN rN hl hres hm hs)
       (hr (mk_rvar (ldenB Le g) (N.to_nat j)))).

(** The same, not materialised. *)
Definition g_var_look (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (g : lexp) (j : N) (shN : list aexpN) (rN : aexpN)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h i = Some (VSLookN g j (shN, rN)))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) :=
  conv_res tv sub nf vf Le Te Ae _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl
    (hlookB_look le te ae rs Le Te Ae hLe hTe hAe l (aconvn nf vf fuel e) h i g j shN rN hl hres hs).

(** The same three, for [x ^ i] with [i] not a numeral: [h] a label of
    its own for [x], no step of the normal form on it, and the lookup
    computed at index [0] ([hlookB_var_fresh]). *)
Definition g_var_var_fresh (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (h' : lexp) (j : N)
    (hl : lfacts_okB Le l) (hf : hfreshN (order_of l) (aconvn nf vf fuel e) h = true)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h 0 = Some (VSVarN h' j))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf) :=
  conv_res tv sub nf vf Le Te Ae _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl
    (hlookB_var_fresh le te ae rs Le Te Ae hLe hTe hAe l (aconvn nf vf fuel e) h h' j i hl hf hres).

Definition g_var_look_mat_fresh (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (Ae0 : braun (radj (P term))) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (g : lexp) (j : N) (shN : list aexpN) (rN : aexpN)
    (hl : lfacts_okB Le l) (hf : hfreshN (order_of l) (aconvn nf vf fuel e) h = true)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h 0 = Some (VSLookN g j (shN, rN)))
    (hm : safeN (N.of_nat (List.length te)) (N.of_nat (List.length ae)) shN rN = true)
    (hLe : Le = bof le) (hTe : Te = bof te) (hA0 : Ae0 = bof ae)
    (hn : Forall (nfactP term sub Le Te Ae0) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (rs : list (radj (P term))) (Ae' : braun (radj (P term))) (hAe' : Ae' = bof (ae ++ rs))
    (hs : Forall2 (fun z d => forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' d) v) (rapply z v)) rs shN)
    (R : radj (P term)) (hr : forall v, drel (lawbase tv sub) (rapply (aedenB Le Te Ae' rN) v) (rapply R v)) :=
  DTrans _ _ _ _ (conv_res tv sub nf vf Le Te Ae0 _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl eq_refl)
    (DTrans _ _ _ _
       (look_rel_fresh tv sub le te ae rs Le Te Ae0 Ae' hLe hTe hA0 hAe' l (aconvn nf vf fuel e) h g j shN rN i hl hf hres hm hs)
       (hr (mk_rvar (ldenB Le g) i))).

Definition g_var_look_fresh (term : nat -> Type) (tv : forall K, var K -> term K) (sub : forall N M, adj term N M -> term N -> term M)
    nf vf (le : list label) (te : list (P term)) (ae : list (radj (P term)))
    (Le : braun label) (Te : braun (P term)) (fuel : nat) (e : aexpN) (l : list (lexp * lexp))
    (h : lexp) (i : nat) (g : lexp) (j : N) (shN : list aexpN) (rN : aexpN)
    (hl : lfacts_okB Le l) (hf : hfreshN (order_of l) (aconvn nf vf fuel e) h = true)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) (aconvn nf vf fuel e) h 0 = Some (VSLookN g j (shN, rN)))
    (rs : list (radj (P term))) (Ae : braun (radj (P term)))
    (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hn : Forall (nfactP term sub Le Te Ae) nf) (hv : Forall (vfactP term tv Le Te) vf)
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) :=
  conv_res tv sub nf vf Le Te Ae _ fuel e (mk_rvar (ldenB Le h) i) _ hn hv eq_refl
    (hlookB_look_fresh le te ae rs Le Te Ae hLe hTe hAe l (aconvn nf vf fuel e) h g j shN rN i hl hf hres hs).

(** An adjustment outside a node, normalised and shown; a variable
    through one, renamed or sent to a term ([names_apply]). *)
Definition g_show {T : Type} (le : list label) (te : list T) (ae : list (radj T)) (Le : braun label) (Te : braun T)
    (l : list (lexp * lexp)) (defs : list (option aexpN)) (e : aexpN) (shN : list aexpN) (rN : aexpN)
    (hl : lfacts_okB Le l) (ht : hshowDN (order_of l) (List.length te) (List.length ae) defs e = Some (shN, rN))
    (rs : list (radj T)) (Ae : braun (radj T)) (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hd : Forall2 (fun x od => match od with Some d => x = aedenB Le Te Ae d | None => True end) ae defs)
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) :=
  hshowDB_sound le te ae rs Le Te Ae hLe hTe hAe l defs e shN rN hl ht hd hs.

Definition g_lvar {T : Type} (le : list label) (te : list T) (ae : list (radj T)) (Le : braun label) (Te : braun T)
    (l : list (lexp * lexp)) (e : aexpN) (h : lexp) (i : nat) (h' : lexp) (j : N)
    (hl : lfacts_okB Le l) (hres : hlook_showN (order_of l) (List.length te) (List.length ae) e h i = Some (VSVarN h' j))
    (Ae : braun (radj T)) (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ [])) :=
  hlookB_var le te ae [] Le Te Ae hLe hTe hAe l e h i h' j hl hres.

Definition g_lvar_fresh {T : Type} (le : list label) (te : list T) (ae : list (radj T)) (Le : braun label) (Te : braun T)
    (l : list (lexp * lexp)) (e : aexpN) (h : lexp) (i : nat) (h' : lexp) (j : N)
    (hl : lfacts_okB Le l) (hf : hfreshN (order_of l) e h = true)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) e h 0 = Some (VSVarN h' j))
    (Ae : braun (radj T)) (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ [])) :=
  hlookB_var_fresh le te ae [] Le Te Ae hLe hTe hAe l e h h' j i hl hf hres.

Definition g_lterm {T : Type} (le : list label) (te : list T) (ae : list (radj T)) (Le : braun label) (Te : braun T)
    (l : list (lexp * lexp)) (e : aexpN) (h : lexp) (i : nat) (u : N) (shN : list aexpN) (rN : aexpN) (x : T)
    (hl : lfacts_okB Le l)
    (hres : hlook_showN (order_of l) (List.length te) (List.length ae) e h i = Some (VSTermN u (shN, rN)))
    (rs : list (radj T)) (Ae : braun (radj T)) (hLe : Le = bof le) (hTe : Te = bof te) (hAe : Ae = bof (ae ++ rs))
    (hs : Forall2 (fun z0 d0 => z0 = aedenB Le Te Ae d0) rs shN) (hx : bnth Te u = Some x) :=
  hlookB_term le te ae rs Le Te Ae hLe hTe hAe l e h i u shN rN x hl hres hs hx.

End Glue.

Lemma share_intro_r {T N M K L} (a : adj T N M) (A : adj T K L) (f : adj T K L -> adj T N M) :
  (forall r, adj_raw r = adj_raw A -> a = f r) -> a = Indexed.share A f.
Proof. intros H; rewrite share_eq; apply H; reflexivity. Qed.

Lemma share_intro_p {T N M K L} (A : adj T K L) (f : adj T K L -> adj T N M) (P : adj T N M -> Prop) :
  (forall r, adj_raw r = adj_raw A -> P (f r)) -> P (Indexed.share A f).
Proof. intros H; rewrite share_eq; apply H; reflexivity. Qed.


(** [Forall] and [Forall2] proofs built as balanced trees, so that a
    proof for a list of [n] entries has size [O(n log n)] (one built by
    [cons] mentions each suffix of the list). *)
Lemma F_one {A} (P : A -> Prop) x : P x -> Forall P [x].
Proof. intros H; constructor; [exact H|constructor]. Qed.

Lemma F_app {A} (P : A -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros H1 H2; apply Forall_app; split; assumption. Qed.

Lemma F2_one {A B} (R : A -> B -> Prop) x y : R x y -> Forall2 R [x] [y].
Proof. intros H; constructor; [exact H|constructor]. Qed.

Lemma F2_app {A B} (R : A -> B -> Prop) l1 l2 m1 m2 : Forall2 R l1 m1 -> Forall2 R l2 m2 -> Forall2 R (l1 ++ l2) (m1 ++ m2).
Proof. apply Forall2_app. Qed.

(** A use of a shared definition, as the reifier marks it: [A] itself,
    with the atom [k] that stands for it. *)
Definition sref {T K L} (A : adj T K L) (k : N) : adj T K L := A.

Lemma lfacts_nil le : lfacts_ok le [].
Proof. constructor. Qed.

Lemma lfacts_cons le x y l : olabel_lt (lden le x) (lden le y) -> lfacts_ok le l -> lfacts_ok le ((x, y) :: l).
Proof. intros H Hl; constructor; assumption. Qed.



(** ** [names] on [pmap]

    The equation of the definition [names] reads [pmap h a] as: [a]
    reified on its own ([Hd], by conversion, as for any adjustment), its
    terms and atoms mapped at the end of the node's tables ([Ht], [Ha],
    computed by the kernel). *)
Definition g_pmap_def {T U : nat -> Type} (h : forall K, T K -> U K) {N M} (a : adj T N M)
    Le (la : list {K & T K}) (aa : list (radj {K & T K})) (te : list {K & U K}) (ael : list (radj {K & U K}))
    ot oa e
    (Ht : firstn (List.length la) (skipn (N.to_nat ot) te) = map (pmapf h) la)
    (Ha : firstn (List.length aa) (skipn (N.to_nat oa) ael) = map (rmap (pmapf h)) aa)
    (Hb : abound (N.of_nat (List.length la)) (N.of_nat (List.length aa)) e = true)
    (Hd : adj_raw a = aedenB Le (bof la) (bof aa) e) :
  adj_raw (pmap h a) = aedenB Le (bof te) (bof ael) (ashift ot oa e) :=
  eq_trans (f_equal (rmap (pmapf h)) Hd) (eq_sym (proj1 (aedenB_map (pmapf h) Le la aa te ael ot oa Ht Ha) e Hb)).


Lemma cons_eq {A} (x y : A) xs ys : x = y -> xs = ys -> x :: xs = y :: ys.
Proof. intros -> ->; reflexivity. Qed.
