(** * Comprehension models

    The generic models of [docs/comprehension.md].  An adjustment is a
    map into a context, not a function on variables: each label [h] comes
    with a comprehension, an isomorphism between environments [U] and
    environments with one more value, [U × A]:
    - [cpop h] forgets the head value of [h] (the projection [p_h]);
    - [chd h] reads it ([q_h]);
    - [cpush h x t] puts [t] in front ([⟨x, t⟩_h]).
    An index atom [j] gives each label [h] a value [csym j h]: the
    variable [h ^ j], at a position nothing is known of.  With a number
    for [j] it is [chd h] after that many projections; in general only
    the projections of other labels leave it alone.

    Labels the facts order commute.  Nothing else is assumed: labels the
    facts leave unordered are unrelated.  A term atom with its payload
    reads the environment the payload gives.

    An adjustment acts on environments of its output and gives
    environments of its input, so [ACompose a b] ([b] acting first on a
    variable) is [a]'s action followed by [b]'s. *)

From Stdlib Require Import List.
From ShiftedNames.Core Require Import Label Normalise CNorm.
Import ListNotations.

Record cmodel : Type := mk_cmodel {
  cU : Type;
  cA : Type;
  cpop : lexp -> cU -> cU;
  chd : lexp -> cU -> cA;
  cpush : lexp -> cU -> cA -> cU;
  cpop_push : forall h x t, cpop h (cpush h x t) = x;
  chd_push : forall h x t, chd h (cpush h x t) = t;
  cpush_pop : forall h x, cpush h (cpop h x) (chd h x) = x;
  (** adjustment atoms, and term atoms *)
  catom : nat -> cU -> cU;
  cterm : nat -> cU -> cA;
  (** index atoms *)
  csym : nat -> lexp -> cU -> cA
}.

Arguments cpop {_} _ _.
Arguments chd {_} _ _.
Arguments cpush {_} _ _ _.
Arguments catom {_} _ _.
Arguments cterm {_} _ _.
Arguments csym {_} _ _ _.

(** Consistency with the facts. *)
Definition ccons (F : order) (M : cmodel) : Prop :=
  forall g h, lt_known F g h = true -> forall x : cU M,
    cpop g (cpop h x) = cpop h (cpop g x) /\ chd g (cpop h x) = chd g x /\ chd h (cpop g x) = chd h x
    /\ forall j, csym j g (cpop h x) = csym j g x /\ csym j h (cpop g x) = csym j h x.

Section Interp.

Variable M : cmodel.
Local Abbreviation U := (cU M).
Local Abbreviation A := (cA M).

(** [h ^ o]: the head of [h], or [csym j h] for an index atom. *)
Definition cvar (h : lexp) (o : option nat) (x : U) : A :=
  match o with None => chd h x | Some j => csym j h x end.

(** [h ^ (o + i)]: [h ^ o] after [i] projections. *)
Definition cname (h : lexp) (o : option nat) (i : nat) (x : U) : A := cvar h o (iter i (cpop h) x).

Fixpoint ca (a : aexp) (x : U) {struct a} : U :=
  match a with
  | AId => x
  | AAtom n => catom n x
  | ACompose a b => ca b (ca a x)
  | AOuter h a => ca a (cpop h x)
  | AInner h t a => cpush h (ca a x) (ct t x)
  | ALift h a => cpush h (ca a (cpop h x)) (chd h x)
  end
with ct (t : texp) (x : U) {struct t} : A :=
  match t with
  | TVarE h o i => cname h o i x
  | TBindE u p => cterm u (ca p x)
  | TShiftE h t' => ct t' (cpop h x)
  | TLookE h o i a => cname h o i (ca a x)
  end.

(** Pairing is injective. *)
Lemma cpush_inj h (x y : U) : cpop h x = cpop h y -> chd h x = chd h y -> x = y.
Proof. intros E1 E2; rewrite <- (cpush_pop M h x), <- (cpush_pop M h y), E1, E2; reflexivity. Qed.

End Interp.

Arguments cvar {M} h o x.
Arguments cname {M} h o i x.
Arguments ca {M} a x.
Arguments ct {M} t x.

(** Two expressions are equal when they act the same in every model
    consistent with the facts. *)
Definition cequal (F : order) (a b : aexp) : Prop :=
  forall M, ccons F M -> forall x : cU M, ca a x = ca b x.

(** ** Labels the facts order *)

Section Ordered.

Variables (F : order) (M : cmodel).
Hypothesis HM : ccons F M.
Local Abbreviation U := (cU M).

(** Labels the facts show distinct, in either direction. *)
Definition known_distinct (g h : lexp) : Prop := lt_known F g h = true \/ lt_known F h g = true.

Lemma kd_pops g h : known_distinct g h -> forall x : U,
  cpop g (cpop h x) = cpop h (cpop g x) /\ chd g (cpop h x) = chd g x /\ chd h (cpop g x) = chd h x.
Proof.
  intros [L|L] x; [destruct (HM g h L x) as [E1 [E2 [E3 _]]]; auto|].
  destruct (HM h g L x) as [E1 [E2 [E3 _]]]; repeat split; auto.
Qed.

Lemma kd_cvar_pop g h o : known_distinct g h -> forall x : U, cvar g o (cpop h x) = cvar g o x.
Proof.
  intros [L|L] x; destruct o as [j|]; cbn [cvar].
  - destruct (HM g h L x) as [_ [_ [_ E]]]; apply (E j).
  - apply (kd_pops g h (or_introl L) x).
  - destruct (HM h g L x) as [_ [_ [_ E]]]; apply (E j).
  - apply (kd_pops g h (or_intror L) x).
Qed.

Lemma kd_cvar_push g h o : known_distinct g h -> forall (x : U) t, cvar g o (cpush h x t) = cvar g o x.
Proof.
  intros D x t; rewrite <- (kd_cvar_pop g h o D (cpush h x t)), cpop_push; reflexivity.
Qed.

Lemma kd_pop_push g h : known_distinct g h -> forall (x : U) t, cpop g (cpush h x t) = cpush h (cpop g x) t.
Proof.
  intros D x t; apply (cpush_inj M h).
  - destruct (kd_pops g h D (cpush h x t)) as [E _]; rewrite <- E, !cpop_push; reflexivity.
  - destruct (kd_pops g h D (cpush h x t)) as [_ [_ E]]; rewrite E, !chd_push; reflexivity.
Qed.

Lemma kd_hd_push g h : known_distinct g h -> forall (x : U) t, chd g (cpush h x t) = chd g x.
Proof.
  intros D x t; destruct (kd_pops g h D (cpush h x t)) as [_ [E _]]; rewrite <- E, cpop_push; reflexivity.
Qed.

Lemma kd_push_push g h : known_distinct g h -> forall (x : U) s t,
  cpush g (cpush h x t) s = cpush h (cpush g x s) t.
Proof.
  intros D x s t; apply (cpush_inj M g).
  - rewrite cpop_push, (kd_pop_push g h D), cpop_push; reflexivity.
  - rewrite chd_push, (kd_hd_push g h D), chd_push; reflexivity.
Qed.

Lemma known_distinct_sym g h : known_distinct g h -> known_distinct h g.
Proof. intros [L|L]; [right|left]; exact L. Qed.

End Ordered.

(** ** Index atoms read as numbers

    A model with a number [ρ j] for each index atom [j]: [h ^ j] is
    [h ^ (ρ j)].  Each such model is consistent when [M] is
    ([cinst_cons]), so what holds in every model holds whatever the
    index atoms stand for ([cinst_name]). *)

Section Instance.

Variables (F : order) (M : cmodel) (ρ : nat -> nat).

Definition cinst : cmodel :=
  mk_cmodel (cU M) (cA M) (@cpop M) (@chd M) (@cpush M) (cpop_push M) (chd_push M) (cpush_pop M)
    (@catom M) (@cterm M) (fun j h x => cname h None (ρ j) x).

Lemma cinst_name h o i (x : cU M) :
  @cname cinst h o i x = @cname M h None (match o with None => i | Some j => ρ j + i end) x.
Proof. destruct o as [j|]; unfold cname at 1; cbn [cvar csym cinst]; [unfold cname; rewrite iter_add|]; reflexivity. Qed.

Lemma kd_cname0 (HM : ccons F M) a b k (y : cU M) :
  known_distinct F a b -> cname a None k (cpop b y) = cname a None k y.
Proof.
  intros D; unfold cname; cbn [cvar].
  assert (E : iter k (cpop a) (cpop b y) = cpop b (iter k (cpop a) y)).
  { induction k as [|k IH]; cbn [iter]; [reflexivity|rewrite IH; apply (kd_pops F M HM a b D)]. }
  rewrite E; apply (kd_pops F M HM a b D).
Qed.

Lemma cinst_cons : ccons F M -> ccons F cinst.
Proof.
  intros HM g h L x; destruct (HM g h L x) as [E1 [E2 [E3 _]]]; cbn [cpop chd csym cinst].
  split; [exact E1|split; [exact E2|split; [exact E3|]]].
  intros k; split; apply kd_cname0; auto; [left|right]; exact L.
Qed.

End Instance.
