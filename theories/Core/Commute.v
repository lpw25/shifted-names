(** * Moving a substitution of one sort past one of another

    Two sorts of a family, [i] left of [j]: the scopes are a zipper with
    two holes ([scopes2 a c d]: the [a] sorts left of [i], nearest first;
    [i]'s scope; the [c] sorts between, in order; [j]'s scope; the [d]
    sorts right of [j]).  Seen from either hole it is a one-hole zipper
    ([zi], [zj]).  A step of the witness ([descent2]) has, for each hole,
    its input and output scopes ([ext]), and for every other sort its
    scope.  Each substitution sees the witness with the other hole at its
    input or its output scope ([viL], [viR] from [i]; [vjL], [vjR] from
    [j]): maps of the step.

    The commuting law ([commute]): [i]'s substitution [g] moves past [j]'s
    ([f], becoming [f']) on any term, whenever it does so at each
    variable; and [g] keeps [j]'s variables.  A user registers their two
    Kleisli functions ([register]); at concrete sorts the views plug to
    the user's types by computation.  The law's proof is by induction on
    the term ([commute_proof]).

    A substitution's weakening along another sort's binders is the case
    of a shift ([weak_left1], below): one commuting instance per pair of
    sorts ([Commute]), used by the weakening and by [names]. *)

From Stdlib Require Import Arith Lia List StrictProp.
From ShiftedNames.Core Require Import Repr Point Deep Strict Label Var Adjustment Scoped Indexed.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app, ext_depth_K, ext_depth_L, ext_depth_app).
From ShiftedNames.Core Require Import Sorts Subst PMap.

(** ** Two-hole zippers *)

(** Appending (the sorts between, then [j] and the rest, seen from [i]). *)
Fixpoint vapp (c b : nat) : vec c -> vec b -> vec (c + b) :=
  match c as c0 return vec c0 -> vec b -> vec (c0 + b) with
  | 0 => fun _ r => r
  | S c => fun m r => pair (first m) (vapp c b (second m) r)
  end.

Fixpoint wvapp (c b : nat) : forall Bm Mm Km Lm B M K L, wit c Bm Mm Km Lm -> wit b B M K L ->
    wit (c + b) (vapp c b Bm B) (vapp c b Mm M) (vapp c b Km K) (vapp c b Lm L) :=
  match c with
  | 0 => fun _ _ _ _ _ _ _ _ _ w => w
  | S c => fun Bm Mm Km Lm B M K L wm w => pair (first wm) (wvapp c b _ _ _ _ _ _ _ _ (second wm) w)
  end.

Fixpoint wrev_app (c b : nat) {struct c} : forall Bm Mm Km Lm B M K L, wit c Bm Mm Km Lm -> wit b B M K L ->
    wit (radd c b) (rev_app c b Bm B) (rev_app c b Mm M) (rev_app c b Km K) (rev_app c b Lm L) :=
  match c as c0 return forall b Bm Mm Km Lm B M K L, wit c0 Bm Mm Km Lm -> wit b B M K L ->
      wit (radd c0 b) (rev_app c0 b Bm B) (rev_app c0 b Mm M) (rev_app c0 b Km K) (rev_app c0 b Lm L) with
  | 0 => fun _ _ _ _ _ _ _ _ _ _ w => w
  | S c => fun b Bm Mm Km Lm B M K L wm w =>
      wrev_app c (S b) _ _ _ _ (pair (first Bm) B) (pair (first Mm) M) (pair (first Km) K) (pair (first Lm) L) (second wm) (pair (first wm) w)
  end b.

Definition scopes2 (a c d : nat) : Type := both (vec a) (both nat (both (vec c) (both nat (vec d)))).

(** A hole's [ext] read at its input scope, at its output scope. *)
Fixpoint ext_inp {N M K L} (e : ext N M K L) : ext N N K K :=
  match e in ext _ _ K0 L0 return ext N N K0 K0 with ext_here => ext_here | ext_under e => ext_under (ext_inp e) end.
Fixpoint ext_out {N M K L} (e : ext N M K L) : ext M M L L :=
  match e in ext _ _ K0 L0 return ext M M L0 L0 with ext_here => ext_here | ext_under e => ext_under (ext_out e) end.

(** The holes' output scopes. *)
Definition tg : Type := both nat nat.

Section Holes.

Context {a c d : nat}.

Definition zl (Z : scopes2 a c d) : vec a := first Z.
Definition zx (Z : scopes2 a c d) : nat := first (second Z).
Definition zm (Z : scopes2 a c d) : vec c := first (second (second Z)).
Definition zy (Z : scopes2 a c d) : nat := first (second (second (second Z))).
Definition zr (Z : scopes2 a c d) : vec d := second (second (second (second Z))).

Definition setx (Z : scopes2 a c d) (k : nat) : scopes2 a c d := pair (zl Z) (pair k (second (second Z))).
Definition sety (Z : scopes2 a c d) (k : nat) : scopes2 a c d := pair (zl Z) (pair (zx Z) (pair (zm Z) (pair k (zr Z)))).

Definition zi (Z : scopes2 a c d) : scopes a (c + S d) := pair (zl Z) (pair (zx Z) (vapp c (S d) (zm Z) (pair (zy Z) (zr Z)))).
Definition zj (Z : scopes2 a c d) : scopes (radd c (S a)) d := pair (rev_app c (S a) (zm Z) (pair (zx Z) (zl Z))) (pair (zy Z) (zr Z)).

(** One step: the holes' [ext]s, the other sorts' scopes. *)
Definition step2 (B : scopes2 a c d) (M : tg) (K : scopes2 a c d) (L : tg) : Type :=
  both (wit a (zl B) (zl B) (zl K) (zl K))
    (both (ext (zx B) (first M) (zx K) (first L))
       (both (wit c (zm B) (zm B) (zm K) (zm K))
          (both (ext (zy B) (second M) (zy K) (second L)) (wit d (zr B) (zr B) (zr K) (zr K))))).

(** A two-hole descent: one step, every sort's binders gone under. *)
Notation descent2 := step2.

(** Steps compose, sort by sort. *)
Definition s2app {B M K L K' L'} (X1 : step2 B M K L) (X2 : step2 K L K' L') : step2 B M K' L' :=
  pair (wapp a _ _ _ _ _ _ (first X1) (first X2))
    (pair (ext_app (first (second X1)) (first (second X2)))
       (pair (wapp c _ _ _ _ _ _ (first (second (second X1))) (first (second (second X2))))
          (pair (ext_app (first (second (second (second X1)))) (first (second (second (second X2)))))
             (wapp d _ _ _ _ _ _ (second (second (second (second X1)))) (second (second (second (second X2)))))))).

(** At the root. *)
Definition shere2 {B : scopes2 a c d} {M : tg} : step2 B M B M :=
  pair (whome a _ _) (pair ext_here (pair (whome c _ _) (pair ext_here (whome d _ _)))).

Section Step.

Context {B : scopes2 a c d} {M : tg} {K : scopes2 a c d} {L : tg}.

Definition ex (X : step2 B M K L) := first (second X).
Definition ey (X : step2 B M K L) := first (second (second (second X))).

(** Seen from [i], [j] at its input scope; at its output scope. *)
Definition svi_in (X : step2 B M K L) : step a (c + S d) (zi B) (first M) (zi K) (first L) :=
  pair (first X) (pair (ex X) (wvapp c (S d) _ _ _ _ (pair (zy B) (zr B)) (pair (zy B) (zr B)) (pair (zy K) (zr K)) (pair (zy K) (zr K))
                                 (first (second (second X))) (pair (ext_inp (ey X)) (second (second (second (second X))))))).

Definition svi_out (X : step2 B M K L) : step a (c + S d) (zi (sety B (second M))) (first M) (zi (sety K (second L))) (first L) :=
  pair (first X) (pair (ex X) (wvapp c (S d) _ _ _ _ (pair (second M) (zr B)) (pair (second M) (zr B)) (pair (second L) (zr K)) (pair (second L) (zr K))
                                 (first (second (second X))) (pair (ext_out (ey X)) (second (second (second (second X))))))).

(** Seen from [j], [i] at its input scope; at its output scope. *)
Definition svj_in (X : step2 B M K L) : step (radd c (S a)) d (zj B) (second M) (zj K) (second L) :=
  pair (wrev_app c (S a) _ _ _ _ (pair (zx B) (zl B)) (pair (zx B) (zl B)) (pair (zx K) (zl K)) (pair (zx K) (zl K))
          (first (second (second X))) (pair (ext_inp (ex X)) (first X)))
       (pair (ey X) (second (second (second (second X))))).

Definition svj_out (X : step2 B M K L) : step (radd c (S a)) d (zj (setx B (first M))) (second M) (zj (setx K (first L))) (second L) :=
  pair (wrev_app c (S a) _ _ _ _ (pair (first M) (zl B)) (pair (first M) (zl B)) (pair (first L) (zl K)) (pair (first L) (zl K))
          (first (second (second X))) (pair (ext_out (ex X)) (first X)))
       (pair (ey X) (second (second (second (second X))))).

End Step.

Definition viL {B M K L} (X : descent2 B M K L) : descent a (c + S d) (zi B) (first M) (zi K) (first L) :=
  svi_in X.
Definition viR {B M K L} (X : descent2 B M K L)
    : descent a (c + S d) (zi (sety B (second M))) (first M) (zi (sety K (second L))) (first L) :=
  svi_out X.
Definition vjL {B M K L} (X : descent2 B M K L) : descent (radd c (S a)) d (zj B) (second M) (zj K) (second L) :=
  svj_in X.
Definition vjR {B M K L} (X : descent2 B M K L)
    : descent (radd c (S a)) d (zj (setx B (first M))) (second M) (zj (setx K (first L))) (second L) :=
  svj_out X.

(** Under a binder of [i]'s sort, of [j]'s, of another (for the proofs). *)
Definition xstep {K : scopes2 a c d} {L : tg} : step2 K L (setx K (S (zx K))) (pair (S (first L)) (second L)) :=
  pair (whome a _ _) (pair (ext_under ext_here) (pair (whome c _ _) (pair ext_here (whome d _ _)))).
Definition ystep {K : scopes2 a c d} {L : tg} : step2 K L (sety K (S (zy K))) (pair (first L) (S (second L))) :=
  pair (whome a _ _) (pair ext_here (pair (whome c _ _) (pair (ext_under ext_here) (whome d _ _)))).

Definition xunder {B M K L} (X : descent2 B M K L) := s2app X xstep.
Definition yunder {B M K L} (X : descent2 B M K L) := s2app X ystep.

Definition setl (Z : scopes2 a c d) (l : vec a) : scopes2 a c d := pair l (second Z).
Definition setm (Z : scopes2 a c d) (m : vec c) : scopes2 a c d := pair (zl Z) (pair (zx Z) (pair m (second (second (second Z))))).
Definition setr (Z : scopes2 a c d) (r : vec d) : scopes2 a c d := pair (zl Z) (pair (zx Z) (pair (zm Z) (pair (zy Z) r))).

Definition lstep p {K : scopes2 a c d} {L : tg} : step2 K L (setl K (upd a p (S (get a p (zl K))) (zl K))) L :=
  pair (wunder a p _ _ _ _ (whome a (zl K) (zl K))) (pair ext_here (pair (whome c _ _) (pair ext_here (whome d _ _)))).
Definition mstep p {K : scopes2 a c d} {L : tg} : step2 K L (setm K (upd c p (S (get c p (zm K))) (zm K))) L :=
  pair (whome a _ _) (pair ext_here (pair (wunder c p _ _ _ _ (whome c (zm K) (zm K))) (pair ext_here (whome d _ _)))).
Definition rstep p {K : scopes2 a c d} {L : tg} : step2 K L (setr K (upd d p (S (get d p (zr K))) (zr K))) L :=
  pair (whome a _ _) (pair ext_here (pair (whome c _ _) (pair ext_here (wunder d p _ _ _ _ (whome d (zr K) (zr K)))))).

Definition lunder p {B M K L} (X : descent2 B M K L) := s2app X (lstep p).
Definition munder p {B M K L} (X : descent2 B M K L) := s2app X (mstep p).
Definition runder p {B M K L} (X : descent2 B M K L) := s2app X (rstep p).

End Holes.

Notation descent2 := step2.

(** [cbn] leaves the views as they are (the law's proof compares them). *)
Arguments viL : simpl never.
Arguments viR : simpl never.
Arguments vjL : simpl never.
Arguments vjR : simpl never.

(** ** The commuting law *)

Section Commute.

Context {a c d : nat} (T2 : scopes2 a c d -> Type).

(** The two substitutions, as the user's functions are seen from the
    two-hole zipper: [i]'s along its morphisms ([xmorph], read off the
    user's function), from a base whose [j] scope it does not see ([yb]);
    [j]'s along its own ([ymorph]), with their application ([yapp]) and
    [j]'s variables ([yvar]). *)
Record two_sorts : Type := {
  xmorph : scopes2 a c d -> nat -> Type;
  kx : forall B mx (g : xmorph B mx) yb K L, descent a (c + S d) (zi (sety B yb)) mx (zi K) L -> T2 K -> T2 (setx K L);
  ymorph : scopes2 a c d -> nat -> Type;
  yapp : forall B my (f : ymorph B my) K L, descent (radd c (S a)) d (zj B) my (zj K) L -> var (zy K) -> T2 (sety K L);
  ky : forall B my (f : ymorph B my) K L, descent (radd c (S a)) d (zj B) my (zj K) L -> T2 K -> T2 (sety K L);
  yvar : forall K, var (zy K) -> T2 K }.

Record commute (p : two_sorts) : Prop := {
  c_var : forall B mx (g : xmorph p B mx) yb K L (x : descent a (c + S d) (zi (sety B yb)) mx (zi K) L) v,
    kx p B mx g yb K L x (yvar p K v) = yvar p (setx K L) v;
  c_move : forall B M (g : xmorph p B (first M)) (f : ymorph p B (second M)) (f' : ymorph p (setx B (first M)) (second M)),
    (forall K L (X : descent2 B M K L) v,
       kx p B (first M) g (second M) _ _ (viR X) (yapp p B (second M) f _ _ (vjL X) v) = yapp p _ _ f' _ _ (vjR X) v) ->
    forall K L (X : descent2 B M K L) t,
    kx p B (first M) g (second M) _ _ (viR X) (ky p B (second M) f _ _ (vjL X) t)
    = ky p _ _ f' _ _ (vjR X) (kx p B (first M) g (zy B) _ _ (viL X) t) }.

End Commute.

Arguments commute {a c d T2} p.

(** Registering the user's Kleisli functions for sorts [i] and [j] of [n]
    ([kxu], [kyu]) and [j]'s variables ([tvy]); the morphisms are read
    off the user's functions. *)
Notation register n i j T kxu kyu tvy :=
  (@Build_two_sorts i (j - S i) (n - S j) (fun Z => T (plug (zi Z)))
     (fun B mx => ltac:(let ty := type of (kxu (zi (sety B 0)) mx) in
                        lazymatch ty with forall _ : ?A, _ => let A' := eval cbn in A in exact A' end))
     (fun B mx g yb K L x t => kxu (zi (sety B yb)) mx g (zi K) L x t)
     (fun B my => ltac:(let ty := type of (kyu (zj B) my) in
                        lazymatch ty with forall _ : ?A, _ => let A' := eval cbn in A in exact A' end))
     (fun B my f K L x v => f (zj K) L x v)
     (fun B my f K L x t => kyu (zj B) my f (zj K) L x t)
     (fun K v => tvy (zj K) v)) (only parsing).

(** Two restricted views, equal by computation. *)
Ltac path_eq X :=
  clear - X; unfold viL, viR, vjL, vjR, restrict, restrict_lr;
  cbv [svi_in svi_out svj_in svj_out ex ey setx sety zi zj zl zx zm zy zr srestrict_lr];
  cbn [first second wrev_app wvapp wrestr]; reflexivity.

Ltac commute_ih IH X :=
  first [ exact (IH _ _ X _) | exact (IH _ _ (xunder X) _) | exact (IH _ _ (yunder X) _)
        | exact (IH _ _ (munder 0 X) _) | exact (IH _ _ (munder 1 X) _) | exact (IH _ _ (munder 2 X) _)
        | exact (IH _ _ (lunder 0 X) _) | exact (IH _ _ (lunder 1 X) _) | exact (IH _ _ (lunder 2 X) _)
        | exact (IH _ _ (runder 0 X) _) | exact (IH _ _ (runder 1 X) _) | exact (IH _ _ (runder 2 X) _) ].

(** The law's proof: [g] keeps [j]'s variables by computation; the move by
    recursion on the term.  At a variable the hypothesis; under a binder
    the witness goes under; at a family inside, the two sides' restricted
    witnesses are the same step by step. *)
Ltac commute_proof :=
  let IH := fresh "IH" in let X := fresh "X" in let t := fresh "t" in let Hf := fresh "Hf" in
  constructor;
  [ intros; reflexivity
  | intros ? ? ? ? ? Hf; fix IH 4; intros ? ? X t; destruct t; cbn;
    first [ exact (Hf _ _ X _) | f_equal; first [ reflexivity | commute_ih IH X | path_eq X | f_equal; path_eq X ] ] ].

(** ** Lifting past weakening

    An adjustment lifted under the binders of [e], after weakening by
    them, is the weakening after the adjustment: [compose (lifte e b)
    (wkext e) = compose (wkext (ext_out e)) b].  Adjustments are canonical,
    so this is shown pointwise ([rextensionality]). *)
Section LiftWeak.

#[local] Transparent compose identity.

Context {T : nat -> Type}.
Local Notation P := {k & T k}.

(** [b] lifted under the binders of [e]. *)
Fixpoint lifte {N M K L} (e : ext N M K L) (b : adj T N M) : adj T K L :=
  match e in ext _ _ K0 L0 return adj T K0 L0 with
  | ext_here => b
  | ext_under e' => lift (lifte e' b)
  end.

Fixpoint pushn (c : nat) (ρ : radj P) : radj P :=
  match c with 0 => ρ | S c => rpush_outer None (pushn c ρ) end.

Lemma push_compose_depth n : forall ρ, rdepth ρ < n ->
  rpush_outer None ρ = rcompose (rpush_outer None (@ridentity P)) ρ.
Proof.
  induction n as [|n IH]; intros ρ Hd; [lia|].
  apply rextensionality; intros v; rewrite rapply_push_outer, rapply_compose.
  destruct (rapply ρ v) as [w|[u ρ']] eqn:E.
  - rewrite rapply_push_outer, rapply_identity; reflexivity.
  - rewrite IH; [reflexivity|]; pose proof (rdepth_payload ρ v u ρ' E); lia.
Qed.

Lemma shc_S c w : shift_rvar (mk_rvar None 0) (shc c 0 w) = shc (S c) 0 w.
Proof. rewrite shift_rvar_shc, shc_shc; reflexivity. Qed.

Lemma unshift_shc c w : unshift_rvar (mk_rvar None 0) (shc (S c) 0 w) = shc c 0 w.
Proof.
  destruct w as [[x|] j]; unfold unshift_rvar, shc; cbn [v_label v_index label_eqb]; [reflexivity|].
  cbn; f_equal; lia.
Qed.

Lemma shc_not0 c w : rvar_eqb (shc (S c) 0 w) (mk_rvar None 0) = false.
Proof.
  destruct w as [[x|] j]; unfold shc, rvar_eqb; cbn [v_label v_index]; [reflexivity|].
  cbn; reflexivity.
Qed.

(** What [b] lifted does on a variable weakened by as many. *)
Lemma rapply_lifte {N M K L} (e : ext N M K L) (b : adj T N M) v :
  rapply (adj_raw (lifte e b)) (shc (ext_depth e) 0 v)
  = match rapply (adj_raw b) v with
    | inl w => inl (shc (ext_depth e) 0 w)
    | inr (u, ρ) => inr (u, pushn (ext_depth e) ρ)
    end.
Proof.
  induction e as [|K L e IH]; cbn [lifte ext_depth pushn].
  - rewrite shc_0; destruct (rapply (adj_raw b) v) as [w|[u ρ]]; [rewrite shc_0|]; reflexivity.
  - rewrite adj_raw_lift, rapply_lift, shc_not0, unshift_shc, IH.
    destruct (rapply (adj_raw b) v) as [w|[u ρ]]; [rewrite shc_S|]; reflexivity.
Qed.

Lemma compose_wkext_pushn {N M K L} (e : ext N M K L) ρ :
  rcompose (adj_raw (wkext (T := T) e)) ρ = pushn (ext_depth e) ρ.
Proof.
  revert ρ; induction e as [|K L e IH]; intros ρ; cbn [ext_depth pushn].
  - cbn [wkext adj_raw identity]; apply rcompose_identity_l.
  - destruct e as [|K0 L0 e0].
    + cbn [wkext pushn ext_depth]. symmetry; exact (push_compose_depth (S (rdepth ρ)) ρ (Nat.lt_succ_diag_r _)).
    + cbn [wkext]; cbn [wkext] in IH; unfold compose at 1; cbn [adj_raw].
      rewrite <- rcompose_assoc, IH.
      symmetry; exact (push_compose_depth (S (rdepth (pushn (ext_depth (ext_under e0)) ρ))) _ (Nat.lt_succ_diag_r _)).
Qed.

(** Weakening by binders of the same depth is the same adjustment. *)
Lemma wkext_depth {N M K L M' L'} (e : ext N M K L) (e' : ext N M' K L') :
  ext_depth e = ext_depth e' -> wkext (T := T) e = wkext e'.
Proof.
  intros H; apply adj_eq, rextensionality; intros v; rewrite !rapply_wkext, H; reflexivity.
Qed.

Theorem lifte_wkext {N M K L} (e : ext N M K L) (b : adj T N M) (e1 : ext N N K K) (e2 : ext M M L L) :
  ext_depth e1 = ext_depth e -> ext_depth e2 = ext_depth e ->
  compose (lifte e b) (wkext e1) = compose (wkext e2) b.
Proof.
  intros H1 H2; apply adj_eq; unfold compose; cbn [adj_raw].
  apply rextensionality; intros v; rewrite !rapply_compose, rapply_wkext, H1, rapply_lifte.
  destruct (rapply (adj_raw b) v) as [w|[u ρ]].
  - rewrite rapply_wkext, H2; reflexivity.
  - rewrite compose_wkext_pushn, H2; reflexivity.
Qed.

End LiftWeak.

(** ** Along the sort's own binders at the root: the lifted adjustment *)
Section AlongOwn.

Context {na nb : nat} {F : arity (radd na (S nb))} {kp : SortKleisli na nb F} {sy : SortSyntax na nb F}.

Lemma fapp_dof_under (Bo : scopes na nb) {N M K1 L1 K L} (e : ext N M K1 L1) (z : descent na nb (refocus Bo (S K1)) (S L1) K L) :
  fapp (dof (B := Bo) (ext_under e)) z = fapp (dof (B := Bo) e) (fapp (sfocus (K := refocus Bo K1) (L := L1)) z).
Proof.
  unfold fapp, sapp, dof, sfocus, smain; cbn [first second].
  rewrite !wapp_home_l.
  apply f_equal, f_equal2; [|reflexivity].
  symmetry; exact (ext_app_assoc e (ext_under ext_here) _).
Qed.

(** Along the sort's own binders [e] first, [b] is [b] lifted under them. *)
Lemma apply_lifte_rebase (Bo : scopes na nb) {N M K1 L1} (e : ext N M K1 L1) (b : adj (sterm Bo) N M)
    {K L} (z : descent na nb (refocus Bo K1) L1 K L) v :
  apply Bo b K L (fapp (dof (B := Bo) e) z) v = apply Bo (lifte e b) K L z v.
Proof.
  revert K L z v; induction e as [|K1 L1 e IH]; intros K L z v.
  - exact (f_equal (fun x => apply Bo b K L x v) (fapp_here_l z)).
  - rewrite fapp_dof_under, IH; cbn [lifte].
    exact (apply_lift_rebase Bo (lifte e b) z v).
Qed.

End AlongOwn.

(** ** A substitution's weakening, from the pair's commuting law

    For a family [F] over two sorts, substituted in the second, the first
    kept by the family's other Kleisli function ([kx], over the carrier
    [C] of the first sort alone): payloads under the first sort's binders
    are shifted by [kx] ([wks_tm]).  The weakening's facts are [kx]'s unit
    law and the case of a shift of the pair's commuting law. *)

Section Left1.

(** The other sort's carrier [C] is the one of the family's other
    Kleisli function ([kx], found first). *)
Context {F : arity (radd 1 1)} {C : arity (radd 0 1)} {kx : FamKleisli 0 1 (cons true (cons false nil)) C F}
  {kc : SortKleisli 0 0 C} {sc : SortSyntax 0 0 C} {fx : FamSyntax 0 1 (cons true (cons false nil)) C F}
  {kp : SortKleisli 1 0 F} (tv : forall K, var (focus K) -> F @ K).

Local Notation sx := (cons true (cons false nil)).
Local Notation ctv := (@svar 0 0 C kc sc).
Local Notation LC := (@slaws 0 0 C kc sc).

(** Shifting the types of a term by [d] at the root. *)
Definition tsh {n n' k} (d : nat) (E : n' = d + n) (u : F n k) : F n' k :=
  fkleisli (⟪[] | n | [k]⟫) n' (shift_m C ctv (B := ⟪[] | n | []⟫) d E) here u.

(** A payload weakened along the first sort's binders: that sort's
    substitution, by the adjustment weakening by them. *)
Definition wks_tm : forall Kl Kl' Kr Kr', wit 1 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' :=
  fun Kl Kl' Kr Kr' wl wr k u => fsub0 (aT := 0) (bT := 1) (s := sx) (F := C) (T := F) ⟪[] | 0 | [k]⟫ _ _ (wkext (first wl)) u.

(** It is the shift. *)
Lemma wks_tm_tsh Kl Kl' Kr Kr' wl wr k u :
  wks_tm Kl Kl' Kr Kr' wl wr k u = tsh (n := first Kl) (n' := first Kl') (k := k) (ext_depth (first wl)) (ext_depth_K (first wl)) u.
Proof.
  unfold wks_tm, fsub0, tsh.
  exact (fk_ext fx (B := refocus (⟪[] | 0 | [k]⟫ : scopes 0 1) (first Kl)) (M := first Kl') _ _
           (fun K L x v => apply_wkext (zsub sx (⟪[] | 0 | [k]⟫ : scopes 0 1)) (first wl) x v) here u).
Qed.

Lemma tsh_0 {n k} (E : n = 0 + n) (u : F n k) : tsh 0 E u = u.
Proof.
  unfold tsh.
  refine (eq_trans (fk_ext fx (B := ⟪[] | n | [k]⟫) (M := n) _ (unit_m 0 0 C ctv (B := ⟪[] | n | []⟫))
                      (fun K L x v => shift_m_0 (a := 0) (b := 0) _ _ (B := ⟪[] | n | []⟫) E K L x v) here u) _).
  exact (fk_unit fx (B := ⟪[] | n | [k]⟫) here u).
Qed.

Lemma wks_tm_here Kl Kr k u : wks_tm Kl Kl Kr Kr (whome 1 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof. rewrite wks_tm_tsh; apply tsh_0. Qed.



(** Two shifts of types are one. *)
Lemma tsh_tsh {n1 n2 n3 k} d1 d2 (E1 : n3 = d1 + n2) (E2 : n2 = d2 + n1) (E3 : n3 = (d1 + d2) + n1) (u : F n1 k) :
  tsh d1 E1 (tsh d2 E2 u) = tsh (d1 + d2) E3 u.
Proof.
  unfold tsh.
  refine (eq_trans (eq_sym (fk_assoc fx (B := ⟪[] | n1 | [k]⟫) (M := n3) n2 _ _ here u)) _).
  apply (fk_ext fx); intros K L z v; unfold comp_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d1 ?a (shc d2 ?b ?w) = shc _ ?c ?w =>
    replace a with c by exact (eq_sym (depth_fright n2 z)); replace b with c by exact (eq_sym (depth_fleft n2 z)) end.
  apply shc_shc.
Qed.

Lemma main_restrict {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (y : descent aT bT B M K L) :
  main (restrict_lr tl tr y) = main y.
Proof. reflexivity. Qed.

Lemma fk_rebase_tmty {B : scopes 0 1} {M} (f : morph_in (aT := 0) (bT := 1) sx B M C) {K1 L1} (x1 : descent 0 1 B M K1 L1) {K L} (x : descent 0 1 K1 L1 K L) t :
  fkleisli _ _ (rebase_m 0 0 (restrict sx x1) f) x t = fkleisli _ _ f (fapp x1 x) t.
Proof. exact (sall_elim _ (f_rebase _ _ _ _ _ _ _ _ fx B M f K1 L1 x1) K t L x). Qed.

(** Along [y], a shift by [d] of the types of a term shifted by [y]'s
    type binders [c]: the other order. *)
Lemma tsh_y {n n' l nK nK' L} d (E : n' = d + n) (y : descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK') (u : F n L) :
  fkleisli (⟪[] | n | [l]⟫) n' (shift_m C ctv (B := ⟪[] | n | []⟫) d E) y (tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  = tsh (ext_depth (main y)) (ext_depth_L (main y)) (tsh d E u).
Proof.
  set (c := ext_depth (main y)).
  rewrite <- (fapp_here_r y) at 1.
  refine (eq_trans (eq_sym (fk_rebase_tmty _ y here _)) _).
  unfold tsh; refine (eq_trans (eq_sym (fk_assoc fx (B := ⟪[] | n | [L]⟫) (M := nK') nK _ _ here u)) _).
  refine (eq_trans _ (fk_assoc fx (B := ⟪[] | n | [L]⟫) (M := nK') n' _ _ here u)).
  apply (fk_ext fx); intros K2 L2 z v; unfold comp_m, rebase_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d ?a (shc c ?b ?w) = shc c ?a' (shc d ?b' ?w) =>
    replace a with (c + ext_depth (main z))
      by (symmetry; refine (eq_trans (depth_fapp _ _) _);
          refine (eq_trans (f_equal2 Nat.add (depth_fright nK z) (f_equal (@ext_depth _ _ _ _) (main_restrict tid (tskip tid) y))) _);
          apply Nat.add_comm);
    replace b with (ext_depth (main z)) by exact (eq_sym (depth_fleft nK z));
    replace a' with (ext_depth (main z)) by exact (eq_sym (depth_fright n' z));
    replace b' with (ext_depth (main z)) by exact (eq_sym (depth_fleft n' z)) end.
  apply shc_comm.
Qed.

(** ** The commuting class: one per pair of sorts

    The pair's law ([Commute.v]): the first sort's substitution moves past
    the second's whenever it does so at each variable.  The weakening takes
    the case of a shift; [names] will take the case of a substitution. *)
Class Commute : Prop :=
  commute_ok : commute (register 2 0 1 (uncurry 2 F) (@fkleisli 0 1 sx C F kx) (@skleisli 1 0 F kp) tv).

Lemma depth_inp {N M K L} (e : ext N M K L) : ext_depth (ext_inp e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma depth_out {N M K L} (e : ext N M K L) : ext_depth (ext_out e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma tsh_d {n n' k} d d' (E : n' = d + n) (E' : n' = d' + n) (u : F n k) : d = d' -> tsh d E u = tsh d' E' u.
Proof. intros ->; reflexivity. Qed.

Lemma tsh_d' {n n' k} d (E E' : n' = d + n) (u u' : F n k) : u = u' -> tsh d E u = tsh d E' u'.
Proof. intros ->; reflexivity. Qed.

(** The views see the same binders of each sort. *)
Lemma main_vj {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) : main (vjR X) = main (vjL X).
Proof. reflexivity. Qed.

Lemma main_vi {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) : main (viR X) = main (viL X).
Proof. reflexivity. Qed.

(** Along [j]'s view, a payload's types are shifted by the first sort's
    binders crossed. *)
Lemma wk_vjL {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) k' (u : F (zx B) k') (E : zx K = ext_depth (main (viR X)) + zx B) :
  wk_with wks_tm (vjL X) k' u = tsh (ext_depth (main (viR X))) E u.
Proof. unfold wk_with; rewrite wks_tm_tsh; apply tsh_d; exact (depth_inp _). Qed.

Lemma wk_vjR {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) k' (u : F (first M) k') (E : first L = ext_depth (main (viR X)) + first M) :
  wk_with wks_tm (vjR X) k' u = tsh (ext_depth (main (viR X))) E u.
Proof. unfold wk_with; rewrite wks_tm_tsh; apply tsh_d; exact (depth_out _). Qed.

(** The case of a shift, at each variable: the payload's shifts commute. *)
Lemma commute_var {n k : nat} {M K L} (e : ext n n (first M) (first M))
    (h : forall k2 l2, ext k (second M) k2 l2 -> var k2 -> F n l2)
    (X : descent2 (pair tt (pair n (pair tt (pair k tt))) : scopes2 0 0 0) M K L) v :
  fkleisli ⟪[] | n | [second M]⟫ (first M) (apply (zsub sx (⟪[] | n | [second M]⟫ : scopes 0 1)) (wkext e)) (viR X)
    (wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[n] | k | []⟫) h (zj K) (second L) (vjL X) v)
  = wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[first M] | k | []⟫)
      (fun k2 l2 e2 v => wks_tm (pair n tt) (pair (first M) tt) tt tt (pair e tt) tt l2 (h k2 l2 e2 v))
      (zj (setx K (first L))) (second L) (vjR X) v.
Proof.
  set (d := ext_depth e); set (E := ext_depth_K e).
  refine (eq_trans (fk_ext fx (B := (⟪[] | n | [second M]⟫ : scopes 0 1)) (M := first M) _ (shift_m C ctv (B := ⟪[] | n | []⟫) d E)
                     (fun K2 L2 x2 v2 => apply_wkext (zsub sx (⟪[] | n | [second M]⟫ : scopes 0 1)) e x2 v2) _ _) _).
  destruct K as [[] [nK [[] [kK []]]]].
  cbv beta delta [wkm_with].
  rewrite (wks_tm_tsh (pair n tt) (pair (first M) tt) tt tt (pair e tt) tt).
  cbn [first]; fold d E.
  match goal with |- _ = wk_with _ _ _ (tsh d E (h ?a ?b ?e ?w)) =>
    replace e with (main (vjL X)) by exact (eq_sym (main_vj X)) end.
  refine (eq_trans (f_equal _ (wk_vjL X _ _ (ext_depth_K (main (viR X))))) _).
  refine (eq_trans _ (eq_sym (wk_vjR X _ _ (ext_depth_L (main (viR X)))))).
  exact (tsh_y d E (viR X) _).
Qed.

Context {cm : Commute}.

Lemma wks_tm_var (Kl Kl' : vec 1) (Kr Kr' : vec 0) (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks_tm Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []].
  exact (@c_var _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair k tt)))) n' _ k _ _ here v).
Qed.

Lemma wks_tm_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks_tm Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl' k Kr') (fun k2 l2 e v => wks_tm Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks_tm Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []], wr.
  exact (@c_move _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair k tt)))) (pair n' l) _ _ _
           (fun K L X v => @commute_var n k (pair n' l) K L e h X v) _ _ shere2 T).
Qed.

(** Along two steps, the shifts add up. *)
Lemma wks_tm_app (Kl Kl' Kl'' : vec 1) (Kr Kr' Kr'' : vec 0) wl1 wl2 wr1 wr2 k u :
  wks_tm Kl Kl'' Kr Kr'' (wapp 1 _ _ _ _ _ _ wl1 wl2) (wapp 0 _ _ _ _ _ _ wr1 wr2) k u
  = wks_tm Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks_tm Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  rewrite !wks_tm_tsh.
  destruct Kl as [n []], Kl' as [n' []], Kl'' as [n'' []], wl1 as [e1 []], wl2 as [e2 []].
  cbn [wapp first].
  refine (eq_trans _ (eq_sym (tsh_tsh (ext_depth e2) (ext_depth e1) _ _
             (eq_trans (ext_depth_K (ext_app e1 e2)) (f_equal (fun q => q + n) (ext_depth_app e1 e2))) u))).
  apply tsh_d; apply ext_depth_app.
Qed.

Definition weak_left1 : weakening 1 0 F tv kp :=
  {| wks := wks_tm; wks_here := wks_tm_here; wks_app := wks_tm_app; wks_var := wks_tm_var; wks_kleisli := wks_tm_kleisli |}.

(** *** The first sort's substitution moves past the second's

    [t [[a]] {{b}} = t {{b}} [[(fun k u => u {{b}}) <$> a]]]: [names]
    pushes the first sort's substitutions inside the second's. *)

(** The first sort's substitution on a term, at any scope of the second. *)
Definition hb {n n'} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n') k (u : F n k) : F n' k :=
  fsub0 (aT := 0) (bT := 1) (s := sx) (F := C) (T := F) ⟪[] | 0 | [k]⟫ n n' b u.

(** The shift is the substitution by the weakening. *)
Lemma tsh_wkext {n K k} (e : ext n n K K) (E : K = ext_depth e + n) (u : F n k) :
  tsh (ext_depth e) E u = fsub0 (aT := 0) (bT := 1) (s := sx) (F := C) (T := F) ⟪[] | 0 | [k]⟫ n K (wkext e) u.
Proof. symmetry; exact (eq_trans (wks_tm_tsh (pair n tt) (pair K tt) tt tt (pair e tt) tt k u) (tsh_d _ _ _ _ u eq_refl)). Qed.

(** Along a descent, the substitution lifted under its first sort's
    binders, at the root. *)
Lemma fk_along {n n' l nK nK' L} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n')
    (y : descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK') (t : F nK L) :
  @fkleisli 0 1 sx C F kx (⟪[] | n | [l]⟫ : scopes 0 1) n' (apply (zsub sx (⟪[] | n | [l]⟫ : scopes 0 1)) b) _ _ y t
  = fsub0 (aT := 0) (bT := 1) (s := sx) (F := C) (T := F) ⟪[] | 0 | [L]⟫ nK nK' (lifte (main y) b) t.
Proof.
  rewrite <- (fapp_here_r y) at 1.
  unfold fsub0; apply (fk_rebase_apply (fs := fx) y); intros K2 L2 z v; unfold rebase_m.
  replace (restrict sx y) with (dof (B := (⟪[] | n | []⟫ : scopes 0 0)) (main y)) by (destruct y as [[] [e [er []]]]; reflexivity).
  exact (apply_lifte_rebase (⟪[] | n | []⟫ : scopes 0 0) (main y) b z v).
Qed.

(** Along a descent, the substitution of a term weakened by its first
    sort's binders: the weakening of the substitution. *)
Lemma fsub_y {n n' l nK nK' L} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n')
    (y : descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK') (u : F n L) :
  @fkleisli 0 1 sx C F kx (⟪[] | n | [l]⟫ : scopes 0 1) n' (apply (zsub sx (⟪[] | n | [l]⟫ : scopes 0 1)) b) _ _ y (tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  = tsh (ext_depth (main y)) (ext_depth_L (main y)) (hb b L u).
Proof.
  refine (eq_trans (fk_along b y _) _).
  set (e := main y).
  rewrite (tsh_d _ (ext_depth (ext_inp e)) _ (ext_depth_K (ext_inp e)) u (eq_sym (depth_inp e))), tsh_wkext.
  rewrite (tsh_d _ (ext_depth (ext_out e)) _ (ext_depth_K (ext_out e)) (hb b L u) (eq_sym (depth_out e))), tsh_wkext.
  unfold hb; rewrite !(fam_comp (fs := fx)).
  match goal with |- ?f ?a1 u = ?g ?a2 u =>
    exact (f_equal (fun a => f a u) (lifte_wkext e b (ext_inp e) (ext_out e) (depth_inp e) (depth_out e))) end.
Qed.

(** The term substitution's class: its weakening is the one above. *)
Context (LF : sort_laws 1 0 F tv kp).
#[local] Instance sy0 : SortSyntax 1 0 F := {| svar := tv; slaws := LF; sweak := weak_left1 |}.

Local Notation Bn n := (⟪[n] | 0 | []⟫ : scopes 1 0).

(** The term variables are kept. *)
Lemma hb_var {n n' k} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n') (v : var k) :
  hb b k (tv (zat (pair n tt : vec 1) k (tt : vec 0)) v) = tv (zat (pair n' tt : vec 1) k (tt : vec 0)) v.
Proof. exact (@c_var _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair k tt)))) n' _ k _ _ here v). Qed.

(** A term substitution's morphism, with the type substitution on its
    results: that on its payloads. *)
Lemma comm_gapply0 m0 : forall n n' (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n') (ρ : @nadj {k & sterm (F := F) (Bn n) k}),
  nnest ρ < m0 -> forall Kx Mx s L0 HL Hx Hx' (u : F n Kx),
  hb b L0 (skleisli (refocus (Bn n) Kx) L0 (gapply0 (Bn n) ρ Kx Mx s L0 HL Hx) here u)
  = skleisli (refocus (Bn n') Kx) L0
      (gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ) Kx Mx s L0 HL Hx') here (hb b Kx u).
Proof.
  induction m0 as [|m0 IH]; intros n n' b ρ Hn Kx Mx s L0 HL Hx Hx' u; [lia|].
  refine (@c_move _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair Kx tt)))) (pair n' L0)
            (apply (zsub sx (⟪[] | n | [L0]⟫ : scopes 0 1)) b) (gapply0 (Bn n) ρ Kx Mx s L0 HL Hx)
            (gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ) Kx Mx s L0 HL Hx') _ _ _ shere2 u).
  intros K L X v.
  destruct K as [[] [nK [[] [kK []]]]].
  pose proof (Is_true_s_elim Hx) as Hx0.
  (* both sides along the views, by their root results *)
  cbn [yapp Nat.sub radd] in X |- *.
  rewrite (gapply0_natural (Bn n) ρ Kx Mx s L0 HL Hx (vjL X) v).
  rewrite (gapply0_natural (Bn n') _ Kx Mx s L0 HL Hx' (vjR X) v).
  match goal with |- context [dof ?m] => lazymatch m with context [vjR] => change m with (main (vjL X)) end end.
  set (e := main (vjL X)).
  refine (eq_trans (f_equal _ (wk_vjL X _ _ (ext_depth_K (main (viR X))))) _).
  refine (eq_trans _ (eq_sym (wk_vjR X _ _ (ext_depth_L (main (viR X)))))).
  refine (eq_trans (fsub_y b (viR X) _) _).
  apply tsh_d'.
  (* the root results *)
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth e)) as [Hi|Hi]].
  2: { pose proof (W_inner e _ El Hi) as H.
       rewrite (gapply0_inner (Bn n) ρ Kx Mx s L0 HL Hx (dof e) v H El Hi),
               (gapply0_inner (Bn n') _ Kx Mx s L0 HL Hx' (dof e) v H El Hi).
       apply hb_var. }
  all: assert (Hr : outer (ext_depth e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: pose proof (outer_down_wf e v Hr) as Hv'.
  all: pose proof (napply_nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ (down (ext_depth e) (var_raw v))) as En.
  all: destruct (napply ρ (down (ext_depth e) (var_raw v))) as [w|[u0 ρ']] eqn:E; cbn [resmap] in En.
  1,3: assert (H : Is_true_s (wf_var (second L) (up (s + ext_depth e) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L0 e (down (ext_depth e) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       rewrite (gapply0_var (Bn n) ρ Kx Mx s L0 HL Hx (dof e) v w H Hr E),
               (gapply0_var (Bn n') _ Kx Mx s L0 HL Hx' (dof e) v w H Hr En);
       apply hb_var.
  all: assert (Hρ : Is_true_s (aok (projT1 u0) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u0 ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u0) Mx (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s e HL) as HL1.
  all: rewrite (gapply0_pay (Bn n) ρ Kx Mx s L0 HL Hx (dof e) v u0 ρ' HL1 Hρ Hr E).
  all: rewrite (gapply0_pay (Bn n') _ Kx Mx s L0 HL Hx' (dof e) v (pmapf (hb b) u0) (nmap (pmapf (hb b)) ρ') HL1 Hρ'' Hr En).
  all: do 2 match goal with |- context [?t] => lazymatch t with wk_with _ (dof ?e1) ?k ?u1 => let H := fresh in assert (H : t = u1) by exact (@wk_dof 1 0 F kp sy0 _ _ _ _ _ e1 k u1); rewrite H; clear H end end.
  all: assert (Hlt : nnest ρ' < m0) by (pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E); lia).
  all: exact (IH n n' b ρ' Hlt (projT1 u0) Mx _ _ HL1 Hρ Hρ'' (projT2 u0)).
Qed.

(** A term substitution, then a type substitution: the type substitution,
    then the term substitution with its payloads type-substituted. *)
Theorem comm_sub0 {n n' K K'} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n')
    (a : adj (sterm (F := F) (Bn n)) K K') (t : F n K) :
  hb b K' (sub0 (Bn n) K K' a t) = sub0 (Bn n') K K' (pmap (hb b) a) (hb b K t).
Proof.
  unfold sub0.
  rewrite (apply_gapply0 (Bn n) a top_HL (top_aok a)), (apply_gapply0 (Bn n') (pmap (hb b) a) top_HL (top_aok (pmap (hb b) a))).
  exact (comm_gapply0 (S (nnest (radj_n (adj_raw a)))) n n' b _ (Nat.lt_succ_diag_r _) K K' 0 K' top_HL (top_aok a) (top_aok (pmap (hb b) a)) t).
Qed.

(** As [names] writes it: the Kleisli functions along [apply] at the
    root, the type substitution's inside the payload map. *)
Theorem comm_kl {n n' K K'} (b : adj (sterm (F := C) ⟪[] | 0 | []⟫) n n')
    (a : adj (sterm (F := F) (Bn n)) K K') (t : F n K) :
  @fkleisli 0 1 sx C F kx (refocus (⟪[] | 0 | [K']⟫ : scopes 0 1) n) n' (apply (zsub sx (⟪[] | 0 | [K']⟫ : scopes 0 1)) b) _ _ here
    (@skleisli 1 0 F kp (refocus (Bn n) K) K' (apply (Bn n) a) _ _ here t)
  = @skleisli 1 0 F kp (refocus (Bn n') K) K'
      (apply (Bn n') (pmap (fun k (u : sterm (F := F) (Bn n) k) =>
                              @fkleisli 0 1 sx C F kx (refocus (⟪[] | 0 | [k]⟫ : scopes 0 1) n) n' (apply (zsub sx (⟪[] | 0 | [k]⟫ : scopes 0 1)) b) _ _ here u) a))
      _ _ here
      (@fkleisli 0 1 sx C F kx (refocus (⟪[] | 0 | [K]⟫ : scopes 0 1) n) n' (apply (zsub sx (⟪[] | 0 | [K]⟫ : scopes 0 1)) b) _ _ here t).
Proof. exact (comm_sub0 b a t). Qed.

End Left1.

(** A pair's commuting instance, by [Commute.v]'s tactic. *)
Ltac commute_instance := unfold Commute; commute_proof.
