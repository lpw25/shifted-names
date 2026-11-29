(** * Prototype: moving a substitution of one sort past one of another

    Two sorts of a family, [i] left of [j]: the scopes are a zipper with
    two holes ([scopes2 a c d]: the [a] sorts left of [i], nearest first;
    [i]'s scope; the [c] sorts between, in order; [j]'s scope; the [d]
    sorts right of [j]).  Seen from either hole it is a one-hole zipper
    ([zi], [zj]).  A step of the witness ([descent2]) has, for each hole,
    its input and output scopes ([ext]), and for every other sort its
    scope.  Each substitution sees the witness with the other hole at its
    input or its output scope ([viL], [viR] from [i]; [vjL], [vjR] from
    [j]): maps over the path.

    The commuting law ([commute]): [i]'s substitution [g] moves past [j]'s
    ([f], becoming [f']) on any term, whenever it does so at each
    variable; and [g] keeps [j]'s variables.  A user registers their two
    Kleisli functions ([register]); at concrete sorts the views plug to
    the user's types by computation.  The law's proof is by induction on
    the term ([commute_proof]).  Checked on System F and on a syntax with
    a sort between.  Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Commute.v *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Scoped Indexed.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under).
From Proto Require Import Focus.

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

Notation descent2 := (path step2).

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
  pmap (fun K _ => zi K) (fun _ L => first L) (fun _ _ _ _ s => svi_in s) X.
Definition viR {B M K L} (X : descent2 B M K L)
    : descent a (c + S d) (zi (sety B (second M))) (first M) (zi (sety K (second L))) (first L) :=
  pmap (fun K L => zi (sety K (second L))) (fun _ L => first L) (fun _ _ _ _ s => svi_out s) X.
Definition vjL {B M K L} (X : descent2 B M K L) : descent (radd c (S a)) d (zj B) (second M) (zj K) (second L) :=
  pmap (fun K _ => zj K) (fun _ L => second L) (fun _ _ _ _ s => svj_in s) X.
Definition vjR {B M K L} (X : descent2 B M K L)
    : descent (radd c (S a)) d (zj (setx B (first M))) (second M) (zj (setx K (first L))) (second L) :=
  pmap (fun K L => zj (setx K (first L))) (fun _ L => second L) (fun _ _ _ _ s => svj_out s) X.

(** Under a binder of [i]'s sort, of [j]'s, of another (for the proofs). *)
Definition xstep {K : scopes2 a c d} {L : tg} : step2 K L (setx K (S (zx K))) (pair (S (first L)) (second L)) :=
  pair (whome a _ _) (pair (ext_under ext_here) (pair (whome c _ _) (pair ext_here (whome d _ _)))).
Definition ystep {K : scopes2 a c d} {L : tg} : step2 K L (sety K (S (zy K))) (pair (first L) (S (second L))) :=
  pair (whome a _ _) (pair ext_here (pair (whome c _ _) (pair (ext_under ext_here) (whome d _ _)))).

Definition xunder {B M K L} (X : descent2 B M K L) := psnoc X xstep.
Definition yunder {B M K L} (X : descent2 B M K L) := psnoc X ystep.

Definition setl (Z : scopes2 a c d) (l : vec a) : scopes2 a c d := pair l (second Z).
Definition setm (Z : scopes2 a c d) (m : vec c) : scopes2 a c d := pair (zl Z) (pair (zx Z) (pair m (second (second (second Z))))).
Definition setr (Z : scopes2 a c d) (r : vec d) : scopes2 a c d := pair (zl Z) (pair (zx Z) (pair (zm Z) (pair (zy Z) r))).

Definition lstep p {K : scopes2 a c d} {L : tg} : step2 K L (setl K (upd a p (S (get a p (zl K))) (zl K))) L :=
  pair (wunder a p _ _ _ _ (whome a (zl K) (zl K))) (pair ext_here (pair (whome c _ _) (pair ext_here (whome d _ _)))).
Definition mstep p {K : scopes2 a c d} {L : tg} : step2 K L (setm K (upd c p (S (get c p (zm K))) (zm K))) L :=
  pair (whome a _ _) (pair ext_here (pair (wunder c p _ _ _ _ (whome c (zm K) (zm K))) (pair ext_here (whome d _ _)))).
Definition rstep p {K : scopes2 a c d} {L : tg} : step2 K L (setr K (upd d p (S (get d p (zr K))) (zr K))) L :=
  pair (whome a _ _) (pair ext_here (pair (whome c _ _) (pair ext_here (wunder d p _ _ _ _ (whome d (zr K) (zr K)))))).

Definition lunder p {B M K L} (X : descent2 B M K L) := psnoc X (lstep p).
Definition munder p {B M K L} (X : descent2 B M K L) := psnoc X (mstep p).
Definition runder p {B M K L} (X : descent2 B M K L) := psnoc X (rstep p).

End Holes.

Notation descent2 := (path step2).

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

(** Two restricted views, equal step by step. *)
Ltac path_eq X :=
  clear - X; unfold viL, viR, vjL, vjR, restrict, restrict_lr, restrict_map;
  induction X as [|? ? ? ? X IHX s]; cbn [pmap]; [reflexivity|rewrite IHX; f_equal];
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
  | intros ? ? ? ? ? Hf; fix IH 4; intros ? ? X t; destruct t; cbn -[pmap];
    first [ exact (Hf _ _ X _) | f_equal; first [ reflexivity | commute_ih IH X | path_eq X | f_equal; path_eq X ] ] ].

(** ** System F: types (sort 0) past terms (sort 1) *)

Definition tm_types_terms := register 2 0 1 (uncurry 2 tm) (@kl_tmty) (@kl_tm) (fun (K : scopes 1 0) (v : var (focus K)) => (tmvar v : tm @ K)).

Theorem tm_commute : commute tm_types_terms.
Proof. commute_proof. Qed.

(** ** A sort in between: types (0) past terms (2), regions (1) between *)

Inductive tm3 (N R K : nat) : Type :=
| var3 (v : var K)
| lam3 (A : ty N) (b : tm3 N R (S K))
| app3 (t u : tm3 N R K)
| rlam3 (b : tm3 N (S R) K)
| tlam3 (b : tm3 (S N) R K).

Arguments var3 {N R K} v.
Arguments lam3 {N R K} A b.
Arguments app3 {N R K} t u.
Arguments rlam3 {N R K} b.
Arguments tlam3 {N R K} b.

(** The user's two Kleisli functions. *)
Fixpoint kl_tm3 {B M} (f : morph 2 0 tm3 B M) {K L} (x : descent 2 0 B M K L) (t : tm3 @ K) : tm3 @ out K L :=
  match t with
  | var3 v => f K L x v
  | lam3 A u => lam3 A (kl_tm3 f (under 2 x) u)
  | app3 t u => app3 (kl_tm3 f x t) (kl_tm3 f x u)
  | rlam3 u => rlam3 (kl_tm3 f (under 1 x) u)
  | tlam3 u => tlam3 (kl_tm3 f (under 0 x) u)
  end.

Fixpoint kl_tm3ty {B : scopes 0 2} {M} (f : morph 0 0 ty _ M) {K L} (x : descent 0 2 B M K L) (t : tm3 @ K) : tm3 @ out K L :=
  match t with
  | var3 v => var3 v
  | lam3 A u => lam3 (kl_ty f x‹+ - -› A) (kl_tm3ty f (under 2 x) u)
  | app3 t u => app3 (kl_tm3ty f x t) (kl_tm3ty f x u)
  | rlam3 u => rlam3 (kl_tm3ty f (under 1 x) u)
  | tlam3 u => tlam3 (kl_tm3ty f (under 0 x) u)
  end.

Definition tm3_types_terms := register 3 0 2 (uncurry 3 tm3) (@kl_tm3ty) (@kl_tm3) (fun (K : scopes 2 0) (v : var (focus K)) => (var3 v : tm3 @ K)).

Theorem tm3_commute : commute tm3_types_terms.
Proof. commute_proof. Qed.
