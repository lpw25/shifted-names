(** * Every closed term has it: [closed_all]

    The user defines a predicate on the closed terms of a family (at
    scopes [0] as a rule) inductively, one constructor for each of the
    family's, whose binders are opened with every name:

    [Inductive ty_closed : ty 0 -> Prop :=
     | tc_var v : ty_closed (tyvar v)
     | tc_top : ty_closed top
     | tc_arr A B : ty_closed A -> ty_closed B -> ty_closed (arr A B)
     | tc_all A B : ty_closed A -> (forall x, ty_closed (subst ⟦ · \ x ⟧ B)) -> ty_closed (all A B).]

    and [closed_all] proves that every closed term has it:

    [Lemma ty_closed_all A : ty_closed A.
     Proof. closed_all. Qed.]

    so that [induction (ty_closed_all A)] is induction on closed terms,
    binders opened with every name.  The predicate may be in [Prop] or
    in [Set]/[Type] (a function is then defined by recursion on it).
    Each constructor concludes the predicate of one of the family's
    constructors, with the predicate of the parts as premises, a body
    opened under [forall x] ([subst ⟦ · \ x ⟧ B], [tsubst ⟦ · \ x ⟧ b],
    [subst ⟦ ·; · \ x; x ⟧ b]); they may come in any order.

    The proof is by induction on terms at any scopes, the predicate
    holding of each renaming of them to the statement's scopes, one
    renaming per sort the family has variables of
    ([I (rename s (tsubst (to_adj r) t))] for [t : tm N K]): an opened
    body is a renaming of the body.  At each constructor the renamings
    are pushed in (by [cbn] on the renamed term alone, read by
    [names]), a constructor of the predicate applies, and each of its
    premises is the induction hypothesis: a part as it is, an opened
    body at the renaming [names] shows.  The statement's terms are then
    the identity's renamings of themselves.

    The family's scopes are read off its type: each scope argument is
    the family's own sort's (its [Subst] instance, the outermost
    renaming) or another sort's (its [SubstOn] instance).  Not covered:
    mutual families (one predicate each). *)

From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed GPMap NamesLaws Names SingleNames Renaming.
From Ltac2 Require Import Ltac2 RedFlags.
Set Default Proof Mode "Classic".

Module ClosedAll.

(** [forall (x : ty), f x], with [f] run where [x] is a hypothesis. *)
Ltac2 prod_in (x : ident) (ty : constr) (f : constr -> constr) : constr :=
  match Constr.Unsafe.kind (Names.lam_in x ty f) with
  | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Prod b body)
  | _ => Control.throw Not_found
  end.

Ltac2 intro0 () := Std.intros false [Std.IntroNaming Std.IntroAnonymous].

Ltac2 rec times (n : int) (f : unit -> unit) : unit :=
  if Int.le n 0 then () else (f (); times (Int.sub n 1) f).

Ltac2 elab (f : unit -> constr) : constr option :=
  match Control.case f with Val (c, _) => Some c | Err _ => None end.

Ltac2 fails (s : string) := Control.zero (Tactic_failure (Some (Message.of_string s))).

(** How a scope argument is renamed: by the family's own [Subst]
    instance, or by a [SubstOn] instance of another sort. *)
Ltac2 Type kind := [ Own | On ].

Ltac2 kind_eq (k : kind) (k' : kind) : bool :=
  match k, k' with Own, Own => true | On, On => true | _, _ => false end.

(** [u]'s family with its [i]th argument abstracted. *)
Ltac2 fam_at (u : constr) (i : int) : constr :=
  let (h, args) := Names.split_app (Std.eval_cbv RedFlags.beta (Constr.type u)) in
  let n := Array.length args in
  if Int.equal i (Int.sub n 1) then
    (if Int.equal i 0 then h else Names.app h (List.firstn i (Array.to_list args)))
  else
    let lifted := Array.map (fun a => Constr.Unsafe.liftn 1 1 a) args in
    Array.set lifted i (Constr.Unsafe.make (Constr.Unsafe.Rel 1));
    Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Some @X) Constr.Binder.Relevant constr:(nat))
                          (Names.app h (Array.to_list lifted))).

(** [u] renamed by [r] at its [i]th argument. *)
Ltac2 ren_at (k : kind) (u : constr) (i : int) (r : constr) : constr option :=
  let f := fam_at u i in
  match k with
  | Own => elab (fun () => constr:(@subst $f _ _ _ _ (to_adj $r) $u))
  | On => elab (fun () => constr:(@subst_on _ _ _ $f _ _ _ (to_adj $r) $u))
  end.

(** The kinds of [ty]'s arguments (a family applied to its scopes):
    [None] for one that is no scope. *)
Ltac2 kinds (ty : constr) : kind option list :=
  let (_, args) := Names.split_app ty in
  List.mapi (fun i a =>
    if Constr.equal (Constr.type a) constr:(nat) then
      let test k :=
        let c := { contents := false } in
        let _ := Names.lam_in (Fresh.in_goal @u) ty (fun u =>
          Names.lam_in (Fresh.in_goal @r) constr:(@adj noterm $a $a) (fun r =>
            (match ren_at k u i r with Some _ => c.(contents) := true | None => () end); constr:(I))) in
        c.(contents) in
      if test Own then Some Own else if test On then Some On else None
    else None) (Array.to_list args).

(** [u] renamed by [rs] (the renamings, by position), the other sorts'
    first, the own sort's last. *)
Ltac2 ren_all (ks : kind option list) (u : constr) (rs : (int * constr) list) : constr :=
  let step u k (i, r) :=
    match List.nth_opt ks i with
    | Some (Some k') => if kind_eq k k' then Option.get (ren_at k u i r) else u
    | _ => u
    end in
  let u := List.fold_left (fun u ir => step u On ir) u rs in
  List.fold_left (fun u ir => step u Own ir) u rs.

(** The statement through every renaming: for [forall t : T c⃗, G],
    [forall X⃗ (t : T X⃗) r⃗, G[ren r⃗ t / t]], [rᵢ : renaming Xᵢ cᵢ],
    with its number of scopes. *)
Ltac2 gen_statement (ty : constr) (g : constr) (ks : kind option list) : constr * int :=
  let (h, args) := Names.split_app ty in
  let args := Array.to_list args in
  let scopes := List.filter (fun (_, k, _) => Option.is_some k)
                  (List.mapi (fun i (k, a) => (i, k, a)) (List.combine ks args)) in
  let rec over_x sc acc :=
    match sc with
    | (i, _, _) :: sc' =>
        prod_in (Fresh.in_goal @X) constr:(nat) (fun x => over_x sc' ((i, x) :: acc))
    | [] =>
        let xs := acc in
        let args' := List.mapi (fun i a => match List.find_opt (fun (j, _) => Int.equal i j) xs with
                                          | Some (_, x) => x | None => a end) args in
        let tyX := Names.app h args' in
        prod_in (Fresh.in_goal @t) tyX (fun t =>
          let rec over_r sc rs :=
            match sc with
            | (i, _, c) :: sc' =>
                let x := match List.find_opt (fun (j, _) => Int.equal i j) xs with Some (_, x) => x | None => c end in
                prod_in (Fresh.in_goal @r) constr:(@adj noterm $x $c) (fun r => over_r sc' ((i, r) :: rs))
            | [] => Constr.Unsafe.substnl [ren_all ks t (List.rev rs)] 0 g
            end in
          over_r scopes [])
    end in
  (over_x scopes [], List.length scopes).

(** ** [names] on the goal, of a predicate in any sort

    [names] rewrites in [Prop] goals only.  A goal [I u] in [Set] or
    [Type] is changed into [I u'], [u'] what [names] shows of [u] (on
    [closed_mark u], dropped after), along [u' = u] (by [names]). *)
Definition closed_mark {T : Type} (u : T) : Prop := True.

(** The goal [I p⃗ u] as [I p⃗ u'], by [u' = u] proved by [names]. *)
Ltac2 transport_to (u' : constr) : unit :=
  let g := Control.goal () in
  let (ih, iargs) := Names.split_app g in
  let n := Int.sub (Array.length iargs) 1 in
  let u := Array.get iargs n in
  let ty := Constr.type u in
  let e := Fresh.in_goal @E in
  Names.assert_by e constr:(@eq $ty $u' $u) (fun () => try (names_tac ()); Control.enter (fun () => Std.reflexivity ()));
  let mot := Names.lam_in (Fresh.in_goal @z) ty (fun z =>
               let a := Array.copy iargs in Array.set a n z; Names.app ih (Array.to_list a)) in
  let ec := Control.hyp e in
  let g' := let a := Array.copy iargs in Array.set a n u'; Names.app ih (Array.to_list a) in
  refine '(@eq_rect $ty $u' $mot (_ : $g') $u $ec);
  Std.clear [e].

Ltac2 names_goal () : unit :=
  let g := Control.goal () in
  if Constr.equal (Constr.type g) constr:(Prop) then names_tac () else
  let (_, iargs) := Names.split_app g in
  let u := Array.get iargs (Int.sub (Array.length iargs) 1) in
  let ty := Constr.type u in
  let res := { contents := None } in
  let _ := Control.case (fun () =>
    Names.assert_by (Fresh.in_goal @m) constr:(@closed_mark $ty $u) (fun () =>
      names_tac ();
      (match Constr.Unsafe.kind (Control.goal ()) with
       | Constr.Unsafe.App _ a => res.(contents) := Some (Array.get a 1)
       | _ => ()
       end);
      Control.zero Not_found)) in
  match res.(contents) with
  | Some u' => transport_to u'
  | None => fails "closed_all: names fails"
  end.

(** ** Pushing the renamings in

    The goal [I (ren r⃗ (C a⃗))] changed into [I (C a⃗')], the renamings
    pushed into the parts: by [cbn] on the renamed term alone (never on
    the goal: [I] and its parameters are left as they are), which
    [names] then reads as the parts renamed ([rename r A],
    [rename ⟦ · | r ⟧ B]).  A renaming goes through a binder, and to a
    variable, by computation only: [kl_ty (up 0 (asub a)) B] is not
    convertible to [subst ⟦ · | a ⟧ B], nor the variable's image to
    [rn_var r v], and [names] reads the [kl] functions as [cbn] leaves
    them, their scopes computed.  A variable (a constructor whose one
    part is a [var]: the syntax's variable) is left to [names] and
    [rename_var], with no [cbn]. *)

(** The term under the renamings: the innermost last argument. *)
Ltac2 rec inner (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor _ _ => c
      | _ => inner (Array.get a (Int.sub (Array.length a) 1))
      end
  | _ => c
  end.

(** A variable: a constructor whose one part is a [var]. *)
Ltac2 is_var_con (t : constr) : bool :=
  let (c, args) := Names.split_app t in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor cs _ =>
      let np := Ind.nparams (Ind.data (Constructor.inductive cs)) in
      if Int.equal (Array.length args) (Int.add np 1) then
        let (h, _) := Names.split_app (Constr.type (Array.get args np)) in
        Constr.equal h constr:(var)
      else false
  | _ => false
  end.

Ltac2 push () : unit :=
  let g := Control.goal () in
  let (ih, iargs) := Names.split_app g in
  let n := Int.sub (Array.length iargs) 1 in
  if is_var_con (inner (Array.get iargs n)) then
    (* the renamings of the other sorts drop ([names]), and the
       variable's goes to it ([rename r (tv v)] is [tv (rn_var r v)]) *)
    (try (names_goal ()); ltac1:(rewrite ?rename_var))
  else
    let iargs' := Array.copy iargs in
    Array.set iargs' n (Std.eval_cbn RedFlags.all (Array.get iargs n));
    Std.change None (fun _ => Names.app ih (Array.to_list iargs')) (Names.concl ());
    try (names_goal ()).

(** ** The cases *)

(** [c] is [p] with its loose [Rel]s (the stripped quantifiers, above
    the [d] binders inside [p]) replaced, syntactically: which
    constructor or induction hypothesis concludes the goal, found
    without unifying (which, at the wrong one, can compute both sides
    for seconds). *)
Ltac2 rec shape (d : int) (p : constr) (c : constr) : bool :=
  match Constr.Unsafe.kind p with
  | Constr.Unsafe.Rel i => if Int.gt i d then true else Constr.equal p c
  | Constr.Unsafe.App f a =>
      match Constr.Unsafe.kind c with
      | Constr.Unsafe.App g b =>
          if Int.equal (Array.length a) (Array.length b) then
            if shape d f g then Array.for_all2 (shape d) a b else false
          else false
      | _ => false
      end
  | Constr.Unsafe.Lambda bp p' =>
      match Constr.Unsafe.kind c with
      | Constr.Unsafe.Lambda bc c' =>
          if shape d (Constr.Binder.type bp) (Constr.Binder.type bc) then shape (Int.add d 1) p' c' else false
      | _ => false
      end
  | _ => Constr.equal p c
  end.

(** The conclusion of a type, its quantifiers stripped. *)
Ltac2 rec concl_of (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ b => concl_of b
  | _ => t
  end.

(** One constructor's case: the renamings pushed in, a constructor of
    the predicate ([cases]) applied, each of its premises an induction
    hypothesis ([old]: the hypotheses that are none). *)
Ltac2 case_tac (cases : constr list) (old : ident list) : unit :=
  let ihs := List.filter (fun (id, _, _) => Bool.neg (List.mem Ident.equal id old)) (Control.hyps ()) in
  push ();
  let g := Control.goal () in
  let fits := List.filter (fun c => shape 0 (concl_of (Constr.type c)) g) cases in
  let rec apply_one l :=
    match l with
    | [] => Control.zero (Tactic_failure (Some (Message.concat
              (Message.of_string "closed_all: no constructor of the predicate concludes ") (Message.of_constr g))))
    | c :: l' => Control.plus (fun () => apply $c) (fun _ => apply_one l')
    end in
  Control.once (fun () => apply_one fits);
  Control.enter (fun () =>
    (* an opened body: [names] shows it as a renaming of the body *)
    (match Constr.Unsafe.kind (Control.goal ()) with
     | Constr.Unsafe.Prod _ _ => intros; try (names_goal ())
     | _ => ()
     end);
    let g := Control.goal () in
    match List.find_opt (fun (_, _, ty) => shape 0 (concl_of ty) g) ihs with
    | Some (h, _, _) => let c := Control.hyp h in apply $c
    | None => Control.zero (Tactic_failure (Some (Message.concat
                (Message.of_string "closed_all: no induction hypothesis concludes ") (Message.of_constr g))))
    end).

Ltac2 closed_all () :=
  (* [I t], [t] a hypothesis: [forall t, I t] *)
  (match Constr.Unsafe.kind (Control.goal ()) with
   | Constr.Unsafe.Prod _ _ => ()
   | _ =>
       let (_, a) := Names.split_app (Control.goal ()) in
       match Constr.Unsafe.kind (Array.get a (Int.sub (Array.length a) 1)) with
       | Constr.Unsafe.Var x => Std.revert [x]
       | _ => fails "closed_all: the goal is no predicate of a term"
       end
   end);
  let (ty, g) := match Constr.Unsafe.kind (Control.goal ()) with
                 | Constr.Unsafe.Prod b g => (Constr.Binder.type b, g)
                 | _ => fails "closed_all: the goal is no predicate of a term"
                 end in
  (* the predicate's constructors, at its parameters *)
  let (ih, iargs) := Names.split_app g in
  let cases := match Constr.Unsafe.kind ih with
    | Constr.Unsafe.Ind ind inst =>
        let d := Ind.data ind in
        let ps := List.map (fun p => Constr.Unsafe.substnl [constr:(I)] 0 p)
                    (List.firstn (Int.sub (Array.length iargs) 1) (Array.to_list iargs)) in
        List.init (Ind.nconstructors d) (fun j =>
          Names.app (Constr.Unsafe.make (Constr.Unsafe.Constructor (Ind.get_constructor d j) inst)) ps)
    | _ => fails "closed_all: the goal is no inductive predicate"
    end in
  let ks := kinds ty in
  (if List.exist Option.is_some ks then () else
     Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "closed_all: no renaming of the family ")
                                                       (Message.of_constr ty)))));
  let (st, nx) := gen_statement ty g ks in
  let hg := Fresh.in_goal @Hren in
  Control.once (fun () => Names.assert_by hg st (fun () =>
    Control.enter (fun () =>
      times nx intro0;
      let t := Fresh.in_goal @t in
      Std.intros false [Std.IntroNaming (Std.IntroIdentifier t)];
      let old := List.map (fun (id, _, _) => id) (Control.hyps ()) in
      Std.induction false [{ Std.indcl_arg := Std.ElimOnIdent t; Std.indcl_eqn := None;
                             Std.indcl_as := None; Std.indcl_in := None }] None;
      Control.enter (fun () =>
        let old := List.filter (fun id => Bool.neg (Ident.equal id t)) old in
        times nx intro0;
        let old' := List.map (fun (id, _, _) => id) (Control.hyps ()) in
        let rs := List.skipn (Int.sub (List.length old') nx) old' in
        case_tac cases (List.append old rs)))));
  (* at the statement's scopes, by the identity *)
  let t := Fresh.in_goal @t in
  Std.intros false [Std.IntroNaming (Std.IntroIdentifier t)];
  let (_, args) := Names.split_app ty in
  let xs := List.filter (fun (_, k) => Option.is_some k) (List.combine (Array.to_list args) ks) in
  let pf := Names.app (Control.hyp hg)
              (List.append (List.map (fun (a, _) => a) xs)
                 (Control.hyp t :: List.map (fun (a, _) => constr:(@identity noterm $a)) xs)) in
  let (_, a) := Names.split_app (Constr.type pf) in
  transport_to (Array.get a (Int.sub (Array.length a) 1));
  Control.enter (fun () => exact $pf).

End ClosedAll.

(** For Ltac1 proofs. *)
Ltac closed_all := ltac2:(ClosedAll.closed_all ()).
