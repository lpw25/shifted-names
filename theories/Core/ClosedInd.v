(** * Induction on closed terms, derived

    An induction principle for the closed terms of a family (at scopes
    given in the statement, [0] as a rule), whose binders are opened
    with every name, as the user's rules open them:

    [Lemma ty_cind (P : ty 0 -> Prop) :
       (forall v, P (tyvar v)) -> P top -> (forall A B, P A -> P B -> P (arr A B)) ->
       (forall A B, P A -> (forall x, P (subst ⟦ · \ x ⟧ B)) -> P (all A B)) ->
       forall A, P A.
     Proof. closed_ind. Qed.]

    [closed_ind] proves such a principle from its statement.  The
    statement ends with the term it is about ([forall A, P A]); before
    it come the cases, each concluding [P] of a constructor, with [P]
    of the parts as premises (a binder's body opened: [subst ⟦ · \ x ⟧ B],
    [tsubst ⟦ · \ x ⟧ b], [subst ⟦ ·; · \ x; x ⟧ b], under [forall x]).

    The proof is by induction on terms at any scopes, [P] holding of
    each renaming of them to the statement's scopes, one renaming per
    sort the family has variables of ([P (rename s (tsubst (to_adj r)
    t))] for [t : tm N K]): an opened body is a renaming of the body.
    At each constructor the renamings are pushed in ([names], [cbn]),
    the case for it applied, and each of its premises is the induction
    hypothesis at the renamings [names] shows.  The statement's terms
    are then the identity's renamings of themselves.

    The family's scopes are read off its type: each scope argument is
    the family's own sort's (its [Subst] instance, the outermost
    renaming) or another sort's (its [SubstOn] instance).  Not covered:
    mutual families (one predicate each). *)

From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed GPMap NamesLaws Names SingleNames Renaming.
From Ltac2 Require Import Ltac2 RedFlags.
Set Default Proof Mode "Classic".

Module ClosedInd.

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

(** How a scope argument is renamed: by the family's own [Subst]
    instance, or by a [SubstOn] instance of another sort. *)
Ltac2 Type kind := [ Own | On ].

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
    match List.nth ks i with
    | Some k' => if (match k, k' with Own, Own => true | On, On => true | _, _ => false end)
                 then Option.get (ren_at k u i r) else u
    | None => u
    end in
  let u := List.fold_left (fun u ir => step u On ir) u rs in
  List.fold_left (fun u ir => step u Own ir) u rs.

(** The statement through every renaming: for [forall t : T c⃗, G],
    [forall X⃗ (t : T X⃗) r⃗, G[ren r⃗ t / t]], [rᵢ : renaming Xᵢ cᵢ],
    with its number of binders before the renamings. *)
Ltac2 gen_statement (ty : constr) (g : constr) (ks : kind option list) : constr * int * int :=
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
  (over_x scopes [], List.length scopes, List.length scopes).

(** [c] is [p] with its loose [Rel]s (the stripped quantifiers, above
    the [d] binders inside [p]) replaced, syntactically: which case or
    induction hypothesis concludes the goal, found without unifying
    (which, at the wrong one, can compute both sides for seconds). *)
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

(** The conclusion of a hypothesis's type, its quantifiers stripped. *)
Ltac2 rec concl_of (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ b => concl_of b
  | _ => t
  end.

(** [names] until it leaves the goal as it is, at most [n] passes: one
    pass can leave a substitution of another sort inside a stack of
    them (the identity, or one at a variable), and takes it out at the
    next. *)
Ltac2 rec names_fix (n : int) : unit :=
  let g := Control.goal () in
  try (names_tac ());
  if Int.le n 1 then () else
  Control.enter (fun () => if Constr.equal g (Control.goal ()) then () else names_fix (Int.sub n 1)).

Ltac2 fails (s : string) := Control.zero (Tactic_failure (Some (Message.of_string s))).

(** One constructor's case: the renamings pushed in, a case of the
    statement applied, each of its premises an induction hypothesis
    ([old]: the hypotheses that are none). *)
Ltac2 case_tac (passes : int) (cases : ident list) (old : ident list) : unit :=
  let ihs := List.filter (fun (id, _, _) => Bool.neg (List.mem Ident.equal id old)) (Control.hyps ()) in
  (* [names] reads a variable renamed, [tv (rn_var r v)], as [rename r (tv v)]:
     the case for variables takes it after *)
  names_fix passes; ltac1:(rewrite ?rename_var; try cbn); names_fix passes; ltac1:(rewrite ?rename_var, ?pmap_to_adj);
  let g := Control.goal () in
  let fits := List.filter (fun h => shape 0 (concl_of (Constr.type (Control.hyp h))) g) cases in
  let rec apply_one l :=
    match l with
    | [] => fails "closed_ind: no case applies to this constructor"
    | h :: l' => Control.plus (fun () => let c := Control.hyp h in apply $c) (fun _ => apply_one l')
    end in
  apply_one fits;
  Control.enter (fun () =>
    (* an opened body: [names] shows it as a renaming of the body *)
    (match Constr.Unsafe.kind (Control.goal ()) with
     | Constr.Unsafe.Prod _ _ => intros; names_fix passes; ltac1:(rewrite ?pmap_to_adj)
     | _ => ()
     end);
    let g := Control.goal () in
    match List.find_opt (fun (_, _, ty) => shape 0 (concl_of ty) g) ihs with
    | Some (h, _, _) => let c := Control.hyp h in apply $c
    | None => fails "closed_ind: a premise is no induction hypothesis"
    end).

Ltac2 closed_ind () :=
  (* the cases introduced, the term left *)
  let rec intro_cases () :=
    match Constr.Unsafe.kind (Control.goal ()) with
    | Constr.Unsafe.Prod _ b =>
        match Constr.Unsafe.kind b with
        | Constr.Unsafe.Prod _ _ => intro0 (); intro_cases ()
        | _ => ()
        end
    | _ => ()
    end in
  intro_cases ();
  let (ty, g) := match Constr.Unsafe.kind (Control.goal ()) with
                 | Constr.Unsafe.Prod b g => (Constr.Binder.type b, g)
                 | _ => Control.throw (Tactic_failure (Some (Message.of_string "closed_ind: the statement ends with no term")))
                 end in
  let cases := List.map (fun (id, _, _) => id) (Control.hyps ()) in
  let ks := kinds ty in
  (if List.exist Option.is_some ks then () else
     Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "closed_ind: no renaming of the family ")
                                                       (Message.of_constr ty)))));
  let (st, nx, nr) := gen_statement ty g ks in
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
        times nr intro0;
        let old' := List.map (fun (id, _, _) => id) (Control.hyps ()) in
        let rs := List.skipn (Int.sub (List.length old') nr) old' in
        case_tac nr cases (List.append old rs)))));
  (* at the statement's scopes, by the identity *)
  let t := Fresh.in_goal @t in
  Std.intros false [Std.IntroNaming (Std.IntroIdentifier t)];
  let (_, args) := Names.split_app ty in
  let xs := List.filter (fun (_, k) => Option.is_some k) (List.combine (Array.to_list args) ks) in
  let pf := Names.app (Control.hyp hg)
              (List.append (List.map (fun (a, _) => a) xs)
                 (Control.hyp t :: List.map (fun (a, _) => constr:(@identity noterm $a)) xs)) in
  let h := Fresh.in_goal @H in
  Std.assert (Std.AssertValue h pf);
  let rec go n :=
    let ty := Constr.type (Control.hyp h) in
    try (names_in h);
    if Int.le n 1 then () else
    Control.enter (fun () => if Constr.equal ty (Constr.type (Control.hyp h)) then () else go (Int.sub n 1)) in
  go nr;
  Control.enter (fun () => let c := Control.hyp h in exact $c).

End ClosedInd.

(** For Ltac1 proofs. *)
Ltac closed_ind := ltac2:(ClosedInd.closed_ind ()).
