(** * The tactic [names]

    [names] (with [names_equiv], [names in H] and [names apply c]) is
    defined here, once, from the passes of the files it imports, called
    in a fixed order ([names_with]): the normaliser and its reading of
    substitutions ([SingleNames], [Names]); contexts and their look-ups
    ([CtxNorm]); telescopes and their look-ups and relations
    ([TeleNorm]); renamings and the relations on contexts ([Renaming]);
    usage vectors ([UsageNorm]).  A development gets [names] by
    importing this file, which exports [SingleNames] (the syntax's
    laws and instances). *)

From Stdlib Require Import List.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Names.
From ShiftedNames.Core Require Export SingleNames.
From ShiftedNames.Core Require CtxNorm TeleNorm Renaming UsageNorm.
From Ltac2 Require Import Ltac2 RedFlags.
Set Default Proof Mode "Classic".
Import ListNotations.

(** The kinds of relation [names] knows: on contexts ([crel]), the
    renamings between them ([vrel]), on telescopes ([trel]). *)
Ltac2 rel_kinds () : relk list := [Renaming.crel_kind (); Renaming.vrel_kind (); TeleNorm.trel_kind ()].

(** A candidate for the look-up passes: a look-up in a context
    ([CtxNorm]) or in a telescope ([TeleNorm]). *)
Ltac2 Type look := [ CtxLook (CtxNorm.cand) | TeleLook (TeleNorm.tcand) ].

(** The look-ups of the goal: in it, contexts' first ([CtxNorm.ctx_run])
    then telescopes' ([TeleNorm.tele_run]), both found in one walk over
    the goal's propositions ([CtxNorm.collect_with]); and at the top
    ([has Γ v A] by [CtxNorm.has_goal], [thas Γ v A] by
    [TeleNorm.tele_goal]), after which, as when the contexts' changed
    the goal, the telescopes' are looked for again.  Whether the goal
    had contexts. *)
Ltac2 looks () : bool :=
  let g := Names.goal_now () in
  let h := CtxNorm.mk_ch () in
  let ls := CtxNorm.collect_with
    (fun x => match CtxNorm.cand_of h x with
              | Some k => Some (CtxLook k)
              | None => match TeleNorm.tcand_of x with Some k => Some (TeleLook k) | None => None end
              end)
    (fun l => match l with CtxLook k => k.(CtxNorm.orig) | TeleLook k => k.(TeleNorm.t_orig) end) g in
  let cc := List.flat_map (fun l => match l with CtxLook k => [k] | _ => [] end) ls in
  let tc := List.flat_map (fun l => match l with TeleLook k => [k] | _ => [] end) ls in
  let c := CtxNorm.ctx_run h cc in
  let (f, _) := Names.split_app g in
  let top := Constr.equal f constr:(@Context.has) in
  (if top then CtxNorm.has_goal () else ());
  (if (if top then true else Constr.equal f constr:(@TeleRel.thas)) then
     Control.enter (fun () => TeleNorm.tele_goal (); Control.enter TeleNorm.tele_pass)
   else if c then (match tc with [] => () | _ => TeleNorm.tele_pass () end)
   else TeleNorm.tele_run tc);
  c.

(** What the relation steps and [Renaming.rn_show] run on the goals
    they make (equations of adjustments, look-ups): the look-ups at the
    top, in telescopes, and the pass, not the whole of [names]. *)
Ltac2 names_fwd () : unit :=
  Control.enter CtxNorm.has_goal;
  Control.enter (fun () => TeleNorm.tele_goal (); Control.enter TeleNorm.tele_pass);
  Control.enter names_pass.

(** [names] commits to what it does: a failure after it does not backtrack
    into it.  The passes, in order: relation goals first, as their steps
    can leave much less to look through ([names_rel]); look-ups
    ([looks]); under binders ([binder_pass], the bodies by [names]
    itself); the pass ([names_pass_rn]); then a substitution of a
    context's values that is the identity ([ctx_post]), the relation
    goals again ([names_rel_post]), substitutions by renamings
    ([Renaming.rn_show], only when the goal the pass read had a
    renaming's family) and usage vectors ([UsageNorm.use_pass_on]).
    A pass looks first for what it works on, in the goal as it is
    ([Names.goal_now], not put in normal form for its evars each time);
    after the pass, which can make the goal much larger (payloads
    shown), only at its head and arguments. *)
Ltac2 rec names_with (fill : bool) : unit :=
  Control.enter (fun () => Control.once (fun () =>
    let kits := { kc := [] } in
    let ks := rel_kinds () in
    Control.enter (fun () => names_rel ks kits fill true);
    Control.enter (fun () =>
      let c := looks () in
      Control.enter (fun () => binder_pass (fun () => names_with true));
      Control.enter (fun () =>
      let rn := names_pass_rn () in
      (if c then ctx_post () else ());
      names_rel_post ks names_fwd kits fill (Names.goal_now ());
      (if rn then Control.enter (fun () => Renaming.rn_show names_fwd) else ());
      Control.enter (fun () => UsageNorm.use_pass_on (Names.goal_now ())))))).

Ltac2 names_tac () : unit := names_with true.

Ltac2 Notation "names" := names_tac ().

(** [names] with the relation steps that are equivalences only: not
    under binders or past weakenings. *)
Ltac2 Notation "names_equiv" := names_with false.

(** [names in H]: [names] on the hypothesis [H], the goal left as it is
    (set aside as a local definition while [names] works on [H -> P]); a
    look-up [has Γ v A] that is [H] then made ([CtxNorm.has_hyp]). *)
Ltac2 names_in_plain (id : ident) : unit :=
  let p := Fresh.in_goal @P in
  let g := Control.goal () in
  Std.pose (Some p) g;
  Std.change None (fun _ => Control.hyp p) { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
  Std.revert [id];
  names_tac ();
  Control.enter (fun () =>
    Std.intros false [Std.IntroNaming (Std.IntroIdentifier id)];
    Std.change None (fun _ => g) { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
    Std.clear [p]).

(** [Prod bd b] is opened when [b] uses its variable, or when [bd] is not
    a proposition (a premise stays in the statement, normalised with
    it). *)
Ltac2 opens (vars : ident list) (c : constr) : (binder * constr) option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Prod bd b =>
      if Bool.neg (Constr.Unsafe.noccur_between 1 1 b) then Some (bd, b)
      else
        let tx := Constr.Unsafe.substnl (List.map Control.hyp vars) 0 (Constr.Binder.type bd) in
        if Constr.equal (Constr.type tx) constr:(Prop) then None else Some (bd, b)
  | _ => None
  end.

(** [H : ∀ x̄, Q x̄], its nodes using [x̄]: [Q x̄] normalised with [x̄]
    local variables ([Constr.in_context]), on the goal [Q x̄ -> ?r], [?r]
    then [Q' x̄]; the proof [e : ∀ x̄, Q x̄ -> Q' x̄] gives
    [H' := fun x̄ => e x̄ (H x̄) : ∀ x̄, Q' x̄], which replaces [H].  The
    binders opened are the leading ones that are variables (not
    premises); a premise ends them, and what follows it is normalised
    as an implication. *)
Ltac2 names_in_under (id : ident) (first : binder * constr) : unit :=
  let res := { contents := None } in
  let bds := { contents := [] } in
  let sub vars c := Constr.Unsafe.substnl (List.map Control.hyp vars) 0 c in
  let rec level (bd, b) vars :=
    bds.(contents) := bd :: bds.(contents);
    let x := Fresh.in_goal (match Constr.Binder.name bd with Some n => n | None => @x end) in
    let tx := sub vars (Constr.Binder.type bd) in
    let r := { contents := None } in
    let t := Constr.in_context x tx (fun () =>
      let vars := x :: vars in
      match opens vars b with
      | Some nx =>
          r.(contents) := Some (level nx vars);
          Std.unify (Control.goal ()) constr:(True); Std.exact_no_check constr:(I)
      | None =>
          let qx := sub vars b in
          let rv := open_constr:(_) in
          Std.unify (Control.goal ()) '($qx -> $rv);
          names_tac ();
          Control.enter (fun () =>
            lazy_match! goal with
            | [ |- ?a -> ?c ] =>
                res.(contents) := Some (a, vars);
                Std.unify c a;
                let h := Fresh.in_goal @h in
                Std.intros false [Std.IntroNaming (Std.IntroIdentifier h)];
                Std.exact_no_check (Control.hyp h)
            end)
      end) in
    match r.(contents) with
    | Some b => Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Some x) Constr.Binder.Relevant tx)
                                                         (Constr.Unsafe.closenl [x] 1 b))
    | None => t
    end in
  let pf := level first [] in
  match res.(contents) with
  | Some (q', vars) =>
      let bds := List.rev (bds.(contents)) in
      let newty := List.fold_right (fun bd b => Constr.Unsafe.make (Constr.Unsafe.Prod bd b)) bds
                     (Constr.Unsafe.closenl vars 1 q') in
      let n := List.length bds in
      let rels := List.init n (fun i => Constr.Unsafe.make (Constr.Unsafe.Rel (Int.sub n i))) in
      let body := Names.app pf (List.append rels [Names.app (Control.hyp id) rels]) in
      let term := List.fold_right (fun bd b => Constr.Unsafe.make (Constr.Unsafe.Lambda bd b)) bds body in
      let h' := Fresh.in_goal id in
      Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier h'))) newty
                    (Some (fun () => Std.exact_no_check term)));
      Std.clear [id];
      Std.rename [(h', id)]
  | None => Control.zero Not_found
  end.

(** [names in H]: as [names_in_plain], or, when [H] quantifies over
    variables, under them ([names_in_under]). *)
Ltac2 names_in (id : ident) : unit :=
  Control.enter (fun () =>
    (match opens [] (Constr.type (Control.hyp id)) with
     | Some first =>
         match Control.case (fun () => names_in_under id first) with
         | Val _ => ()
         | Err _ => names_in_plain id
         end
     | None => names_in_plain id
     end);
    Control.enter (fun () =>
      CtxNorm.has_hyp id;
      Control.enter (fun () => TeleNorm.tele_hyp id))).

Ltac2 Notation "names" "in" id(ident) := names_in id.

Tactic Notation "names" "in" hyp(h) := let f := ltac2:(h |- names_in (Option.get (Ltac1.to_ident h))) in f h.

(** ** [names apply c]

    [apply c] up to [names]: the goal and [c]'s statement are put in
    normal form, and then [c] is applied, its premises left as goals
    (after [names]) and then the holes of [c] the user left.  Arguments of
    [c] not given are found from the goal: a bare one ([Δ] in
    [Δ ⊢ …]) is what the goal has there, and an adjustment [σ] that [c]
    concludes with as [subst σ (subst o t)], [o] an opening
    ([⟦ · \ x ⟧] or [⟦ ·; · \ x; y ⟧]), against [subst g t] in the goal,
    is [o]'s inverse then [g] ([⟦ x \ · ⟧ ⨾ g]), which [names] then
    writes as [⟦ x | σ ⟧] when [g] is [⟦ · | G \ x | G[σ] ⟧]; the
    opening's labels, when they are arguments not given, are the ones
    [g] sends the bound variables to, as [names] shows it.  A term [t]
    that [c] concludes with as [subst ⟦ · := u ⟧ t] (the type of a type
    application), against [subst g t₀], is [t₀] under
    [⟦ · | ⟦ \ · as _ ⟧ ⨾ g ⟧].  So an induction hypothesis under an
    opened binder is applied as [names apply IH], with no substitution
    and no cast written.  The other arguments are given
    ([names apply (IH x _ _ H)]); the statement left must have none
    missing, as [names] reads it.  Only the statement is unfolded, at
    its head when the goal's is another ([wfk Δ A k], defined as
    [wf Δ A]), and, when it does not apply as it is, by [cbn] (its
    substitutions pushed through the syntax's constructors), then put
    in normal form again; the goal is read as it is.  The design, and
    what is left, are in [docs/names-apply.md]. *)

(** The adjustment [σ] (of type [ty]) with [o ⨾ σ = g], for an opening
    [o] ([⟦ · \ x ⟧] or [⟦ ·; · \ x; y ⟧], matched as the terms they are:
    a form's notation elaborates the form, and so is not a pattern):
    [o]'s inverse ([⟦ x \ · ⟧], [⟦ x; y \ ·; · ⟧]), then [g]. *)
Ltac2 divide (ty : constr) (o : constr) (g : constr) : constr option :=
  lazy_match! o with
  | cform_id (OPosF (OEnd (cbnd cnil)) ?x) => Some constr:((compose $g (cform_id (OPosB (OEnd (cent cnil $x)))) : $ty))
  | cform_id (OPosF (OPosF (OEnd (cbnd (cbnd cnil))) ?x) ?y) => Some constr:((compose $g (cform_id (OPosB (OPosB (OEnd (cent (cent cnil $x) $y))))) : $ty))
  | _ => None
  end.

(** [c] with its evars that are set replaced by their values. *)
Ltac2 rec nf_evars (c : constr) : constr := Constr.Unsafe.map nf_evars c.

Ltac2 try_unify (a : constr) (b : constr) : unit :=
  match Control.case (fun () => Unification.unify_with_current_ts a b) with
  | Val _ => ()
  | Err _ => ()
  end.

(** The labels the goal's adjustment [g] sends its bound variables
    [·⁰], [·¹], … to, as [names] shows an opened binder:
    [⟦ · | G \ y | G[h] ⟧] (its [h] then read for [·¹]) or [⟦ · \ y ⟧].
    Read off the form; another form gives no label. *)
Ltac2 rec shown_bound (g : constr) : constr list :=
  let is_h h c n := (let (f, a) := Names.split_app c in if Constr.equal f h then Int.equal (Array.length a) n else false) in
  let last c := (let (_, a) := Names.split_app c in Array.get a (Int.sub (Array.length a) 1)) in
  let last2 c := (let (_, a) := Names.split_app c in Array.get a (Int.sub (Array.length a) 2)) in
  let one_in c := (if is_h constr:(@IPosB) c 7 then is_h constr:(@IEmpty) (last c) 4 else false) in
  let (f, a) := Names.split_app g in
  if (if Constr.equal f constr:(@cform) then Int.equal (Array.length a) 9 else false) then
    match Constr.Unsafe.kind (Array.get a 7) with
    | Constr.Unsafe.Lambda _ b =>
        if (if is_h constr:(@OPosF) b 12 then (if is_h constr:(@OEndT) (last2 b) 8 then one_in (last (last2 b)) else false) else false)
        then last b :: shown_bound (Array.get a 8) else []
    | _ => []
    end
  else if (if Constr.equal f constr:(@cform_id) then Int.equal (Array.length a) 7 else false) then
    let b := Array.get a 6 in
    if (if is_h constr:(@OPosF) b 12 then (if is_h constr:(@OEnd) (last2 b) 7 then one_in (last (last2 b)) else false) else false)
    then [last b] else []
  else [].

(** An opening [o] whose labels are evars (the statement's arguments not
    given, [names apply IH] for [names apply (IH x)]): each the label the
    goal's [g] sends its bound variable to. *)
Ltac2 fill_open (o : constr) (g : constr) : unit :=
  let ls := shown_bound g in
  let put x i := if Constr.is_evar x then (if Int.lt i (List.length ls) then try_unify x (List.nth ls i) else ()) else () in
  lazy_match! o with
  | cform_id (OPosF (OEnd (cbnd cnil)) ?x) => put x 0
  | cform_id (OPosF (OPosF (OEnd (cbnd (cbnd cnil))) ?x) ?y) => put x 0; put y 1
  | _ => ()
  end.

(** A term [?t] under a known [⟦ · := u ⟧], against the goal's
    [subst g t₀]: [?t := subst ⟦ · | ⟦ \ · as _ ⟧ ⨾ g ⟧ t₀], the bound
    variable abstracted where [g] sends it (to [u] when it is a
    solution, which [names] then checks; [t₀]'s scope must be a
    successor). *)
Ltac2 under_single (c : constr) (xc : constr array) (xg : constr array) : constr option :=
  lazy_match! nf_evars (Array.get xc 2) with
  | cform_id (OShort (csubb cnil _)) =>
      let (_, ca) := Names.split_app c in
      let (tT, tv, sb) := (Array.get ca 0, Array.get ca 1, Array.get ca 2) in
      let (g0, t0) := (Array.get xg 2, Array.get xg 3) in
      match Control.case (fun () =>
        open_constr:(@NamesLaws.subst $tT $tv $sb _ _ ⟦ · | compose $g0 ⟦ \ · as _ ⟧ ⟧ $t0)) with
      | Val (r, _) => Some r
      | Err _ => None
      end
  | _ => None
  end.

(** [c] (a statement with evars for the arguments not given) and the
    goal [g], walked together while they have the same head, in three
    rounds ([mode]): an adjustment evar of [c] at a substitution (0),
    then an evar where it is bare (1), so that an adjustment is not
    taken from where it is not one of a substitution ([ctx_subst ?σ Γ]);
    then a term evar under a known singleton (2, [under_single]). *)
Ltac2 rec na_walk (mode : int) (c : constr) (g : constr) : unit :=
  if Constr.is_evar c then (if Int.equal mode 1 then try_unify c g else ()) else
  match subst_parts c, subst_parts g with
  | Some (_, xc), Some (_, xg) =>
      let (a, t) := (Array.get xc 2, Array.get xc 3) in
      if Constr.is_evar a then
        (if Int.equal mode 0 then
          match subst_parts t with
          | Some (_, xt) =>
              fill_open (Array.get xt 2) (Array.get xg 2);
              match divide (Constr.type a) (nf_evars (Array.get xt 2)) (Array.get xg 2) with
              | Some d => try_unify a d
              | None => ()
              end
          | None => try_unify a (Array.get xg 2)
          end
        else ())
      else if (if Int.equal mode 2 then Constr.is_evar t else false) then
        (match under_single c xc xg with Some d => try_unify t d | None => () end)
      else ()
  | _, _ =>
      let (fc, ac) := Names.split_app c in
      let (fg, ag) := Names.split_app g in
      if (if Int.equal (Array.length ac) (Array.length ag) then Constr.equal fc fg else false)
      then Array.iter2 (na_walk mode) ac ag else ()
  end.

(** The statement's conclusion [c] against the goal [g]; with different
    heads, [c] unfolded to the goal's ([wfk Δ A k] defined as [wf Δ A]). *)
Ltac2 na_root (mode : int) (c : constr) (g : constr) : unit :=
  let (fc, _) := Names.split_app c in
  let (fg, _) := Names.split_app g in
  let c := nf_evars c in
  if Constr.equal fc fg then na_walk mode c g else na_walk mode (Std.eval_hnf c) g.

(** [t : ty] applied to an evar for each argument a later one or the
    conclusion depends on, up to the first that none does (a premise). *)
Ltac2 rec na_inst (t : constr) (ty : constr) : constr * constr :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.Prod b body =>
      if Constr.Unsafe.noccurn 1 body then (t, ty) else
      let bt := Constr.Binder.type b in
      let e := Names.nocast open_constr:(_ : $bt) in
      na_inst (Names.app t [e]) (Constr.Unsafe.substnl [e] 0 body)
  | _ => (t, ty)
  end.

Ltac2 rec na_concl (ty : constr) : constr :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.Prod _ body => na_concl body
  | _ => ty
  end.


(** The evars left in [c], each once, in order. *)
Ltac2 na_holes (c : constr) : evar list :=
  let acc := { contents := [] } in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Evar e _ =>
        if List.exist (Evar.equal e) (acc.(contents)) then () else acc.(contents) := e :: acc.(contents)
    | _ => Constr.Unsafe.iter go c
    end in
  go c; List.rev (acc.(contents)).

Ltac2 names_apply_tac (p : preterm) : unit :=
  names_tac ();
  Control.enter (fun () =>
    let c := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
               Constr.Pretype.expected_without_type_constraint p in
    let (t, ty) := na_inst c (Constr.type c) in
    let (cc, g) := (na_concl ty, Control.goal ()) in
    na_root 0 cc g;
    na_root 1 cc g;
    na_root 2 cc g;
    let t := nf_evars t in
    let ty := Constr.type t in
    (if Constr.has_evar ty then
       Control.zero (Tactic_failure (Some (Message.concat
         (Message.of_string "names apply: give the arguments not found from the goal in ") (Message.of_constr t))))
     else ());
    let h := Names.fresh @H in
    Std.assert (Std.AssertValue h t);
    names_in h;
    Control.enter (fun () =>
      let app () := Control.case (fun () => Std.apply false false [fun () => (Control.hyp h, Std.NoBindings)] None) in
      let fail () := Control.zero (Tactic_failure (Some (Message.concat
          (Message.of_string "names apply: in normal form, the statement is ")
          (Message.concat (Message.of_constr (Constr.type (Control.hyp h))) (Message.concat (Message.of_string " and the goal ")
          (Message.of_constr (Control.goal ()))))))) in
      match app () with
      | Val _ => ()
      | Err _ =>
          (* the statement reduced, the user's substitutions pushed through
             constructors ([subst ρ (all A B)] as [all (subst ρ A) (subst ⟦ · | ρ ⟧ B)]),
             and in normal form again *)
          Std.cbn RedFlags.all { Std.on_hyps := Some [(h, Std.AllOccurrences, Std.InHyp)]; Std.on_concl := Std.NoOccurrences };
          names_in h;
          Control.enter (fun () => match app () with Val _ => () | Err _ => fail () end)
      end);
    Control.enter (fun () => Std.clear [h]; names_tac ());
    List.iter Control.new_goal (na_holes (nf_evars t))).

Ltac2 Notation "names" "apply" c(preterm) := names_apply_tac c.

Tactic Notation "names" "apply" uconstr(c) :=
  let f := ltac2:(c |- names_apply_tac (Option.get (Ltac1.to_preterm c))) in f c.

(** For Ltac1 proofs. *)
Ltac names := ltac2:(names_tac ()).
Ltac names_equiv := ltac2:(names_with false).
