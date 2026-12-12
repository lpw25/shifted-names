(** * The tactic [names]

    [names] (with [names_equiv], [names in H] and [names apply c]) is
    defined here, once, from the passes of the files it imports, called
    in a fixed order ([names_with]): the normaliser and its reading of
    substitutions ([SingleNames], [Names]); contexts and their look-ups
    ([CtxNorm]); telescopes and their look-ups and relations
    ([TeleNorm]); renamings and the relations on contexts ([Renaming]);
    usage vectors ([UsageNorm]).  A development gets [names] by
    importing this file. *)

From Stdlib Require Import List.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Names SingleNames.
From ShiftedNames.Core Require CtxNorm TeleNorm Renaming UsageNorm.
From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".
Import ListNotations.

(** The kinds of relation [names] knows: on contexts ([crel]), the
    renamings between them ([vrel]), on telescopes ([trel]). *)
Ltac2 rel_kinds () : relk list := [Renaming.crel_kind (); Renaming.vrel_kind (); TeleNorm.trel_kind ()].

(** The look-ups of the goal, at the top ([has Γ v A] by
    [CtxNorm.has_goal], [thas Γ v A] by [TeleNorm.tele_goal]) and in it
    ([TeleNorm.tele_pass]; contexts' by [CtxNorm.ctx_pass], first). *)
Ltac2 tele_looks () : unit := TeleNorm.tele_goal (); Control.enter TeleNorm.tele_pass.

(** What the relation steps and [Renaming.rn_show] run on the goals
    they make (equations of adjustments, look-ups): the look-ups at the
    top and the pass, not the whole of [names]. *)
Ltac2 names_fwd () : unit :=
  Control.enter CtxNorm.has_goal; Control.enter tele_looks; Control.enter names_pass.

(** [names] commits to what it does: a failure after it does not backtrack
    into it.  The passes, in order: relation goals first, as their steps
    can leave much less to look through ([names_rel]); maps of contexts
    and look-ups ([CtxNorm], [TeleNorm]); under binders
    ([binder_pass], the bodies by [names] itself); the pass
    ([names_pass]); then a substitution of a context's values that is the
    identity ([ctx_post]), the relation goals again ([names_rel_post]),
    substitutions by renamings ([Renaming.rn_show]) and usage vectors
    ([UsageNorm.use_pass]).  Each looks first for what it works on, so
    that one with nothing to do costs one look. *)
Ltac2 rec names_with (fill : bool) : unit :=
  Control.enter (fun () => Control.once (fun () =>
    let kits := { kc := [] } in
    let ks := rel_kinds () in
    Control.enter (fun () => names_rel ks kits fill true);
    Control.enter (fun () =>
      let c := CtxNorm.ctx_pass () in
      CtxNorm.has_goal ();
      Control.enter tele_looks;
      Control.enter (fun () => binder_pass (fun () => names_with true));
      Control.enter (fun () =>
      names_pass ();
      (if c then ctx_post () else ());
      names_rel_post ks names_fwd kits fill;
      Control.enter (fun () => Renaming.rn_show names_fwd);
      Control.enter UsageNorm.use_pass)))).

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
    writes as [⟦ x | σ ⟧] when [g] is [⟦ · | G \ x | G[σ] ⟧].  So an
    induction hypothesis under an opened binder is applied as
    [names apply (IH x)], with no substitution and no cast written.  The
    other arguments are given ([names apply (IH x _ _ H)]); the
    statement left must have none missing, as [names] reads it.  Only
    the statement is unfolded, at its head when the goal's is another
    ([wfk Δ A k], defined as [wf Δ A]); the goal is read as it is. *)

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

Ltac2 try_unify (a : constr) (b : constr) : unit :=
  match Control.case (fun () => Unification.unify_with_current_ts a b) with
  | Val _ => ()
  | Err _ => ()
  end.

(** [c] (a statement with evars for the arguments not given) and the
    goal [g], walked together while they have the same head: an evar
    of [c] is set from [g] as above, at substitutions first ([bare]
    false), then where it is bare ([bare] true), so that an adjustment
    is not taken from where it is not one of a substitution
    ([ctx_subst ?σ Γ]). *)
Ltac2 rec na_walk (bare : bool) (c : constr) (g : constr) : unit :=
  if Constr.is_evar c then (if bare then try_unify c g else ()) else
  match subst_parts c, subst_parts g with
  | Some (_, xc), Some (_, xg) =>
      let (a, t) := (Array.get xc 2, Array.get xc 3) in
      if Constr.is_evar a then
        match subst_parts t with
        | Some (_, xt) =>
            match divide (Constr.type a) (Array.get xt 2) (Array.get xg 2) with
            | Some d => try_unify a d
            | None => ()
            end
        | None => try_unify a (Array.get xg 2)
        end
      else ()
  | _, _ =>
      let (fc, ac) := Names.split_app c in
      let (fg, ag) := Names.split_app g in
      if (if Int.equal (Array.length ac) (Array.length ag) then Constr.equal fc fg else false)
      then Array.iter2 (na_walk bare) ac ag else ()
  end.

(** The statement's conclusion [c] against the goal [g]; with different
    heads, [c] unfolded to the goal's ([wfk Δ A k] defined as [wf Δ A]). *)
Ltac2 na_root (bare : bool) (c : constr) (g : constr) : unit :=
  let (fc, _) := Names.split_app c in
  let (fg, _) := Names.split_app g in
  if Constr.equal fc fg then na_walk bare c g else na_walk bare (Std.eval_hnf c) g.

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

(** [c] with its evars that are set replaced by their values. *)
Ltac2 rec nf_evars (c : constr) : constr := Constr.Unsafe.map nf_evars c.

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
    na_root false cc g;
    na_root true cc g;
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
      let hty := Constr.type (Control.hyp h) in
      Control.plus (fun () => Std.apply false false [fun () => (Control.hyp h, Std.NoBindings)] None)
        (fun _ => Control.zero (Tactic_failure (Some (Message.concat
          (Message.of_string "names apply: in normal form, the statement is ")
          (Message.concat (Message.of_constr hty) (Message.concat (Message.of_string " and the goal ")
          (Message.of_constr (Control.goal ())))))))));
    Control.enter (fun () => Std.clear [h]; names_tac ());
    List.iter Control.new_goal (na_holes (nf_evars t))).

Ltac2 Notation "names" "apply" c(preterm) := names_apply_tac c.

Tactic Notation "names" "apply" uconstr(c) :=
  let f := ltac2:(c |- names_apply_tac (Option.get (Ltac1.to_preterm c))) in f c.

(** For Ltac1 proofs. *)
Ltac names := ltac2:(names_tac ()).
Ltac names_equiv := ltac2:(names_with false).
