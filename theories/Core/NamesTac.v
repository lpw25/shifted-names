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
From Ltac2 Require Import Ltac2.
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

    [apply c] up to [names].  The statement's conclusion and the goal
    are walked together; the holes of [c] (the arguments a later one or
    the conclusion depends on, not given) are filled only where the goal
    has one solution for them: a bare argument by what the goal has
    there; an adjustment [?σ] that [c] concludes with between known ones,
    [subst q (subst ?σ (subst p t))] against [subst g t], by [p]'s
    pre-inverse, [g], [q]'s post-inverse (an opening's inverse is the
    closing, a weakening's the contraction, a lift's the lift of the
    inverse), written [⟦ y | R \ x | R[s] ⟧] for [⟦ y \ · ⟧ ⨾ lift s ⨾
    ⟦ · \ x ⟧], the goal's side read past what [cbn] leaves of a
    substitution under binders ([kl (up 0 (asub s)) t], as [subst ⟦ · |
    s ⟧ t]);
    past a weakening [⟦ \ x as _ ⟧], by [⟦ x := ?r | … ⟧], [?r] a hole
    left to the user (the most general solution); a term [?t] under known
    adjustments [a], [subst (g ⨾ ā) t₀]; usage [ucons ?u x ?q] against
    [w], [utail x w] and [uhead x w].  An opening's label not given,
    [⟦ · \ ?x ⟧], is not looked for (any label solves an opening, up to
    the adjustment found): it is an atom for [names], compared with
    [Constr.equal] only, and a hole left to the user, a goal after the
    premises; a premise's context or the user's tactic on it ([exact H],
    [eassumption]) fixes it by unification, or the conclusion does,
    where no adjustment hole takes the opening.  Where there is no
    unique solution otherwise (the body of a type application) the
    argument is given.  Where the two sides still
    differ, they are first unified up to conversion, as [apply] does,
    the statement's head unfolded once when it is another constant than
    the goal's (never the goal's); a part that does not convert is
    proved equal to the goal's by [names], as an equation, and the goal
    moved along it (a cast on that part only).  Then [c] is applied, its
    premises left as goals after [names], then the holes left.  When
    this fails, the goal and the statement are put in normal form whole
    and [c] applied to that.  Neither the goal nor [c] is reduced
    otherwise: a substitution is not pushed through a constructor
    ([cbn in H] is the user's).  The design, and what is left, are in
    [docs/names-apply.md]. *)

Ltac2 rec nf_evars (c : constr) : constr := Constr.Unsafe.map nf_evars c.

Ltac2 unify_ok (ts : TransparentState.t) (a : constr) (b : constr) : bool :=
  match Control.case (fun () => Unification.unify ts a b) with
  | Val _ => true
  | Err _ => false
  end.

(** A renaming's form [⟦ i₁; …; iₙ \ o₁; …; oₙ ⟧], inputs over [cnil]
    and outputs over [OEnd]: its outputs and inputs, innermost first,
    each a name ([Some x]) or [·] ([None]). *)
Ltac2 ren_parts (o : constr) : (constr option list * constr option list) option :=
  let rec ins i acc :=
    match is_app constr:(@cent) 5 i with
    | Some a => ins (Array.get a 3) (Some (Array.get a 4) :: acc)
    | None =>
        match is_app constr:(@cbnd) 4 i with
        | Some a => ins (Array.get a 3) (None :: acc)
        | None => match is_app constr:(@cnil) 2 i with Some _ => Some acc | None => None end
        end
    end in
  let rec outs o acc :=
    match is_app constr:(@OPosF) 12 o with
    | Some a => outs (Array.get a 10) (Some (Array.get a 11) :: acc)
    | None =>
        match is_app constr:(@OPosB) 11 o with
        | Some a => outs (Array.get a 10) (None :: acc)
        | None =>
            match is_app constr:(@OEnd) 7 o with
            | Some a => match ins (Array.get a 6) [] with Some il => Some (acc, il) | None => None end
            | None => None
            end
        end
    end in
  outs o [].

(** The pieces of a form, their instances given. *)
Ltac2 i_nil () := open_constr:(@cnil _ (@cnil_full _ _ _ _)).
Ltac2 i_ent (c : constr) (l : constr) := open_constr:(@cent _ _ (@cent_full _ _ _ _ _ _) $c $l).
Ltac2 i_bnd (c : constr) := open_constr:(@cbnd _ _ (@cbnd_full _ _ _ _ _ _) $c).
Ltac2 s_nil () := open_constr:(@cnil _ (@cnil_short _ _ _)).
Ltac2 s_ent (l : constr) (b : constr) := let n := s_nil () in open_constr:(cform_id (@OShortT _ _ 0 _ _ _ (STail (@cent _ _ (@cent_short _ _ _ _ _) $n $l) $b))).
Ltac2 s_bnd (b : constr) := let n := s_nil () in open_constr:(cform_id (@OShortT _ _ 0 _ _ _ (STail (@cbnd _ _ (@cbnd_short _ _ _ _ _) $n) $b))).
Ltac2 s_sub (x : constr) (b : constr) := let n := s_nil () in open_constr:(cform_id (@OShortT _ _ 0 _ _ _ (STail (@csub _ _ _ (@csub_short _ _ _ _ _) $n $x _) $b))).
Ltac2 s_subb (b : constr) := let n := s_nil () in open_constr:(cform_id (@OShortT _ _ 0 _ _ _ (STail (@csubb _ _ _ (@csubb_short _ _ _ _ _) $n _) $b))).
(** The contraction [⟦ x as a; x as a \ x as a ⟧]. *)
Ltac2 s_contr (x : constr) :=
  let n := i_nil () in
  open_constr:(cform_id (ONamF $x (fun a => OEnd (@cren _ _ _ (@cren_full _ _ _ _ _ _) (@cren _ _ _ (@cren_full _ _ _ _ _ _) $n $x a) $x a)))).

(** The renaming [⟦ ins \ outs ⟧]. *)
Ltac2 ren_form (ins : constr option list) (outs : constr option list) : constr :=
  let i := List.fold_left (fun c x => match x with Some l => i_ent c l | None => i_bnd c end)
             (i_nil ()) ins in
  let o := List.fold_left (fun o y => match y with Some l => open_constr:(OPosF $o $l) | None => open_constr:(OPosB $o) end)
             open_constr:(OEnd $i) outs in
  open_constr:(cform_id $o).

(** [k] is [fun _ => OEnd cnil]. *)
Ltac2 empty_body (k : constr) : bool :=
  match Constr.Unsafe.kind k with
  | Constr.Unsafe.Lambda _ b =>
      match is_app constr:(@OEnd) 7 b with
      | Some a => match is_app constr:(@cnil) 2 (Array.get a 6) with Some _ => true | None => false end
      | None => false
      end
  | _ => false
  end.

(** The weakening [⟦ \ x as _ ⟧] ([Some x]) or [⟦ \ · as _ ⟧] ([None]). *)
Ltac2 wk_of (a : constr) : constr option option :=
  match is_app constr:(@cform_id) 7 a with
  | Some x =>
      let o := Array.get x 6 in
      (match is_app constr:(@ONamF) 12 o with
       | Some y => if empty_body (Array.get y 11) then Some (Some (Array.get y 10)) else None
       | None =>
           match is_app constr:(@ONamB) 11 o with
           | Some y => if empty_body (Array.get y 10) then Some None else None
           | None => None
           end
       end)
  | None => None
  end.

Ltac2 wk_form (x : constr option) : constr :=
  let n := i_nil () in
  match x with
  | Some x => open_constr:(cform_id (ONamF $x (fun _ => OEnd $n)))
  | None => open_constr:(cform_id (ONamB (fun _ => OEnd $n)))
  end.

(** The contraction [⟦ x as a; y as a \ y as a ⟧]: [x]. *)
Ltac2 contr_of (a : constr) : constr option :=
  match is_app constr:(@cform_id) 7 a with
  | Some c =>
      match is_app constr:(@ONamF) 12 (Array.get c 6) with
      | Some o =>
          let y := Array.get o 10 in
          match Constr.Unsafe.kind (Array.get o 11) with
          | Constr.Unsafe.Lambda _ b =>
              let r1 := Constr.Unsafe.make (Constr.Unsafe.Rel 1) in
              match is_app constr:(@OEnd) 7 b with
              | Some e =>
                  match is_app constr:(@cren) 7 (Array.get e 6) with
                  | Some i2 =>
                      match is_app constr:(@cren) 7 (Array.get i2 4) with
                      | Some i1 =>
                          if Bool.and (Bool.and (Constr.equal (Array.get i2 5) y) (Constr.equal (Array.get i2 6) r1))
                               (Bool.and (Constr.equal (Array.get i1 6) r1) (Option.is_some (is_app constr:(@cnil) 2 (Array.get i1 4))))
                          then Some (Array.get i1 5) else None
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

(** Whether the evar [c] is a label. *)
Ltac2 is_label_evar (c : constr) : bool :=
  let t := Constr.type c in
  Bool.or (Constr.equal t constr:(label)) (Constr.equal t constr:(String.string)).

(** Whether [c] has an evar that is not a label: a label hole ([⟦ · \ ?x
    ⟧]) is an atom, as any label [names] does not know, and a form with
    one is read as with a label there. *)
Ltac2 has_open_evar (c : constr) : bool :=
  let r := { contents := false } in
  let rec go c :=
    if r.(contents) then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Evar _ _ => if is_label_evar c then () else r.(contents) := true
    | _ => Constr.Unsafe.iter go c
    end in
  if Constr.has_evar c then (go c; r.(contents)) else false.

(** A pre-inverse ([pre]: [p̄ ⨾ a = id]) or post-inverse ([a ⨾ p̄ = id])
    of [a], read off its form; none for an atom. *)
Ltac2 rec inv (pre : bool) (a : constr) : constr option :=
  if has_open_evar a then None else
  match wk_of a with
  | Some x => if pre then None else
      (match x with Some x => Some (s_contr x) | None => None end)
  | None =>
  match contr_of a with
  | Some x => if pre then Some (wk_form (Some x)) else None
  | None =>
  lazy_match! a with
  | compose ?g ?f =>
      match inv pre f, inv pre g with
      | Some f', Some g' => Some open_constr:(compose $f' $g')
      | _, _ => None
      end
  | identity => Some a
  | cform_id (OShortT (STail (cent cnil ?x) ?b)) =>
      match inv pre b with Some b' => Some (s_ent x b') | None => None end
  | cform_id (OShortT (STail (cbnd cnil) ?b)) =>
      match inv pre b with Some b' => Some (s_bnd b') | None => None end
  | cform_id (OShort (csub cnil ?x _)) => if pre then Some (wk_form (Some x)) else None
  | cform_id (OShort (csubb cnil _)) => if pre then Some (wk_form None) else None
  | cform_id ?o =>
      match ren_parts o with
      | Some (outs, ins) => if Int.equal (List.length outs) (List.length ins) then Some (ren_form outs ins) else None
      | None => None
      end
  | _ => None
  end
  end
  end.

(** A piece of a candidate: an adjustment, or the pre- or
    post-inverse of one, built only once the candidate is read. *)
Ltac2 Type na_item := [ NPlain (constr) | NPre (constr) | NPost (constr) ].

Ltac2 ren1 (a : constr) : (constr option list * constr option list) option :=
  match is_app constr:(@cform_id) 7 a with
  | Some x => ren_parts (Array.get x 6)
  | None => None
  end.

(** The label [x] of an item that is the closing [⟦ x \ · ⟧]. *)
Ltac2 closing_of (i : na_item) : constr option :=
  match i with
  | NPlain c => match ren1 c with Some ([None], [Some x]) => Some x | _ => None end
  | NPre c => match ren1 c with Some ([Some x], [None]) => Some x | _ => None end
  | NPost c => match ren1 c with Some ([Some x], [None]) => Some x | _ => None end
  end.

Ltac2 lift_arg (a : constr) : constr option :=
  lazy_match! a with
  | cform_id (OShortT (STail (cbnd cnil) ?b)) => Some b
  | _ => None
  end.

(** [⟦ y | R \ x | R[b] ⟧] ([⟦ y \ · ⟧ ⨾ lift b ⨾ ⟦ · \ x ⟧]), the lift
    as [names] reads it at the least cost; [⟦ x | b ⟧] when [b]'s type
    is not read and [y] is [x]. *)
Ltac2 rlift_body () : constr :=
  constr:(fun (T : nat -> Type) (N M : nat) (y x : label) (s : adj T N M) => (⟦ y | R \ x | R[s] ⟧ : adj T N M)).

Ltac2 rlift (y : constr) (x : constr) (b : constr) : constr option :=
  let (f, a) := Names.split_app (Constr.type b) in
  if Bool.and (Constr.equal f constr:(@adj)) (Int.equal (Array.length a) 3) then
    Some (Constr.Unsafe.substnl [b; x; y; Array.get a 2; Array.get a 1; Array.get a 0] 0 (lam_body 6 (rlift_body ())))
  else if Constr.equal x y then Some (s_ent x b) else None.

(** [⟦ · | G \ x | G[b] ⟧] (a lift then [⟦ · \ x ⟧], as [names]
    shows it, its input [·] read as [cbnd cnil] or as [names]' own
    [IPosB IEmpty]): [x] and [b]. *)
Ltac2 shown_lift (a : constr) : (constr * constr) option :=
  match is_app constr:(@cform) 9 a with
  | Some ca =>
      (match Constr.Unsafe.kind (Array.get ca 7) with
       | Constr.Unsafe.Lambda _ body =>
           (match is_app constr:(@OPosF) 12 body with
            | Some oa =>
                let x := Array.get oa 11 in
                let some_g := match is_app constr:(@Some) 2 (Array.get oa 9) with
                              | Some sa => Constr.equal (Array.get sa 1) (Constr.Unsafe.make (Constr.Unsafe.Rel 1))
                              | None => false
                              end in
                if Bool.and some_g (Constr.Unsafe.closedn 0 x) then
                  (match is_app constr:(@OEndT) 8 (Array.get oa 10) with
                   | Some ea =>
                       let i := Array.get ea 7 in
                       let one_bnd :=
                         match is_app constr:(@cbnd) 4 i with
                         | Some ba => Option.is_some (is_app constr:(@cnil) 2 (Array.get ba 3))
                         | None =>
                             match is_app constr:(@IPosB) 7 i with
                             | Some ba => Option.is_some (is_app constr:(@IEmpty) 4 (Array.get ba 6))
                             | None => false
                             end
                         end in
                       if one_bnd then Some (x, Array.get ca 8) else None
                   | None => None
                   end)
                else None
            | None => None
            end)
       | _ => None
       end)
  | None => None
  end.

(** [⟦ y \ · ⟧ ⨾ lift b ⨾ ⟦ · \ x ⟧], and [⟦ y \ · ⟧ ⨾ ⟦ · | G \ x |
    G[b] ⟧], written [⟦ y | R \ x | R[b] ⟧]: the same substitution, in
    the form [names] reads a lift in ([y] the label of an opening the
    statement has, [x] the goal's: the same, or [y] a label hole). *)
Ltac2 rec peep (l : na_item list) : na_item list :=
  match l with
  | c :: NPlain m :: NPlain o :: r =>
      let next () := c :: peep (NPlain m :: NPlain o :: r) in
      (match closing_of c, lift_arg m, ren1 o with
       | Some y, Some b, Some ([Some x], [None]) =>
           (match rlift y x b with Some d => peep (NPlain d :: r) | None => next () end)
       | Some y, _, _ =>
           (match shown_lift m with
            | Some (x, b) => (match rlift y x b with Some d => peep (NPlain d :: NPlain o :: r) | None => next () end)
            | None => next ()
            end)
       | _, _, _ => next ()
       end)
  | c :: NPlain m :: r =>
      let next () := c :: peep (NPlain m :: r) in
      (match closing_of c with
       | Some y =>
           (match shown_lift m with
            | Some (x, b) => (match rlift y x b with Some d => peep (NPlain d :: r) | None => next () end)
            | None => next ()
            end)
       | None => next ()
       end)
  | c :: r => c :: peep r
  | [] => []
  end.

(** [a₁ ⨾ … ⨾ aₙ]. *)
Ltac2 seq (l : constr list) : constr option :=
  match l with
  | [] => None
  | a :: r => Some (List.fold_left (fun acc b => open_constr:(compose $b $acc)) a r)
  end.

Ltac2 rec all_some (l : 'a option list) : 'a list option :=
  match l with
  | [] => Some []
  | x :: r => match x, all_some r with Some y, Some ys => Some (y :: ys) | _, _ => None end
  end.

(** The candidate [i₁ ⨾ … ⨾ iₙ] ([identity] when empty), its inverses
    built; none when one has none. *)
Ltac2 resolve (l : na_item list) : constr option :=
  let one i := match i with NPlain c => Some c | NPre c => inv true c | NPost c => inv false c end in
  let rec go l acc :=
    match l with
    | [] => Some (match seq (List.rev acc) with Some d => d | None => open_constr:(identity) end)
    | i :: r => match one i with Some c => go r (c :: acc) | None => None end
    end in
  go (peep l) [].

(** [c] as substitutions [subst aₙ (… (subst a₁ t))] of one instance:
    the instance, [a₁ … aₙ], [t]. *)
Ltac2 chain (c : constr) : (constr * constr list * constr) option :=
  match subst_parts c with
  | Some (sb, x) =>
      let rec go t acc :=
        match subst_parts t with
        | Some (sb', y) => if Constr.equal sb sb' then go (Array.get y 3) (Array.get y 2 :: acc) else (acc, t)
        | None => (acc, t)
        end in
      let (l, b) := go (Array.get x 3) [Array.get x 2] in
      Some (sb, l, b)
  | None => None
  end.

(** What [cbn] leaves of [subst a t] under [d] binders of [a]'s sort,
    the user's function along [up i (… (up i (asub a)))] (or [gsub]),
    read as [subst ⟦ · | … ⟦ · | a ⟧ … ⟧ t] (the substitution it is, by
    [names]' emptying lemma): its adjustment and term.  A reading of
    the goal for the holes only, nothing rewritten (the candidate is
    checked with the rest by [names]); none unless [a] is a
    [T]-adjustment and each binder is of [a]'s sort. *)
Ltac2 kl_read (ty : constr) (c : constr) : (constr * constr) option :=
  match SingleNames.kl_app c with
  | None => None
  | Some (_, _, _, _, sb, t) =>
      let rec ups s acc :=
        match is_app constr:(@ShiftedNames.Core.Single.up) 8 s with
        | Some x => ups (Array.get x 7) (Array.get x 6 :: acc)
        | None => (s, acc)
        end in
      let (base, is) := ups sb [] in
      match SingleNames.gs_of base with
      | None => None
      | Some g =>
          let a := g.(SingleNames.g_a) in
          let i0 := SingleNames.cnt_before (g.(SingleNames.g_tg)) (g.(SingleNames.g_gii)) in
          let own := List.for_all (fun i => match SingleNames.int_of_nat i with Some k => Int.equal k i0 | None => false end) is in
          let (h, aa) := Names.split_app (Constr.type a) in
          if Bool.and own (Bool.and (Constr.equal h constr:(@adj))
                                    (Bool.and (Int.equal (Array.length aa) 3) (Constr.equal (Array.get aa 0) ty)))
          then Some (List.fold_left (fun a _ => s_bnd a) a is, t)
          else None
      end
  end.

(** The goal's side of a substitution of instance [sb] on [ty]-terms
    ([None]: not read past a [subst]): its adjustments and term, the
    term past what [cbn] leaves of a substitution ([kl_read]). *)
Ltac2 gchain (sb : constr) (ty : constr option) (g : constr) : constr list * constr :=
  let past l b :=
    match ty with
    | Some ty => (match kl_read ty b with Some (a, t) => (a :: l, t) | None => (l, b) end)
    | None => (l, b)
    end in
  match chain g with
  | Some (sb', l, b) => if Constr.equal sb sb' then past l b else ([], g)
  | None => past [] g
  end.

(** The family of a substitution [c] ([subst a t]): its first argument. *)
Ltac2 subst_ty (c : constr) : constr option :=
  match is_app constr:(@NamesLaws.subst) 7 c with
  | Some x => Some (Array.get x 0)
  | None => None
  end.

(** The evars of [c]. *)
Ltac2 evars_of (c : constr) : evar list :=
  let acc := { contents := [] } in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Evar e _ =>
        if List.exist (Evar.equal e) (acc.(contents)) then () else acc.(contents) := e :: acc.(contents)
    | _ => Constr.Unsafe.iter go c
    end in
  go c; List.rev (acc.(contents)).

Ltac2 Type na_state := { mutable fresh : evar list }.

(** The labels of [t] not given ([?x] in [⟦ · \ ?x ⟧]): any label
    solves an opening in the conclusion, so they are not looked for but
    left to the user, as atoms for [names] (compared with
    [Constr.equal] only, decided distinct from no other label), each a
    goal after the premises, which a premise's context entries can
    fix. *)
Ltac2 label_holes (t : constr) : evar list :=
  let acc := { contents := [] } in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Evar e _ =>
        if List.exist (Evar.equal e) (acc.(contents)) then ()
        else if is_label_evar c then acc.(contents) := e :: acc.(contents) else ()
    | _ => Constr.Unsafe.iter go c
    end in
  go t; acc.(contents).

(** Unify the hole [h] with [d], the evars [d] brings being holes the
    user is left with. *)
Ltac2 put (st : na_state) (h : constr) (d : constr) : bool :=
  let before := evars_of h in
  if unify_ok (TransparentState.current ()) h d then
    (let nw := List.filter (fun e => Bool.neg (List.exist (Evar.equal e) before)) (evars_of (nf_evars d)) in
     let old := st.(fresh) in
     st.(fresh) := List.append nw old;
     true)
  else false.

(** An adjustment hole [?σ] between known ones, [p ⨾ ?σ ⨾ q = g] ([cl]
    the statement's adjustments, [gl] the goal's, innermost first):
    [p]'s pre-inverse, [g], [q]'s post-inverse; past a weakening
    [⟦ \ x as _ ⟧] next to it, [⟦ x := ?r | … ⟧] with a hole [?r]. *)
Ltac2 solve_adjs (st : na_state) (cl : constr list) (gl : constr list) : bool :=
  let cl := List.map nf_evars cl in
  match List.filter has_open_evar cl with
  | [h] =>
      if Bool.neg (Constr.is_evar h) then false else
      if List.exist has_open_evar gl then false else
      let rec cut_at l acc := match l with
                             | [] => (List.rev acc, [])
                             | a :: r => if Constr.equal a h then (List.rev acc, r) else cut_at r (a :: acc)
                             end in
      let (p, q) := cut_at cl [] in
      let cand pre := resolve (List.append (List.map (fun a => NPre a) pre)
                                 (List.append (List.map (fun a => NPlain a) gl)
                                    (List.map (fun a => NPost a) (List.rev q)))) in
      (match List.rev p with
       | w :: p' =>
           match wk_of w with
           | Some x =>
               (match cand p' with
                | Some r => put st h (match x with Some x => s_sub x r | None => s_subb r end)
                | None => false
                end)
           | None => match cand (w :: p') with Some d => put st h d | None => false end
           end
       | [] => match cand [] with Some d => put st h d | None => false end
       end)
  | _ => false
  end.

(** A substitution [c] of the statement with a hole, against [g]
    ([gl], [gb]: the goal's adjustments and term): an adjustment hole
    by [solve_adjs]; a term hole [?t] under known ones [a]:
    [subst (g ⨾ ā) t₀], [ā] the post-inverse. *)
Ltac2 solve_chain (st : na_state) (c : constr) (gl : constr list) (gb : constr) : bool :=
  match chain c with
  | None => false
  | Some (_, cl, cb) =>
      let cl := List.map nf_evars cl in
      let cb := nf_evars cb in
      match List.filter has_open_evar cl with
      | [_] =>
          if Constr.has_evar cb then false else
          if Bool.neg (Constr.equal cb gb) then false else
          solve_adjs st cl gl
      | [] =>
          if Bool.neg (Constr.is_evar cb) then false else
          (match is_app constr:(@NamesLaws.subst) 7 c with
           | None => false
           | Some ca =>
               match gl, cl with
               | [], [] => put st cb gb
               | _, _ =>
                   match resolve (List.append (List.map (fun a => NPlain a) gl) (List.map (fun a => NPost a) (List.rev cl))) with
                   | Some a =>
                       let (t0, t1, t2) := (Array.get ca 0, Array.get ca 1, Array.get ca 2) in
                       put st cb open_constr:(@NamesLaws.subst $t0 $t1 $t2 _ _ $a $gb)
                   | None => false
                   end
               end
           end)
      | _ => false
      end
  end.

(** An adjustment [a₁ ⨾ … ⨾ aₙ] as [a₁ … aₙ] (innermost first). *)
Ltac2 rec adj_list (a : constr) : constr list :=
  match is_app constr:(@Indexed.compose) 6 a with
  | Some x => List.append (adj_list (Array.get x 5)) (adj_list (Array.get x 4))
  | None => [a]
  end.

(** Whether [c] is an adjustment. *)
Ltac2 is_adj (c : constr) : bool :=
  let (f, a) := Names.split_app (Constr.type c) in
  Bool.and (Constr.equal f constr:(@adj)) (Int.equal (Array.length a) 3).

(** [ucons ?u x ?q] against [w]: [utail x w], [uhead x w]. *)
Ltac2 solve_ucons (st : na_state) (c : constr) (g : constr) : bool :=
  lazy_match! c with
  | Usage.ucons ?u ?x ?q =>
      if Constr.has_evar x then false else
      if Bool.neg (Bool.or (Constr.is_evar u) (Constr.is_evar q)) then false else
      (lazy_match! g with
       | Usage.ucons _ ?y _ => if Constr.equal x y then put st c g else false
       | _ =>
           let a := if Constr.is_evar u then put st u open_constr:(Usage.utail $x $g) else true in
           let b := if Constr.is_evar q then put st q open_constr:(Usage.uhead $x $g) else true in
           Bool.and a b
       end)
  | _ => false
  end.

(** Whether [names] reads [c] as a whole (a substitution, an
    adjustment, a context, a telescope, usage), so that it is not taken
    apart (the parts of an equal pair need not be equal). *)
Ltac2 na_unit (c : constr) : bool :=
  match subst_parts c with
  | Some _ => true
  | None =>
      let (f, _) := Names.split_app (Constr.type c) in
      if Constr.equal f constr:(@adj) then true
      else if Constr.equal f constr:(@VMap.vmap) then true
      else Constr.equal f constr:(@Tele.tele)
  end.

(** A pair of a statement's subterm and the goal's where they differ,
    at [path] in the goal (argument indices, root first). *)
Ltac2 Type na_pair := { pc : constr; pg : constr; ppath : int list }.

(** Whether [c] has a hole the user is not left with. *)
Ltac2 has_hole (st : na_state) (c : constr) : bool :=
  List.exist (fun e => Bool.neg (List.exist (Evar.equal e) (st.(fresh)))) (evars_of c).

(** The statement's conclusion [c] and the goal [g], walked together
    while they have one head (not one [names] reads as a whole), the
    pairs where they differ.  The statement's head unfolded once
    ([red]), never the goal's, when it is another constant than the
    goal's and they do not convert. *)
Ltac2 rec na_pairs (path : int list) (c : constr) (g : constr) (acc : na_pair list) : na_pair list :=
  let c := nf_evars c in
  let here () := { pc := c; pg := g; ppath := List.rev path } :: acc in
  if Constr.equal c g then acc else
  if Constr.is_evar c then here () else
  if Bool.or (na_unit c) (na_unit g) then here () else
  let (fc, ac) := Names.split_app c in
  let (fg, ag) := Names.split_app g in
  if Constr.equal fc fg then
    (if Int.equal (Array.length ac) (Array.length ag) then
       let r := { contents := acc } in
       Array.iteri (fun i x => r.(contents) := na_pairs (i :: path) x (Array.get ag i) (r.(contents))) ac;
       r.(contents)
     else here ())
  else if Constr.is_const fc then
    (if Bool.and (Bool.neg (Constr.has_evar c)) (unify_ok (TransparentState.current ()) c g) then acc else
     match Control.case (fun () => Std.eval_red c) with
     | Val (c', _) => if Constr.equal c' c then here () else
                      (let (fc', _) := Names.split_app c' in
                       if Constr.equal fc' fg then na_pairs path c' g acc else here ())
     | Err _ => here ()
     end)
  else here ().

(** The holes of the statement, found from the pairs: the unique
    solutions first (substitutions, usage), then a hole the goal has a
    term for. *)
Ltac2 na_solve (st : na_state) (ps : na_pair list) : unit :=
  let chains empty :=
    List.iter (fun p =>
      let c := nf_evars (p.(pc)) in
      if Constr.has_evar c then
        (match subst_parts c with
         | Some (sb, _) =>
             let (gl, gb) := gchain sb (subst_ty c) (p.(pg)) in
             (match gl with
              | [] => if Bool.and empty (Bool.neg (Constr.is_constructor (fst (Names.split_app gb))))
                      then let _ := solve_chain st c gl gb in () else ()
              | _ => if empty then () else let _ := solve_chain st c gl gb in ()
              end)
         | None =>
             if empty then () else
             if Bool.and (is_adj c) (Bool.neg (Constr.is_evar c)) then let _ := solve_adjs st (adj_list c) (adj_list (p.(pg))) in ()
             else let _ := solve_ucons st c (p.(pg)) in ()
         end)
      else ()) ps in
  chains false;
  chains true;
  List.iter (fun p =>
    let c := nf_evars (p.(pc)) in
    if Constr.is_evar c then let _ := put st c (p.(pg)) in () else ()) ps.

(** [l = r] closed when [names] has put both sides in one form: up to
    implicit arguments and binder names, or up to conversion where
    [names] leaves an index it computed ([tvar (fvar y 0)] at a scope
    [get … (restr …)] against one at [0]). *)
Ltac2 na_close () : unit :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [ |- ?l = ?r ] =>
        if unify_ok TransparentState.empty l r then exact eq_refl
        else if unify_ok (TransparentState.current ()) l r then exact eq_refl
        else Control.zero (Tactic_failure (Some (Message.concat (Message.of_string "names apply: the parts differ in normal form: ")
                                                   (Message.concat (Message.of_constr l) (Message.concat (Message.of_string " and ") (Message.of_constr r))))))
    end).

(** [t] with the subterm at [path] replaced by [Rel 1]. *)
Ltac2 rec abstract_at (t : constr) (path : int list) : constr :=
  match path with
  | [] => Constr.Unsafe.make (Constr.Unsafe.Rel 1)
  | i :: r =>
      let (f, a) := Names.split_app t in
      let a := Array.copy a in
      Array.set a i (abstract_at (Array.get a i) r);
      Names.app f (Array.to_list a)
  end.

(** The goal, at [path], from [c] in its place and an equation [e : c
    = g]. *)
Ltac2 na_transport (path : int list) (c : constr) (g : constr) (e : constr) : unit :=
  let k := abstract_at (Control.goal ()) path in
  let ty := Constr.type g in
  let mot := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @y) ty) k) in
  let kc := Constr.Unsafe.substnl [c] 0 k in
  Control.refine (fun () => open_constr:(@eq_ind $ty $c $mot (_ : $kc) $g $e)).

(** The equation [c = g] of a pair by [names], as a hypothesis; with a
    hole left in [c], [names] first reads it as an atom, the hole is
    then found against the goal's side as [names] shows it, and
    [names] again. *)
Ltac2 na_equation (st : na_state) (p : na_pair) : ident :=
  let c := nf_evars (p.(pc)) in
  let g := p.(pg) in
  let e := Names.fresh @E in
  Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier e))) constr:($c = $g)
    (Some (fun () =>
      (if has_hole st c then
        (names_tac ();
         Control.enter (fun () =>
           lazy_match! goal with
           | [ |- _ = ?r ] =>
               match subst_parts c with
               | Some (sb, _) =>
                   let (gl, gb) := gchain sb (subst_ty c) r in
                   if solve_chain st c gl gb then () else Control.zero (Tactic_failure None)
               | None => Control.zero (Tactic_failure None)
               end
           end))
       else ());
      Control.enter (fun () => names_tac (); na_close ()))));
  e.

(** The pairs [c ≠ g] left: [c] converts to [g] (as [apply] unifies;
    a pair [names] reads as a whole, syntactically only), or an
    equation by [names] and the goal moved along it. *)
Ltac2 na_parts (st : na_state) (pre : int list) (ps : na_pair list) : ident list :=
  let es := { contents := [] } in
  List.iter (fun p =>
    let c := nf_evars (p.(pc)) in
    let g := p.(pg) in
    let both := Bool.and (na_unit c) (na_unit g) in
    let conv := if Constr.equal c g then true
                else if both then unify_ok TransparentState.empty c g
                else unify_ok (TransparentState.current ()) c g in
    if conv then () else
    (if has_hole st c then
       (match subst_parts c with
        | Some _ => ()
        | None => Control.zero (Tactic_failure (Some (Message.of_string "names apply: a hole not found")))
        end)
     else ());
    if conv then () else
    let e := na_equation st p in
    es.(contents) := e :: es.(contents);
    let c := nf_evars (p.(pc)) in
    na_transport (List.append pre (p.(ppath))) c g (Control.hyp e)) ps;
  es.(contents).

(** [names_eq]: an equation [l = r] whose sides may have holes, solved
    as [names apply] solves its statement's against the goal: the holes
    with a unique solution filled in (an adjustment between known ones,
    [p ⨾ ?σ ⨾ q = g]; a term under known adjustments; [ucons]; a bare
    hole), the parts still differing each proved by [names], the rest
    by conversion.  The holes are looked for on the left, or on the
    right when only it has some.  A label hole is an atom.  Fails when
    a hole is not found or the sides differ in normal form. *)
Ltac2 names_eq_tac () : unit :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [ |- ?l = ?r ] =>
        let (l, r) :=
          if Bool.and (Bool.neg (has_open_evar l)) (has_open_evar r) then
            (Std.symmetry { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences }; (r, l))
          else (l, r) in
        let st := { fresh := label_holes (Control.goal ()) } in
        na_solve st (na_pairs [] l r []);
        let l := nf_evars l in
        if is_adj l then (names_tac (); Control.enter na_close)
        else
          let es := na_parts st [2] (na_pairs [] l r []) in
          Control.enter (fun () => Std.clear es; na_close ())
    | [ |- _ ] => Control.zero (Tactic_failure (Some (Message.of_string "names_eq: not an equation")))
    end).

Ltac2 Notation "names_eq" := names_eq_tac ().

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

Ltac2 na_missing (st : na_state) (t : constr) : unit :=
  let rest := List.filter (fun e => Bool.neg (List.exist (Evar.equal e) (st.(fresh)))) (evars_of (nf_evars (Constr.type t))) in
  match rest with
  | [] => ()
  | _ => Control.zero (Tactic_failure (Some (Message.concat
           (Message.of_string "names apply: give the arguments not found from the goal in ") (Message.of_constr t))))
  end.

(** By parts: the goal and the statement compared, the parts that
    differ each an equation by [names]; then [apply]. *)
Ltac2 na_by_parts (t : constr) (cc : constr) : unit :=
  let st := { fresh := label_holes t } in
  let g := Control.goal () in
  let ps := na_pairs [] cc g [] in
  na_solve st ps;
  let ps := na_pairs [] (nf_evars cc) g [] in
  let es := na_parts st [] ps in
  let t := nf_evars t in
  na_missing st t;
  Std.apply false false [fun () => (t, Std.NoBindings)] None;
  Control.enter (fun () => Std.clear es; names_tac ()).

(** In full: [names] on the goal and on the statement, then [apply]. *)
Ltac2 na_full (t : constr) (cc : constr) : unit :=
  names_tac ();
  Control.enter (fun () =>
    let st := { fresh := label_holes t } in
    let g := Control.goal () in
    na_solve st (na_pairs [] cc g []);
    let t := nf_evars t in
    na_missing st t;
    let h := Names.fresh @H in
    Std.assert (Std.AssertValue h t);
    names_in h;
    Control.enter (fun () =>
      match Control.case (fun () => Std.apply false false [fun () => (Control.hyp h, Std.NoBindings)] None) with
      | Val _ => ()
      | Err _ =>
          Control.zero (Tactic_failure (Some (Message.concat
            (Message.of_string "names apply: in normal form, the statement is ")
            (Message.concat (Message.of_constr (Constr.type (Control.hyp h))) (Message.concat (Message.of_string " and the goal ")
            (Message.of_constr (Control.goal ())))))))
      end);
    Control.enter (fun () => Std.clear [h]; names_tac ())).

(** The evars left in [c], each once, in order. *)
Ltac2 na_holes (c : constr) : evar list := evars_of c.

Ltac2 names_apply_tac (p : preterm) : unit :=
  Control.enter (fun () =>
    let c := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
               Constr.Pretype.expected_without_type_constraint p in
    let (t, ty) := na_inst c (Constr.type c) in
    let cc := na_concl ty in
    (match Control.case (fun () => na_by_parts t cc) with
     | Val _ => ()
     | Err _ => na_full t cc
     end);
    List.iter Control.new_goal (na_holes (nf_evars t))).

Ltac2 Notation "names" "apply" c(preterm) := names_apply_tac c.

Tactic Notation "names" "apply" uconstr(c) :=
  let f := ltac2:(c |- names_apply_tac (Option.get (Ltac1.to_preterm c))) in f c.

(** For Ltac1 proofs. *)
Ltac names := ltac2:(names_tac ()).
Ltac names_equiv := ltac2:(names_with false).
Ltac names_eq := ltac2:(names_eq_tac ()).
