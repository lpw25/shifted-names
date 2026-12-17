(** * The [names] tactic

    [names] rewrites every adjustment [adj T N M] built from context forms
    (full [⟦ I \ O ⟧], [⟦ I | Γ \ O | Γ[σ] ⟧] and short [⟦ I; σ ⟧], and so
    [lift] and [lift_free]), [∘], [⟦⟧] and [at_scope] to its normal form,
    shown as context forms, with any other adjustment as an atom; it then
    evaluates the variables those normal forms send to variables or terms.
    Equal adjustments get the same normal form, so an equation is proved
    by [names; reflexivity].  Labels may be concrete strings or
    variables; the order between label variables comes from hypotheses
    [label_lt x y] in the context ([label_compare] provides them by case
    analysis).

    An adjustment is taken to the raw layer and reified into [aexp].  Its
    normal form is computed by [HNorm] and shown ([HDisplay]): shared
    definitions and an expression, which are rendered as [share]s and
    context forms.  The rewrite [a = b] to the rendered form is proved by
    [HShow.hshow_sound]: the expression [b] unfolds to is the one shown,
    and it means [a]; nothing is normalised again.

    The tactic is written in Ltac2 ([names] is also an Ltac1 tactic, for
    Ltac1 proofs).  Its cost grows linearly with the adjustment, apart
    from what the normaliser and the display do:
    - the raw layer is unfolded one head at a time as the reifier goes,
      so terms and atoms are left as written;
    - environments are maps and arrays; an atom that is not a variable is
      compared up to conversion only with entries it could be convertible
      to;
    - indices are passed to and read back from [vm_compute] in binary;
    - rendering happens in a goal holding only what the types need, with
      placeholders for labels, terms and atoms (creating an evar costs
      time in the size of its context);
    - proof terms are built directly, checked by the kernel at [Qed];
    - a normal form [names] has produced is not normalised again.

    This file has the steps; the tactic is defined in [SingleNames],
    which runs them between its passes for the one-sort core's
    substitutions. *)

From Stdlib Require Import NArith List String Arith Bool StrictProp.
Open Scope bool_scope.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Indexed Syntax Normalise HConcrete HShow Braun HShowB Conv MatShow GPMap RenamingBase.
From ShiftedNames.Core Require Export NamesLaws.
From ShiftedNames.Core Require HNorm Single SingleNamesLaws SingleSyn.
Import ListNotations.

(** ** Ltac2 *)

From Ltac2 Require Import Ltac2.

(** ** Tables *)

(** Entries in order of first occurrence (kept latest first); entries
    that are variables, or a raw adjustment of a variable, are also kept
    by name. *)
Ltac2 Type tbl := { mutable items : constr list; mutable size : int; mutable vars : (ident, int) FMap.t }.

Ltac2 new_tbl () : tbl := { items := []; size := 0; vars := FMap.empty FSet.Tags.ident_tag }.

Ltac2 is_raw (f : constr) : bool :=
  match Constr.Unsafe.kind f with
  | Constr.Unsafe.Constant _ _ => Constr.equal f constr:(@adj_raw)
  | _ => false
  end.

Ltac2 key_of (x : constr) : ident option :=
  match Constr.Unsafe.kind x with
  | Constr.Unsafe.Var id => Some id
  | Constr.Unsafe.App f args =>
      let n := Array.length args in
      if Int.equal n 0 then None else
      match Constr.Unsafe.kind (Array.get args (Int.sub n 1)) with
      | Constr.Unsafe.Var id => if is_raw f then Some id else None
      | _ => None
      end
  | Constr.Unsafe.Proj _ _ c =>
      match Constr.Unsafe.kind c with Constr.Unsafe.Var id => Some id | _ => None end
  | _ => None
  end.

Ltac2 rec find_idx (p : constr -> bool) (l : constr list) (i : int) : int option :=
  match l with
  | [] => None
  | y :: r => if p y then Some i else find_idx p r (Int.add i 1)
  end.

Ltac2 tbl_push (t : tbl) (x : constr) : int :=
  let i := (t.(size)) in
  t.(items) := x :: (t.(items));
  t.(size) := Int.add i 1;
  i.

(** An entry's index, the entry added if it is not there: entries are
    compared syntactically (variables by name). *)
Ltac2 tbl_add (lets : ident FSet.t) (t : tbl) (x : constr) : int :=
  match key_of x with
  | Some id =>
      match FMap.find_opt id (t.(vars)) with
      | Some i => i
      | None => let i := tbl_push t x in t.(vars) := FMap.add id i (t.(vars)); i
      end
  | None =>
      match find_idx (Constr.equal x) (List.rev (t.(items))) 0 with
      | Some i => i
      | None => tbl_push t x
      end
  end.

Ltac2 app (f : constr) (args : constr list) : constr := Constr.Unsafe.make (Constr.Unsafe.App f (Array.of_list args)).

(** [fun (x : ty) => f x], with [f] run where [x] is a hypothesis.  The
    body is never type checked here (the kernel checks the proof at
    [Qed]): [Constr.in_context] with [refine] would type check it, which
    on proof bodies costs more than building them. *)
Ltac2 lam_in (x : ident) (ty : constr) (f : constr -> constr) : constr :=
  let r := { contents := None } in
  let _ := Constr.in_context x ty (fun () =>
    r.(contents) := Some (f (Control.hyp x));
    Std.unify (Control.goal ()) constr:(True); Std.exact_no_check constr:(I)) in
  match r.(contents) with
  | Some b => Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Some x) Constr.Binder.Relevant ty)
                                                      (Constr.Unsafe.closenl [x] 1 b))
  | None => Control.throw Not_found
  end.

(** [f ()], or [g e] if it fails with [e], leaving no choice point: a
    failure later does not come back to try [g] ([Control.plus] would,
    and its choice points multiply). *)
Ltac2 attempt (f : unit -> 'a) (g : exn -> 'a) : 'a :=
  match Control.case f with Val (x, _) => x | Err e => g e end.

(** ** Literals *)

Ltac2 Type nats := { mutable lits : constr array; mutable nlits : int }.

Ltac2 new_nats () : nats := { lits := Array.make 1 constr:(O); nlits := 1 }.

(** [i] as a [nat] numeral, numerals shared. *)
Ltac2 nat_lit (ns : nats) (i : int) : constr :=
  (if Int.lt i (ns.(nlits)) then () else
   let n := Int.add i 1 in
   let a := Array.make n constr:(O) in
   Array.blit (ns.(lits)) 0 a 0 (ns.(nlits));
   let s := constr:(S) in
   let rec fill k :=
     if Int.lt k n then
       (Array.set a k (Constr.Unsafe.make (Constr.Unsafe.App s [| Array.get a (Int.sub k 1) |])); fill (Int.add k 1))
     else () in
   fill (ns.(nlits));
   ns.(lits) := a; ns.(nlits) := n);
  Array.get (ns.(lits)) i.

Ltac2 rec pos_lit (i : int) : constr :=
  if Int.equal i 1 then constr:(xH)
  else let p := pos_lit (Int.div i 2) in
       if Int.equal (Int.mod i 2) 0 then constr:(xO $p) else constr:(xI $p).

Ltac2 n_lit (i : int) : constr :=
  if Int.equal i 0 then constr:(N0) else let p := pos_lit i in app constr:(Npos) [p].

Ltac2 rec int_of_pos (p : constr) : int :=
  lazy_match! p with
  | xH => 1
  | xO ?q => Int.mul 2 (int_of_pos q)
  | xI ?q => Int.add 1 (Int.mul 2 (int_of_pos q))
  end.

Ltac2 int_of_n (n : constr) : int :=
  lazy_match! n with
  | N0 => 0
  | Npos ?p => int_of_pos p
  end.

Ltac2 int_of_nat (n : constr) : int :=
  let s := constr:(S) in
  let rec go n acc :=
    match Constr.Unsafe.kind n with
    | Constr.Unsafe.App f args => if Constr.equal f s then go (Array.get args 0) (Int.add acc 1) else Control.zero Not_found
    | Constr.Unsafe.Constructor _ _ => acc
    | _ => Control.zero Not_found
    end in
  go n 0.

(** An index as [idx] writes it. *)
Ltac2 rec is_nat_lit (n : constr) : bool :=
  lazy_match! n with
  | O => true
  | S ?m => is_nat_lit m
  | _ => false
  end.

Ltac2 rec is_string_lit (s : constr) : bool :=
  lazy_match! s with
  | EmptyString => true
  | String _ ?r => is_string_lit r
  | _ => false
  end.

(** ** Reification

    Reification reads the syntax as it is written, with no reduction:
    [⨾], [⟦⟧], context forms (their entries written with the [CEnt]...
    classes or the constructors), [at_scope] and [share]; anything else,
    and a context form with an entry it cannot read (a variable that is
    not a literal), is an atom.  The expression it gives is what
    [adj_raw] of the syntax computes to ([aedenB]), as the kernel checks:
    the reifier follows [octx_den], [ictx_den], [sctx_den] and
    [pctx_den]. *)

(** An index in the input: small ones as numerals, others as
    [N.to_nat] of a binary numeral, so that the input stays small. *)
Ltac2 idx (ns : nats) (k : int) : constr :=
  if Int.lt k 16 then nat_lit ns k else app constr:(N.to_nat) [n_lit k].

Ltac2 adj_args (ty : constr) (xs : constr list) : constr list :=
  lazy_match! ty with adj ?t ?k ?l => t :: k :: l :: xs end.

(** The heads the reifier reads. *)
Ltac2 Type rh := {
  h_identity : constr; h_compose : constr; h_at : constr; h_share : constr; h_sref : constr;
  h_cform_id : constr; h_cform : constr; h_adj_raw : constr;
  h_OEnd : constr; h_OEndT : constr; h_OPosF : constr; h_OPosB : constr; h_ONamF : constr; h_ONamB : constr;
  h_OShort : constr; h_OShortT : constr; h_STail : constr;
  h_IEmpty : constr; h_IPosF : constr; h_IPosB : constr; h_IRenF : constr; h_IRenB : constr; h_ISubF : constr; h_ISubB : constr;
  h_ISubFA : constr; h_ISubBA : constr;
  h_SEmpty : constr; h_SLiftF : constr; h_SLiftB : constr; h_SSubF : constr; h_SSubB : constr; h_SRenF : constr;
  h_SRenB : constr; h_SSubFA : constr; h_SSubBA : constr; h_SLookF : constr; h_SLookB : constr;
  h_methods : (constr * int) list; h_insts : (constr * constr) list;
  h_bvar : constr; h_bvar0 : constr; h_mkvar : constr; h_fvar : constr; h_lvar : constr;
  h_O : constr; h_S : constr;
  r_NId : constr; r_NAtom : constr; r_NCompose : constr; r_NOuter : constr; r_NInner : constr;
  r_NVarE : constr; r_NBindE : constr; r_NShiftE : constr; r_NLookE : constr;
  r_LNone : constr; r_N0 : constr; r_NoneN : constr; r_SomeN : constr }.

Ltac2 mk_rh () : rh := {
  h_identity := constr:(@identity); h_compose := constr:(@compose); h_at := constr:(@at_scope);
  h_share := constr:(@Indexed.share); h_sref := constr:(@sref); h_cform_id := constr:(@cform_id); h_cform := constr:(@cform);
  h_adj_raw := constr:(@adj_raw);
  h_OEnd := constr:(@OEnd); h_OEndT := constr:(@OEndT); h_OPosF := constr:(@OPosF); h_OPosB := constr:(@OPosB);
  h_ONamF := constr:(@ONamF); h_ONamB := constr:(@ONamB); h_OShort := constr:(@OShort); h_OShortT := constr:(@OShortT);
  h_STail := constr:(@STail);
  h_IEmpty := constr:(@IEmpty); h_IPosF := constr:(@IPosF); h_IPosB := constr:(@IPosB); h_IRenF := constr:(@IRenF);
  h_IRenB := constr:(@IRenB); h_ISubF := constr:(@ISubF); h_ISubB := constr:(@ISubB);
  h_ISubFA := constr:(@ISubFA); h_ISubBA := constr:(@ISubBA);
  h_SEmpty := constr:(@SEmpty); h_SLiftF := constr:(@SLiftF); h_SLiftB := constr:(@SLiftB); h_SSubF := constr:(@SSubF);
  h_SSubB := constr:(@SSubB); h_SRenF := constr:(@SRenF); h_SRenB := constr:(@SRenB); h_SSubFA := constr:(@SSubFA);
  h_SSubBA := constr:(@SSubBA); h_SLookF := constr:(@SLookF); h_SLookB := constr:(@SLookB);
  (* each method, with the number of its class's parameters before the instance *)
  h_methods := [(constr:(@cnil), 1); (constr:(@cent), 2); (constr:(@cbnd), 2); (constr:(@csub), 3);
                (constr:(@csubb), 3); (constr:(@cren), 3); (constr:(@crenb), 3); (constr:(@csuba), 4);
                (constr:(@csubba), 4)];
  (* each instance, with the constructor it is *)
  h_insts := [(constr:(@cnil_full), constr:(@IEmpty)); (constr:(@cnil_short), constr:(@SEmpty));
              (constr:(@cent_full), constr:(@IPosF)); (constr:(@cent_short), constr:(@SLiftF));
              (constr:(@cbnd_full), constr:(@IPosB)); (constr:(@cbnd_short), constr:(@SLiftB));
              (constr:(@csub_full), constr:(@ISubF)); (constr:(@csub_short), constr:(@SSubF));
              (constr:(@csubb_full), constr:(@ISubB)); (constr:(@csubb_short), constr:(@SSubB));
              (constr:(@cren_full), constr:(@IRenF)); (constr:(@cren_short), constr:(@SRenF));
              (constr:(@crenb_full), constr:(@IRenB)); (constr:(@crenb_short), constr:(@SRenB));
              (constr:(@csuba_full), constr:(@ISubFA)); (constr:(@csuba_short), constr:(@SSubFA));
              (constr:(@csubba_full), constr:(@ISubBA)); (constr:(@csubba_short), constr:(@SSubBA))];
  h_bvar := constr:(@bvar); h_bvar0 := constr:(@bvar0); h_mkvar := constr:(@Indexed.mk_var); h_fvar := constr:(@fvar); h_lvar := constr:(@lvar);
  h_O := constr:(O); h_S := constr:(S);
  r_NId := constr:(NId); r_NAtom := constr:(NAtom); r_NCompose := constr:(NCompose); r_NOuter := constr:(NOuter);
  r_NInner := constr:(NInner); r_NVarE := constr:(NVarE); r_NBindE := constr:(NBindE); r_NShiftE := constr:(NShiftE);
  r_NLookE := constr:(NLookE);
  r_LNone := constr:(LNone); r_N0 := constr:(N0); r_NoneN := constr:(@None N); r_SomeN := constr:(@Some N) }.

(** A bound variable [bvar K (S^n j) H] with [j] an index atom and
    [K = S^a B]: the atom, [B], [a - n] and [H].  Steps change the index
    and the scope of a bound variable together, so [H] proves any
    [bvar K' (S^n' j) _] with [K' = S^a' B] and [a' - n' = a - n]: both
    [Nat.ltb]s reduce to the same one. *)
Ltac2 Type bprf := { bp_atom : int; bp_base : constr; bp_diff : int; bp_prf : constr }.

(** The index atoms, and the proofs of the bound variables over them. *)
Ltac2 Type itbl := { itab : tbl; mutable ibnd : bprf list }.

(** The same, once read. *)
Ltac2 Type ixs := { ix_terms : constr array; ix_bnd : bprf list }.

Ltac2 Type st := { labs : tbl; terms : tbl; atoms : tbl; inds : itbl; ns : nats; lets : ident FSet.t;
                   heads : rh; mutable sdefs : (int, constr) FMap.t;
                   (* for a definition not proved by conversion: its proof,
                      given the label table, the term list and the atom
                      list of the environment *)
                   mutable sproofs : (int, constr -> constr -> constr -> constr -> constr) FMap.t }.

Ltac2 new_st () : st :=
  { labs := new_tbl (); terms := new_tbl (); atoms := new_tbl (); inds := { itab := new_tbl (); ibnd := [] }; ns := new_nats ();
    lets := List.fold_left (fun acc (id, b, _) => match b with Some _ => FSet.add id acc | None => acc end)
              (FSet.empty FSet.Tags.ident_tag) (Control.hyps ());
    heads := mk_rh ();
    sdefs := FMap.empty FSet.Tags.int_tag; sproofs := FMap.empty FSet.Tags.int_tag }.

(** For an adjustment [reify_adj] does not know: an expression for it, or
    none (it is an atom).  [PMap] reads [pmap h a] with it. *)

(** An atom [x : adj T N M] mapped, [pmap h x] ([T U h N M x]), shown
    otherwise: the form, and a proof that it is [pmap h x].  A renaming
    mapped by any [h] is [to_adj x] ([pmap_noterm]). *)
Ltac2 pmap_atom (tT : constr) (tU : constr) (h : constr) (n : constr) (m : constr) (x : constr) : (constr * constr) option :=
  if Constr.equal tT constr:(noterm) then
    let neU := app constr:(@noterm_elim) [tU] in
    if Constr.equal h neU then None else
    Some (app constr:(@pmap) [tT; tU; neU; n; m; x], app constr:(@pmap_noterm) [tU; h; n; m; x])
  else None.

Ltac2 reify_lab (s : st) (x : constr) : constr :=
  if is_string_lit x then app constr:(LCon) [x]
  else let n := n_lit (tbl_add (s.(lets)) (s.(labs)) x) in app constr:(LAtom) [n].

(** The head and arguments of [c], under casts. *)
(** Literals: a [string], [ascii], [positive], [N], [bool] or [nat]
    constructor, applied or not.  No node or adjustment is inside one, so
    traversals of the goal skip them (labels are most of a goal). *)
Ltac2 lit_inds () : inductive list :=
  List.map (fun c => match Constr.Unsafe.kind c with Constr.Unsafe.Ind i _ => i | _ => Control.throw Not_found end)
    [constr:(String.string); constr:(Ascii.ascii); constr:(positive); constr:(N); constr:(bool); constr:(nat)].

Ltac2 is_lit (li : inductive list) (c : constr) : bool :=
  let h := match Constr.Unsafe.kind c with Constr.Unsafe.App h _ => h | _ => c end in
  match Constr.Unsafe.kind h with
  | Constr.Unsafe.Constructor k _ => let i := Constructor.inductive k in List.exist (Ind.equal i) li
  | _ => false
  end.

Ltac2 rec split_app (c : constr) : constr * constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => (f, args)
  | Constr.Unsafe.Cast c' _ _ => split_app c'
  | _ => (c, Array.make 0 c)
  end.

Ltac2 rec assoc_c (k : constr) (l : (constr * 'a) list) : 'a option :=
  match l with
  | [] => None
  | (k', v) :: l' => if Constr.equal k k' then Some v else assoc_c k l'
  end.

(** A node of a context form, with an entry written with a class method
    read as the constructor its instance is (or, unfolded, names). *)
Ltac2 view (h : rh) (c : constr) : constr * constr array :=
  let (f, args) := split_app c in
  match assoc_c f (h.(h_methods)) with
  | Some np =>
      let (fi, iargs) := split_app (Array.get args np) in
      let n := Array.length args in
      let rest := Array.sub args (Int.add np 1) (Int.sub n (Int.add np 1)) in
      match assoc_c fi (h.(h_insts)) with
      | Some ctor => (ctor, Array.append iargs rest)
      | None =>
          (* the instance unfolded to its constructor (by unification) *)
          if List.exist (fun (_, ctor) => Constr.equal ctor fi) (h.(h_insts))
          then (fi, Array.append iargs rest) else Control.zero Not_found
      end
  | None => (f, args)
  end.

Ltac2 is_h (f : constr) (g : constr) : bool := Constr.equal f g.

Ltac2 n_of_nat_lit (s : st) (i : constr) : constr :=
  if is_nat_lit i then n_lit (int_of_nat i) else Control.zero Not_found.

(** The index of a named variable: [S] applied [n] times to [O], or to
    anything else, an index atom [j] (the same term, the same atom):
    [(None, n)] or [(Some j, n)]. *)
Ltac2 peel_s (c : constr) : constr * int :=
  let rec go c n :=
    let (f, a) := split_app c in
    if Constr.equal f constr:(S) then (if Int.equal (Array.length a) 1 then go (Array.get a 0) (Int.add n 1) else (c, n))
    else (c, n) in
  go c 0.

(** [(atom, n)]: [None] for a numeral. *)
Ltac2 idx_parts (s : st) (i : constr) : int option * int :=
  let (j, n) := peel_s i in
  if Constr.equal j (s.(heads).(h_O)) then (None, n)
  else (Some (tbl_add (s.(lets)) (s.(inds).(itab)) j), n).

Ltac2 idx_expr (s : st) (p : int option * int) : constr * constr :=
  let h := s.(heads) in
  match p with
  | (None, n) => (h.(r_NoneN), n_lit n)
  | (Some k, n) => (app (h.(r_SomeN)) [n_lit k], n_lit n)
  end.

Ltac2 reify_idx (s : st) (i : constr) : constr * constr := idx_expr s (idx_parts s i).

(** The bound variable [· ^ i] in scope [k], with proof [p]: an index
    atom in [i] records [p]. *)
Ltac2 reify_bvar (s : st) (k : constr) (i : constr) (p : constr) : constr :=
  let h := s.(heads) in
  let ip := idx_parts s i in
  (match ip with
   | (Some j, n) =>
       let (b, a) := peel_s k in
       let it := s.(inds) in
       it.(ibnd) := { bp_atom := j; bp_base := b; bp_diff := Int.sub a n; bp_prf := p } :: it.(ibnd)
   | (None, _) => ()
   end);
  let (o, n) := idx_expr s ip in
  app (h.(r_NVarE)) [h.(r_LNone); o; n].

(** A variable as written: [x ^ i] or [· ^ i].  Only a named variable
    has an index atom. *)
Ltac2 reify_var (s : st) (w : constr) : constr :=
  let h := s.(heads) in
  let (f, a) := split_app w in
  if is_h f (h.(h_fvar)) then
    let (o, i) := reify_idx s (Array.get a 2) in
    app (h.(r_NVarE)) [reify_lab s (Array.get a 1); o; i]
  else if is_h f (h.(h_lvar)) then app (h.(r_NVarE)) [reify_lab s (Array.get a 1); h.(r_NoneN); h.(r_N0)]
  else if is_h f (h.(h_bvar)) then reify_bvar s (Array.get a 0) (Array.get a 1) (Array.get a 2)
  else if is_h f (h.(h_mkvar)) then
    let (g, b) := split_app (Array.get a 1) in
    if Int.equal (Array.length b) 2 then
      let (oh, oa) := split_app (Array.get b 0) in
      if Int.equal (Array.length oa) 2 then
        let (o, i) := reify_idx s (Array.get b 1) in
        app (h.(r_NVarE)) [reify_lab s (Array.get oa 1); o; i]
      else reify_bvar s (Array.get a 0) (Array.get b 1) (Array.get a 2)
    else Control.zero Not_found
  else if is_h f (h.(h_bvar0)) then app (h.(r_NVarE)) [h.(r_LNone); h.(r_NoneN); h.(r_N0)]
  else Control.zero Not_found.

(** A variable past a new [y], [rn_var ⟦ \ y as _ ⟧ w], as the passes
    on contexts, telescopes and usage vectors read and write it.  The
    weakening at scope [m], as written ([wk_written], taken from the
    statement of [RenamingBase.rn_var_weaken_raw]) and as [names] leaves
    it, its class methods unfolded ([wk_ren], from that of
    [RenamingBase.subst_wk_tv]; it prints the same); the variable, with
    the latter ([wk_var]); and one with either taken apart ([wk_view]:
    [m], [y], [w]). *)
Ltac2 strip_prods (c : constr) (k : int) : constr :=
  let rec strip c k := if Int.equal k 0 then c else
                       match Constr.Unsafe.kind c with Constr.Unsafe.Prod _ b => strip b (Int.sub k 1) | _ => c end in
  strip c k.

Ltac2 wk_written (m : constr) (y : constr) : constr :=
  let (_, ea) := split_app (strip_prods (Constr.type constr:(@rn_var_weaken_raw)) 3) in
  (* [var_raw] is a projection *)
  let r := match Constr.Unsafe.kind (Array.get ea 1) with
           | Constr.Unsafe.Proj _ _ c => c
           | _ => Control.throw Not_found
           end in
  let (_, va) := split_app r in
  Constr.Unsafe.substnl [constr:(I); y; m] 0 (Array.get va 2).

Ltac2 wk_ren (m : constr) (y : constr) : constr :=
  let (_, ea) := split_app (strip_prods (Constr.type constr:(@subst_wk_tv)) 6) in
  let (_, ta) := split_app (Array.get ea 2) in
  let (_, va) := split_app (Array.get ta 1) in
  Constr.Unsafe.substnl [constr:(I); y; m; constr:(I); constr:(I); constr:(I)] 0 (Array.get va 2).

Ltac2 wk_var (m : constr) (y : constr) (w : constr) : constr := app constr:(@rn_var) [m; m; wk_ren m y; w].

Ltac2 wk_view (v : constr) : (constr * constr * constr) option :=
  let (f, a) := split_app v in
  if (if Constr.equal f constr:(@rn_var) then Int.equal (Array.length a) 4 else false) then
    let r := Array.get a 2 in
    let (g, ga) := split_app r in
    if (if Constr.equal g constr:(@cform_id) then Int.equal (Array.length ga) 7 else false) then
      let (o, oa) := split_app (Array.get ga 6) in
      if (if Constr.equal o constr:(@ONamF) then Int.equal (Array.length oa) 12 else false) then
        let (m, y) := (Array.get a 0, Array.get oa 10) in
        if (if Constr.equal r (wk_ren m y) then true else Constr.equal r (wk_written m y))
        then Some (m, y, Array.get a 3) else None
      else None
    else None
  else None.

(** An index [o + j] as a [nat]: the numeral [j], or [S] applied [j]
    times to the index atom [o]; whether it is the latter. *)
Ltac2 idx_term (inds : ixs) (ns : nats) (o : constr) (j : constr) : constr * int option :=
  let i := int_of_n j in
  let (_, a) := split_app o in
  if Int.equal (Array.length a) 2 then
    let rec go c n := if Int.equal n 0 then c else app constr:(S) [go c (Int.sub n 1)] in
    let k := int_of_n (Array.get a 1) in
    (go (Array.get (inds.(ix_terms)) k) i, Some k)
  else (nat_lit ns i, None).

(** The bound variable [· ^ (k + n)] in scope [m], [k] an index atom, as
    [bvar m _ p] with a proof [p] recorded for [k], if one fits. *)
Ltac2 bnd_sym (inds : ixs) (kbvar : constr) (m : constr) (jn : constr) (k : int) (n : int) : constr :=
  let (b, a) := peel_s m in
  let d := Int.sub a n in
  match List.find_opt (fun p => if Int.equal (p.(bp_atom)) k then
                                  if Int.equal (p.(bp_diff)) d then Constr.equal (p.(bp_base)) b else false
                                else false) (inds.(ix_bnd)) with
  | Some p => app kbvar [m; jn; p.(bp_prf)]
  | None =>
      (* Only when no base is written alike: the bases up to head
         reduction (a definition of [S], say), which the kernel's check
         of the proof does as well.  Scope terms only, never the goal. *)
      let rec whd_peel c a :=
        let (b, a') := peel_s c in
        let b' := Std.eval_hnf b in
        if Constr.equal b b' then (b, Int.add a a') else whd_peel b' (Int.add a a') in
      let wp c := Control.once (fun () => Control.plus (fun () => Some (whd_peel c 0)) (fun _ => None)) in
      match wp m with
      | Some (b, a) =>
          let d := Int.sub a n in
          match List.find_opt (fun p =>
                  if Int.equal (p.(bp_atom)) k then
                    match wp (p.(bp_base)) with
                    | Some (pb, pa) => if Int.equal (Int.add (p.(bp_diff)) pa) d then Constr.equal pb b else false
                    | None => false
                    end
                  else false) (inds.(ix_bnd)) with
          | Some p => app kbvar [m; jn; p.(bp_prf)]
          | None => Control.zero Not_found
          end
      | None => Control.zero Not_found
      end
  end.

(** The raw terms of a family [t]: [{K & t K}], as the indexed layer
    writes it. *)
Ltac2 raw_ty (t : constr) : constr := '({K & $t K}).

(** A term [u : t k], as the raw term [existT _ k u]. *)
Ltac2 raw_term (t : constr) (k : constr) (u : constr) : constr :=
  let (_, a) := split_app (raw_ty t) in app constr:(@existT) [Array.get a 0; Array.get a 1; k; u].

(** The scope and the term of a raw term. *)
Ltac2 term_parts (c : constr) : constr * constr := let (_, a) := split_app c in (Array.get a 2, Array.get a 3).

Ltac2 reify_term (s : st) (t : constr) (k : constr) (u : constr) : constr :=
  n_lit (tbl_add (s.(lets)) (s.(terms)) (raw_term t k u)).

(** [eq_refl : x = x]. *)
Ltac2 refl (ty : constr) (x : constr) : constr := app constr:(@eq_refl) [ty; x].

(** A list written out. *)
Ltac2 rec list_of (ty : constr) (l : constr list) : constr :=
  let c := constr:(@cons) in
  let n := Constr.Unsafe.make (Constr.Unsafe.App constr:(@nil) [| ty |]) in
  List.fold_right (fun x acc => Constr.Unsafe.make (Constr.Unsafe.App c [| ty; x; acc |])) l n.

(** Set to [true] to have [names] print the time each of its phases
    takes. *)
Ltac2 mutable names_timing : bool := false.
Ltac2 phase (s : string) (f : unit -> 'a) : 'a := if names_timing then Control.time (Some s) f else f ().

(** [adj_raw a], [a : adj t n m], as an expression. *)
Ltac2 rec reify_adj (s : st) (t : constr) (n : constr) (m : constr) (a : constr) : constr :=
  let h := s.(heads) in
  let atom () :=
    let r := app (h.(h_adj_raw)) [t; n; m; a] in
    app (h.(r_NAtom)) [n_lit (tbl_add (s.(lets)) (s.(atoms)) r)] in
  let (f, args) := split_app a in
  if is_h f (h.(h_identity)) then h.(r_NId)
  else if is_h f (h.(h_compose)) then
    let (nn, mm, kk) := (Array.get args 1, Array.get args 2, Array.get args 3) in
    let ex := reify_adj s t mm kk (Array.get args 4) in
    let ey := reify_adj s t nn mm (Array.get args 5) in
    app (h.(r_NCompose)) [ex; ey]
  else if is_h f (h.(h_at)) then reify_adj s t constr:(O) constr:(O) (Array.get args 2)
  else if is_h f (h.(h_sref)) then app (h.(r_NAtom)) [Array.get args 4]
  else if is_h f (h.(h_share)) then
    (* the definition, as a new atom standing for it, and the body with a
       marked use of it for the bound variable *)
    let (kk, ll, aa, fb) := (Array.get args 3, Array.get args 4, Array.get args 5, Array.get args 6) in
    let d := reify_adj s t kk ll aa in
    let k := tbl_push (s.(atoms)) (app (h.(h_adj_raw)) [t; kk; ll; aa]) in
    s.(sdefs) := FMap.add k d (s.(sdefs));
    let marker := app (h.(h_sref)) [t; kk; ll; aa; n_lit k] in
    match Constr.Unsafe.kind fb with
    | Constr.Unsafe.Lambda _ b => reify_adj s t n m (Constr.Unsafe.substnl [marker] 0 b)
    | _ => atom ()
    end
  else if is_h f (h.(h_cform_id)) then
    attempt (fun () => reify_octx s t (Array.get args 6) (h.(r_NId))) (fun _ => atom ())
  else if is_h f (h.(h_cform)) then
    attempt (fun () =>
      match Constr.Unsafe.kind (Array.get args 7) with
      | Constr.Unsafe.Lambda _ o =>
          let x := reify_adj s t (Array.get args 2) (Array.get args 3) (Array.get args 8) in
          reify_octx s t o x
      | _ => Control.zero Not_found
      end) (fun _ => atom ())
  else match reify_pmap s t n m a with Some e => e | None => atom () end

(** [octx_den o]: the outputs, outermost first, then what is inside them. *)
with reify_octx (s : st) (t : constr) (o : constr) (x0 : constr) : constr :=
  let h := s.(heads) in
  (* the outputs: (label, positional), and the node after them *)
  let rec outs o acc :=
    let (f, a) := split_app o in
    if is_h f (h.(h_OPosF)) then outs (Array.get a 10) ((reify_lab s (Array.get a 11), true) :: acc)
    else if is_h f (h.(h_OPosB)) then outs (Array.get a 10) ((h.(r_LNone), true) :: acc)
    else if is_h f (h.(h_ONamF)) then
      match Constr.Unsafe.kind (Array.get a 11) with
      | Constr.Unsafe.Lambda _ b => outs b ((reify_lab s (Array.get a 10), false) :: acc)
      | _ => Control.zero Not_found
      end
    else if is_h f (h.(h_ONamB)) then
      match Constr.Unsafe.kind (Array.get a 10) with
      | Constr.Unsafe.Lambda _ b => outs b ((h.(r_LNone), false) :: acc)
      | _ => Control.zero Not_found
      end
    else (List.rev acc, f, a) in
  let (os, f, a) := outs o [] in
  (* the variable each output gives the inputs: [octx_probe], shifted past
     the outputs inside it *)
  let rec probes os :=
    match os with
    | [] => []
    | (y, _) :: os' =>
        let v := List.fold_left (fun v (y', _) => app (h.(r_NShiftE)) [y'; v])
                   (app (h.(r_NVarE)) [y; h.(r_NoneN); h.(r_N0)]) os' in
        v :: probes os'
    end in
  let ps := probes os in
  let env := List.rev ps in
  let pos := List.rev (List.map snd (List.filter (fun ((_, p), _) => p) (List.combine os ps))) in
  let slots := List.rev (List.map snd (List.filter (fun ((_, p), _) => Bool.neg p) (List.combine os ps))) in
  let wrap x := List.fold_left (fun x (y, _) => app (h.(r_NOuter)) [y; x]) x os in
  let x := wrap x0 in
  if is_h f (h.(h_OEnd)) then reify_ictx s t (Array.get a 6) env pos slots x
  else if is_h f (h.(h_OEndT)) then reify_ictx s t (Array.get a 7) env pos slots x
  else if is_h f (h.(h_OShort)) then reify_sctx s t (Array.get a 6) x
  else if is_h f (h.(h_OShortT)) then
    let (fc, c) := split_app (Array.get a 6) in
    if is_h fc (h.(h_STail)) then
      let sig := reify_adj s t (Array.get c 3) (Array.get c 4) (Array.get c 6) in
      reify_sctx s t (Array.get c 5) sig
    else Control.zero Not_found
  else Control.zero Not_found

(** [ictx_den i]: each entry put on [x], the outermost first.  A term
    [x := u] is in the output scope, with the identity payload. *)
with reify_ictx (s : st) (t : constr) (i : constr) (env : constr list) (pos : constr list) (slots : constr list)
    (x : constr) : constr :=
  let h := s.(heads) in
  (* a slot: bound by its output ([x as a]), or written by number,
     counting the outputs from the innermost *)
  let slot c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Rel r => List.nth slots (Int.sub r 1)
    | Constr.Unsafe.App f a =>
        if Constr.equal f constr:(@mk_slot) then
          let n := int_of_nat (Array.get a 1) in
          if Int.lt n (List.length env) then List.nth env n else Control.zero Not_found
        else Control.zero Not_found
    | _ => Control.zero Not_found
    end in
  let posn p := List.nth pos (int_of_nat p) in
  let (f, a) := view h i in
  let inner c e := reify_ictx s t c env pos slots e in
  let m := Array.get a 2 in
  let bind k u p := app (h.(r_NBindE)) [reify_term s t k u; p] in
  if is_h f (h.(h_IEmpty)) then x
  else if is_h f (h.(h_IPosF)) then inner (Array.get a 6) (app (h.(r_NInner)) [reify_lab s (Array.get a 7); posn (Array.get a 5); x])
  else if is_h f (h.(h_IPosB)) then inner (Array.get a 6) (app (h.(r_NInner)) [h.(r_LNone); posn (Array.get a 5); x])
  else if is_h f (h.(h_IRenF)) then inner (Array.get a 6) (app (h.(r_NInner)) [reify_lab s (Array.get a 7); slot (Array.get a 8); x])
  else if is_h f (h.(h_IRenB)) then inner (Array.get a 6) (app (h.(r_NInner)) [h.(r_LNone); slot (Array.get a 7); x])
  else if is_h f (h.(h_ISubF)) then
    inner (Array.get a 6) (app (h.(r_NInner)) [reify_lab s (Array.get a 7); bind m (Array.get a 8) (h.(r_NId)); x])
  else if is_h f (h.(h_ISubB)) then
    inner (Array.get a 6) (app (h.(r_NInner)) [h.(r_LNone); bind m (Array.get a 7) (h.(r_NId)); x])
  else if is_h f (h.(h_ISubFA)) then
    let k := Array.get a 8 in
    inner (Array.get a 6)
      (app (h.(r_NInner)) [reify_lab s (Array.get a 7); bind k (Array.get a 9) (reify_adj s t k m (Array.get a 10)); x])
  else if is_h f (h.(h_ISubBA)) then
    let k := Array.get a 7 in
    inner (Array.get a 6) (app (h.(r_NInner)) [h.(r_LNone); bind k (Array.get a 8) (reify_adj s t k m (Array.get a 9)); x])
  else Control.zero Not_found

(** [sctx_den s]: each entry put on [x], the outermost first.  A term
    [x := u] is in its entry's scope, with the identity payload. *)
with reify_sctx (s : st) (t : constr) (c : constr) (x : constr) : constr :=
  let h := s.(heads) in
  let (f, a) := view h c in
  let ent y tg := app (h.(r_NInner)) [y; tg; x] in
  let mb := Array.get a 2 in
  let bind k u p := app (h.(r_NBindE)) [reify_term s t k u; p] in
  if is_h f (h.(h_SEmpty)) then x
  else if is_h f (h.(h_SLiftF)) then
    let y := reify_lab s (Array.get a 6) in
    reify_sctx s t (Array.get a 5) (app (h.(r_NInner)) [y; app (h.(r_NVarE)) [y; h.(r_NoneN); h.(r_N0)]; app (h.(r_NOuter)) [y; x]])
  else if is_h f (h.(h_SLiftB)) then
    let y := h.(r_LNone) in
    reify_sctx s t (Array.get a 5) (app (h.(r_NInner)) [y; app (h.(r_NVarE)) [y; h.(r_NoneN); h.(r_N0)]; app (h.(r_NOuter)) [y; x]])
  else if is_h f (h.(h_SSubF)) then
    reify_sctx s t (Array.get a 5) (ent (reify_lab s (Array.get a 6)) (bind mb (Array.get a 7) (h.(r_NId))))
  else if is_h f (h.(h_SSubB)) then
    reify_sctx s t (Array.get a 5) (ent (h.(r_LNone)) (bind mb (Array.get a 6) (h.(r_NId))))
  else if is_h f (h.(h_SRenF)) then
    reify_sctx s t (Array.get a 5) (ent (reify_lab s (Array.get a 6)) (reify_var s (Array.get a 7)))
  else if is_h f (h.(h_SRenB)) then
    reify_sctx s t (Array.get a 5) (ent (h.(r_LNone)) (reify_var s (Array.get a 6)))
  else if is_h f (h.(h_SSubFA)) then
    let k := Array.get a 7 in
    reify_sctx s t (Array.get a 5)
      (ent (reify_lab s (Array.get a 6)) (bind k (Array.get a 8) (reify_adj s t k mb (Array.get a 9))))
  else if is_h f (h.(h_SSubBA)) then
    let k := Array.get a 6 in
    reify_sctx s t (Array.get a 5) (ent (h.(r_LNone)) (bind k (Array.get a 7) (reify_adj s t k mb (Array.get a 8))))
  else if is_h f (h.(h_SLookF)) then
    reify_sctx s t (Array.get a 6) (ent (reify_lab s (Array.get a 7)) (reify_look s t a (Array.get a 8) (Array.get a 9)))
  else if is_h f (h.(h_SLookB)) then
    reify_sctx s t (Array.get a 6) (ent (h.(r_LNone)) (reify_look s t a (Array.get a 7) (Array.get a 8)))
  else Control.zero Not_found


(** [pmap h a]: [a] reified on its own, its terms and atoms mapped at
    the end of the node's tables, the node's equation [g_pmap_def]. *)
with reify_pmap (s : st) (t : constr) (n : constr) (m : constr) (a : constr) : constr option :=
  let (f, args) := split_app a in
  if (if Constr.equal f constr:(@pmap) then Int.equal (Array.length args) 6 else false) then
    let (tT, tU, h, a0) := (Array.get args 0, Array.get args 1, Array.get args 2, Array.get args 5) in
    (* [h <$> (g <$> a0)]: [(fun k u => h k (g k u)) <$> a0] ([pmap_pmap]) *)
    let beta2 f k u :=
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda _ b1 =>
          match Constr.Unsafe.kind b1 with
          | Constr.Unsafe.Lambda _ b2 => Constr.Unsafe.substnl [u; k] 0 b2
          | _ => app f [k; u]
          end
      | _ => app f [k; u]
      end in
    let rec fuse tT h a0 eqs steps :=
      let (f0, ar0) := split_app a0 in
      if (if Constr.equal f0 constr:(@pmap) then Int.equal (Array.length ar0) 6 else false) then
        let (tT', g, a00) := (Array.get ar0 0, Array.get ar0 2, Array.get ar0 5) in
        let (ik, iu) := (Fresh.in_goal @k, Fresh.in_goal @u) in
        let h' := lam_in ik constr:(nat) (fun k => lam_in iu (app tT' [k]) (fun u => beta2 h k (beta2 g k u))) in
        let e := constr:(@pmap_pmap $tT' $tT $tU $h $g $n $m $a00) in
        fuse tT' h' a00 (e :: eqs) ((tT', tT, h, g) :: steps)
      else (tT, h, a0, eqs, List.rev steps) in
    let (tT0, h0) := (tT, h) in
    let (tT, h, a0, eqs, steps) := fuse tT h a0 [] [] in
    (* the original, the fused: equal *)
    let chain := match List.rev eqs with
                 | [] => None
                 | e1 :: rest => Some (List.fold_left (fun acc e2 => constr:(eq_trans $acc $e2)) e1 rest) end in
    (* an atom [x] of [a0], mapped as written ([x <&> g₁ <&> … <&> h]), and
       that it is mapped by the fused map *)
    let nested_of n' m' x :=
      let rec inner sts := match sts with
                           | [] => x
                           | (ti, to, _, g) :: sts => app constr:(@pmap) [ti; to; g; n'; m'; inner sts]
                           end in
      app constr:(@pmap) [tT0; tU; h0; n'; m'; inner steps] in
    let nested_eq n' m' x :=
      let rec go sts := match sts with
                        | [] => []
                        | (ti, to, hh, g) :: sts =>
                            let rec inner sts := match sts with
                                                 | [] => x
                                                 | (ti', to', _, g') :: sts => app constr:(@pmap) [ti'; to'; g'; n'; m'; inner sts]
                                                 end in
                            app constr:(@pmap_pmap) [ti; to; tU; hh; g; n'; m'; inner sts] :: go sts
                        end in
      match go steps with
      | [] => None
      | e1 :: rest => Some (List.fold_left (fun acc e2 => constr:(eq_trans $acc $e2)) e1 rest)
      end in
    attempt (fun () =>
      (* [a0] on its own, with the node's labels *)
      let s' := { labs := s.(labs); terms := new_tbl (); atoms := new_tbl (); inds := s.(inds);
                  ns := s.(ns); lets := s.(lets); heads := s.(heads);
                  sdefs := FMap.empty FSet.Tags.int_tag; sproofs := FMap.empty FSet.Tags.int_tag } in
      let e := reify_adj s' tT n m a0 in
      (match FMap.bindings (s'.(sdefs)) with [] => () | _ => Control.zero Not_found end);
      let la := List.rev ((s'.(terms)).(items)) in
      let aa := List.rev ((s'.(atoms)).(items)) in
      (* mapped, at the end of the node's tables *)
      let ot := (s.(terms)).(size) in
      (* [h k u], beta-reduced when [h] is a function written out *)
      let happ k u :=
        match Constr.Unsafe.kind h with
        | Constr.Unsafe.Lambda _ b1 =>
            match Constr.Unsafe.kind b1 with
            | Constr.Unsafe.Lambda _ b2 => Constr.Unsafe.substnl [u; k] 0 b2
            | _ => app h [k; u]
            end
        | _ => app h [k; u]
        end in
      List.iter (fun x => let (k, u) := term_parts x in
                          let _ := tbl_push (s.(terms)) (raw_term tU k (happ k u)) in ()) la;
      let oa := (s.(atoms)).(size) in
      let ha := { contents := [] } in
      List.iter (fun y => let (_, ya) := split_app y in
                          let (n', m', x) := (Array.get ya 1, Array.get ya 2, Array.get ya 3) in
                          let (shown, pf) :=
                            match pmap_atom tT tU h n' m' x with
                            | Some (sh, q) =>
                                (sh, Some (app constr:(@f_equal)
                                             [app constr:(@adj) [tU; n'; m']; app constr:(@radj) [raw_ty tU];
                                              app constr:(@adj_raw) [tU; n'; m']; sh;
                                              app constr:(@pmap) [tT; tU; h; n'; m'; x]; q]))
                            | None =>
                            match nested_eq n' m' x with
                            | Some q =>
                                let nx := nested_of n' m' x in
                                (nx, Some (app constr:(@f_equal)
                                             [app constr:(@adj) [tU; n'; m']; app constr:(@radj) [raw_ty tU];
                                              app constr:(@adj_raw) [tU; n'; m']; nx;
                                              app constr:(@pmap) [tT; tU; h; n'; m'; x]; q]))
                            | None => (app constr:(@pmap) [tT; tU; h; n'; m'; x], None)
                            end
                            end in
                          let ra := app constr:(@adj_raw) [tU; n'; m'; shown] in
                          ha.(contents) := (ra, app constr:(@rmap) [raw_ty tT; raw_ty tU; app constr:(@pmapf) [tT; tU; h];
                                                                          app constr:(@adj_raw) [tT; n'; m'; x]], pf) :: ha.(contents);
                          (* an atom already in the table stands for its
                             first entry (the same term, by conversion) *)
                          let prev := find_idx (Constr.equal ra) (List.rev ((s.(atoms)).(items))) 0 in
                          let j := tbl_push (s.(atoms)) ra in
                          match prev with
                          | Some i => s.(sdefs) := FMap.add j (app constr:(NAtom) [n_lit i]) (s.(sdefs))
                          | None => ()
                          end) aa;
      let pRU := app constr:(@radj) [raw_ty tU] in
      let ha_pf := List.fold_left (fun acc (l, r, pf) =>
                     let (accp, xs, ys) := acc in
                     let p := match pf with Some p => p | None => refl pRU l end in
                     (app constr:(@cons_eq) [pRU; l; r; xs; ys; p; accp],
                      app constr:(@cons) [pRU; l; xs], app constr:(@cons) [pRU; r; ys]))
                   (refl (app constr:(@list) [pRU]) (app constr:(@nil) [pRU]),
                    app constr:(@nil) [pRU], app constr:(@nil) [pRU]) (ha.(contents)) in
      let (ha_pf, _, _) := ha_pf in
      let k := tbl_push (s.(atoms)) (app constr:(@adj_raw) [tU; n; m; a]) in
      let (otc, oac) := (n_lit ot, n_lit oa) in
      s.(sdefs) := FMap.add k (app constr:(@ashift) [otc; oac; e]) (s.(sdefs));
      let pT := raw_ty tT in
      let pU := raw_ty tU in
      let lac := list_of pT la in
      let aac := list_of (app constr:(@radj) [pT]) aa in
      let wrap p := match chain with
                    | None => p
                    | Some ch => constr:(eq_trans (f_equal (@adj_raw $tU $n $m) $ch) $p) end in
      s.(sproofs) := FMap.add k (fun lt it te ael => wrap (
          app constr:(@g_pmap_def)
            [tT; tU; h; n; m; a0; lt; it; lac; aac; te; ael; otc; oac; e;
             refl (app constr:(@list) [pU]) (app constr:(@map) [pT; pU; app constr:(@pmapf) [tT; tU; h]; lac]);
             ha_pf;
             refl constr:(bool) constr:(true);
             refl (app constr:(@radj) [pT]) (app constr:(@adj_raw) [tT; n; m; a0])])) (s.(sproofs));
      Some (app constr:(NAtom) [n_lit k])) (fun _ => None)
  else None

(** [rapply_target r w]: [w] a plain variable, [r : adj t K Mb]. *)
with reify_look (s : st) (t : constr) (a : constr array) (w : constr) (r : constr) : constr :=
  let h := s.(heads) in
  let (vf, va) := split_app (reify_var s w) in
  if is_h vf (h.(r_NVarE)) then
    app (h.(r_NLookE)) [Array.get va 0; Array.get va 1; Array.get va 2; reify_adj s t (Array.get a 5) (Array.get a 2) r]
  else Control.zero Not_found.

(** The label order facts in the context, and their proofs, in order. *)
Ltac2 collect_facts (s : st) : (constr * constr * ident) list :=
  List.rev
    (List.fold_left
       (fun acc (id, _, ty) =>
          lazy_match! ty with
          | label_lt ?x ?y => let ex := reify_lab s x in let ey := reify_lab s y in (ex, ey, id) :: acc
          | _ => acc
          end)
       [] (Control.hyps ())).

Ltac2 rec of_list (l : constr) : constr list :=
  lazy_match! l with
  | nil => []
  | cons ?x ?r => x :: of_list r
  end.

Ltac2 adj_idx (ty : constr) : constr * constr :=
  lazy_match! ty with adj _ ?a ?b => (a, b) end.

Ltac2 lab_env (labs : constr array) (h : constr) : constr :=
  lazy_match! h with
  | LCon ?s => s
  | LAtom ?n => Array.get labs (int_of_n n)
  end.

Ltac2 is_lnone (h : constr) : bool := lazy_match! h with LNone => true | _ => false end.

Ltac2 refine_c (c : unit -> constr) : unit := Control.refine c; Control.shelve_unifiable ().

Ltac2 fresh (base : ident) : ident := Fresh.in_goal base.

(** ** Rendering

    A shown normal form, shared definitions and expressions, is built as
    a term directly:
    - a run of entries as a short form over its tail, lifts first:
      [x := u], [x := u⟨| r ⟩], [x as w], [x as w⟨| r ⟩];
    - [x ↦ g₀] over a pop of [g] as [⟦ x | Γ \ g | Γ[σ] ⟧] (a lift when
      [x = g]);
    - pops alone as outputs [⟦ \ y as _ ⟧];
    - composition as [⨾], atoms as written, shared definitions as the
      variables [share] binds.

    The scope indices the constructors take are found first: each is a
    variable plus an offset, and the variables are unified, with the
    atoms' types and the type of the whole fixing their values, as a
    [nat] term with [S]s on it.  The terms are then built: a builder
    takes where the shared definitions are bound (the de Bruijn index of
    each, at the builder's root) and how many binders it is under. *)

Ltac2 Type rec ix := { iid : int; mutable up : (ix * int) option; mutable cst : (constr * int) option; mutable lo : int }.

Ltac2 rec ix_find (x : ix) : ix * int :=
  match x.(up) with
  | None => (x, 0)
  | Some p =>
      let (p, k) := p in
      let (r, k2) := ix_find p in
      let o := Int.add k k2 in
      x.(up) := Some (r, o); (r, o)
  end.

Ltac2 scope_err () := Control.zero (Tactic_failure (Some (Message.of_string "names: no scopes for the rendering"))).

(** The value of [a] is that of [b] plus [k]. *)
Ltac2 ix_eq (a : ix) (b : ix) (k : int) : unit :=
  let (ra, oa) := ix_find a in
  let (rb, ob) := ix_find b in
  let d := Int.sub (Int.add ob k) oa in
  if Int.equal (ra.(iid)) (rb.(iid)) then (if Int.equal d 0 then () else scope_err ())
  else
    (ra.(up) := Some (rb, d);
     let l := Int.add (ra.(lo)) d in
     (if Int.lt l (rb.(lo)) then rb.(lo) := l else ());
     match ra.(cst) with
     | Some c =>
         let (bs, v) := c in
         match rb.(cst) with
         | None => rb.(cst) := Some (bs, Int.sub v d)
         | Some c' => let (bs', v') := c' in
                      if Bool.and (Constr.equal bs bs') (Bool.neg (Int.equal v' (Int.sub v d))) then scope_err () else ()
         end
     | None => ()
     end).

(** The constructors, looked up once. *)
Ltac2 Type kc := {
  kO : constr; kS : constr; kN0 : constr; kAId : constr; kAAtom : constr; kACompose : constr; kAOuter : constr; kAInner : constr;
  kTVarE : constr; kTBindE : constr; kTLookE : constr; kLNone : constr; kLCon : constr;
  kidentity : constr; kcompose : constr; kcform : constr; kcform_id : constr; kshare : constr; kadj : constr;
  kONamF : constr; kONamB : constr; kOEnd : constr; kOEndT : constr; kOPosF : constr; kOPosB : constr;
  kOShort : constr; kOShortT : constr; kIEmpty : constr; kIPosF : constr; kIPosB : constr; kSTail : constr;
  kSEmpty : constr; kSLiftF : constr; kSLiftB : constr; kSSubF : constr; kSSubB : constr; kSRenF : constr;
  kSRenB : constr; kSSubFA : constr; kSSubBA : constr; kSLookF : constr; kSLookB : constr;
  kbvar : constr; kfvar : constr; kstt : constr; kslot : constr; ktname : constr; kSome : constr; kNone : constr;
  kNoneN : constr }.

Ltac2 mk_kc () : kc := {
  kO := constr:(O); kS := constr:(S); kN0 := constr:(N0); kAId := constr:(NId); kAAtom := constr:(NAtom); kACompose := constr:(NCompose);
  kAOuter := constr:(NOuter); kAInner := constr:(NInner); kTVarE := constr:(NVarE); kTBindE := constr:(NBindE);
  kTLookE := constr:(NLookE); kLNone := constr:(LNone); kLCon := constr:(LCon);
  kidentity := constr:(@identity); kcompose := constr:(@compose); kcform := constr:(@cform); kcform_id := constr:(@cform_id);
  kshare := constr:(@Indexed.share); kadj := constr:(@adj);
  kONamF := constr:(@ONamF); kONamB := constr:(@ONamB); kOEnd := constr:(@OEnd); kOEndT := constr:(@OEndT);
  kOPosF := constr:(@OPosF); kOPosB := constr:(@OPosB); kOShort := constr:(@OShort); kOShortT := constr:(@OShortT);
  kIEmpty := constr:(@IEmpty); kIPosF := constr:(@IPosF); kIPosB := constr:(@IPosB); kSTail := constr:(@STail);
  kSEmpty := constr:(@SEmpty); kSLiftF := constr:(@SLiftF); kSLiftB := constr:(@SLiftB); kSSubF := constr:(@SSubF);
  kSSubB := constr:(@SSubB); kSRenF := constr:(@SRenF); kSRenB := constr:(@SRenB); kSSubFA := constr:(@SSubFA);
  kSSubBA := constr:(@SSubBA); kSLookF := constr:(@SLookF); kSLookB := constr:(@SLookB);
  kbvar := constr:(@bvar); kfvar := constr:(@fvar); kstt := constr:(stt); kslot := constr:(slot); ktname := constr:(tname);
  kSome := constr:(@Some tname); kNone := constr:(@None tname); kNoneN := constr:(@None N) }.

(** The same, rendering data ([MatShow.madj]) instead: the constructors
    the data mirrors, and those it shares, are the data's. *)
Ltac2 mk_kc_data () : kc :=
  let k := mk_kc () in
  { k with kcompose := constr:(@MCompose); kcform := constr:(@MCform);
    kSEmpty := constr:(@MSEmpty); kSLiftF := constr:(@MSLiftF); kSLiftB := constr:(@MSLiftB); kSSubF := constr:(@MSSubF);
    kSSubB := constr:(@MSSubB); kSRenF := constr:(@MSRenF); kSRenB := constr:(@MSRenB); kSSubFA := constr:(@MSSubFA);
    kSSubBA := constr:(@MSSubBA); kSLookF := constr:(@MSLookF); kSLookB := constr:(@MSLookB) }.

(** The universe constraints the constructors' applications to [t]
    need, which building terms directly does not add. *)
Ltac2 univs (t : constr) : unit :=
  let p := raw_ty t in
  let _ := '(@identity $t) in let _ := '(@compose $t) in let _ := '(@cform $t) in let _ := '(@cform_id $t) in
  let _ := '(@Indexed.share $t) in let _ := '(@adj $t) in let _ := '(@ONamF $t) in let _ := '(@ONamB $t) in
  let _ := '(@OEnd $t) in let _ := '(@OEndT $t) in let _ := '(@OPosF $t) in let _ := '(@OPosB $t) in
  let _ := '(@OShort $t) in let _ := '(@OShortT $t) in let _ := '(@IEmpty $t) in let _ := '(@IPosF $t) in
  let _ := '(@IPosB $t) in let _ := '(@STail $t) in let _ := '(@SEmpty $t) in let _ := '(@SLiftF $t) in
  let _ := '(@SLiftB $t) in let _ := '(@SSubF $t) in let _ := '(@SSubB $t) in let _ := '(@SRenF $t) in
  let _ := '(@SRenB $t) in let _ := '(@SSubFA $t) in let _ := '(@SSubBA $t) in let _ := '(@SLookF $t) in
  let _ := '(@SLookB $t) in let _ := '(@share_intro_p $t) in let _ := '(@adj_raw $t) in
  let _ := '(@Adjustment.radj $p) in let _ := '(@adj_eq $t) in let _ := '(@apply_var_bind $t) in
  let _ := '(@CRoot $t) in let _ := '(@CShare $t) in let _ := '(@chain_intro $t) in
  let _ := '(@hshowDB_sound $p) in let _ := '(@hlookB_term $p) in let _ := '(@hlookB_var $p) in let _ := '(@hlookB_look $p) in
  let _ := '(@aedenB $p) in let _ := '(@braun $p) in let _ := '(@BN $p) in let _ := '(@BE $p) in
  let _ := '(@F2_one (radj $p)) in let _ := '(@F2_app (radj $p)) in let _ := '(@F_one (radj $p)) in let _ := '(@F_app (radj $p)) in
  ().

(** The same for what the conversion and the rewrites apply to [t]. *)
Ltac2 univs_node (t : constr) : unit :=
  univs t;
  let _ := '(@csubst $t) in let _ := '(@FOne $t) in let _ := '(@FCons $t) in let _ := '(@fch_apply $t) in
  let _ := '(@fch_comp $t) in let _ := '(@fch_fuse $t) in let _ := '(@csubst_rel $t) in let _ := '(@node_id $t) in
  let _ := '(@node_look $t) in let _ := '(@node_var $t) in let _ := '(@node_term $t) in let _ := '(@nf_nil $t) in
  let _ := '(@nf_cons $t) in let _ := '(@vf_nil $t) in let _ := '(@vf_cons $t) in let _ := '(@nfactP $t) in
  let _ := '(@vfactP $t) in let _ := '(@def_rel $t) in let _ := '(@mat_rel_a $t) in let _ := '(@MAtom $t) in
  let _ := '(@apply_var_rename $t) in
  let _ := '(@fsubst $t) in let _ := '(@fsubst_rel $t) in let _ := '(@fnode_id $t) in
  let _ := '(@ffch_apply $t) in let _ := '(@ffch_fuse $t) in
  ().

(** A builder: given the index of each shared definition at its root and
    the binders it is under, a term. *)
Ltac2 Type rnd := {
  rk : kc; rt : constr; rns : nats; mutable rctr : int; rlabs : constr array; rinds : ixs;
  mutable rterm : int -> (int -> int) -> int -> constr; mutable rscope : int -> constr;
  mutable ratoms : (constr * (ix * int) * (ix * int)) array; rnb : int;
  rpos : (int, int) FMap.t; mutable rshty : ((ix * int) * (ix * int)) array; rdat : bool }.

(** In the data mode, an adjustment left as it is. *)
Ltac2 as_is (r : rnd) (n : constr) (m : constr) (c : constr) : constr :=
  if r.(rdat) then app constr:(@MAtom) [r.(rt); n; m; c] else c.

Ltac2 new_ix (r : rnd) : ix * int :=
  let i := r.(rctr) in
  r.(rctr) := Int.add i 1;
  ({ iid := i; up := None; cst := None; lo := 0 }, 0).

Ltac2 rec nat_parse (k : kc) (c : constr) : constr * int :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      if Constr.equal f (k.(kS)) then let (b, n) := nat_parse k (Array.get args 0) in (b, Int.add n 1) else (c, 0)
  | _ => (c, 0)
  end.

Ltac2 const_ix (r : rnd) (c : constr) : ix * int :=
  let (x, _) := new_ix r in x.(cst) := Some (nat_parse (r.(rk)) c); (x, 0).

Ltac2 ie_eq (a : ix * int) (b : ix * int) : unit :=
  let (x, ka) := a in let (y, kb) := b in ix_eq x y (Int.sub kb ka).

Ltac2 ie_add (a : ix * int) (k : int) : ix * int := let (x, o) := a in (x, Int.add o k).

Ltac2 rec add_s (r : rnd) (b : constr) (n : int) : constr :=
  let k := r.(rk) in
  if Constr.equal b (k.(kO)) then (if Int.lt n 0 then scope_err () else nat_lit (r.(rns)) n)
  else if Int.equal n 0 then b
  else if Int.lt n 0 then
    match Constr.Unsafe.kind b with
    | Constr.Unsafe.App f args => if Constr.equal f (k.(kS)) then add_s r (Array.get args 0) (Int.add n 1) else scope_err ()
    | _ => scope_err ()
    end
  else app (k.(kS)) [add_s r b (Int.sub n 1)].

(** The value of an index, once all are unified; one no type fixes is
    made as small as it can be. *)
Ltac2 ie_nat (r : rnd) (a : ix * int) : constr :=
  let (x, n) := a in
  let (rx, o) := ix_find x in
  match rx.(cst) with
  | Some c => let (b, v) := c in add_s r b (Int.add v (Int.add o n))
  | None => add_s r (r.(rk).(kO)) (Int.sub (Int.add o n) (rx.(lo)))
  end.

Ltac2 hd_args (c : constr) : constr * constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => (f, args)
  | _ => (c, Array.make 0 c)
  end.

Ltac2 rel (i : int) : constr := Constr.Unsafe.make (Constr.Unsafe.Rel i).

Ltac2 lam (id : ident) (ty : constr) (b : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Some id) Constr.Binder.Relevant ty) b).

Ltac2 is_lnone' (r : rnd) (h : constr) : bool := Constr.equal h (r.(rk).(kLNone)).

Ltac2 rlab (r : rnd) (h : constr) : constr :=
  let (f, a) := hd_args h in
  if Constr.equal f (r.(rk).(kLCon)) then Array.get a 0 else Array.get (r.(rlabs)) (int_of_n (Array.get a 0)).

(** The variable [g ^ (o + j)] in scope [m]. *)
Ltac2 rvar (r : rnd) (g : constr) (o : constr) (j : constr) (m : constr) : constr :=
  let k := r.(rk) in
  match idx_term (r.(rinds)) (r.(rns)) o j with
  | (jn, None) => if is_lnone' r g then app (k.(kbvar)) [m; jn; k.(kstt)] else app (k.(kfvar)) [m; rlab r g; jn]
  | (jn, Some a) =>
      if is_lnone' r g then bnd_sym (r.(rinds)) (k.(kbvar)) m jn a (int_of_n j)
      else app (k.(kfvar)) [m; rlab r g; jn]
  end.

(** [x ↦ g₀] over a pop of [g], [x] not [g]: [(x, g, b)], [b] under the pop. *)
Ltac2 is_ren (r : rnd) (a : constr array) : (constr * constr * constr) option :=
  let k := r.(rk) in
  let x := Array.get a 0 in
  let (th, ta) := hd_args (Array.get a 1) in
  let (bh, ba) := hd_args (Array.get a 2) in
  if Constr.equal th (k.(kTVarE)) then
    if Constr.equal bh (k.(kAOuter)) then
      let g := Array.get ta 0 in
      if Bool.and (Constr.equal (Array.get ta 1) (k.(kNoneN))) (Constr.equal (Array.get ta 2) (k.(kN0))) then
        if Constr.equal g (Array.get ba 0) then
          if Constr.equal x g then None else Some (x, g, Array.get ba 1)
        else None
      else None
    else None
  else None.

(** The entries of a short form, outermost first ([None] for a lift),
    and its tail. *)
Ltac2 rec collect_short (r : rnd) (e : constr) (lifts : bool) (acc : (constr * constr option) list) :=
  let k := r.(rk) in
  let (h, a) := hd_args e in
  if Constr.equal h (k.(kAInner)) then
    let x := Array.get a 0 in
    let t := Array.get a 1 in
    let b := Array.get a 2 in
    let (th, ta) := hd_args t in
    let (bh, ba) := hd_args b in
    let pop :=
      if Constr.equal th (k.(kTVarE)) then
        if Constr.equal bh (k.(kAOuter)) then
          if Bool.and (Constr.equal (Array.get ta 1) (k.(kNoneN))) (Constr.equal (Array.get ta 2) (k.(kN0)))
          then Constr.equal (Array.get ta 0) (Array.get ba 0) else false
        else false
      else false in
    if pop then
      if Bool.and lifts (Constr.equal x (Array.get ta 0)) then collect_short r (Array.get ba 1) true ((x, None) :: acc)
      else (acc, e)
    else collect_short r b false ((x, Some t) :: acc)
  else (acc, e).

Ltac2 rec render_a (r : rnd) (e : constr) : (ix * int) * (ix * int) * ((int -> int) -> int -> constr) :=
  let k := r.(rk) in
  let t := r.(rt) in
  let (h, a) := hd_args e in
  if Constr.equal h (k.(kAId)) then
    let n := new_ix r in (n, n, (fun _ _ => as_is r (ie_nat r n) (ie_nat r n) (app (k.(kidentity)) [t; ie_nat r n])))
  else if Constr.equal h (k.(kAAtom)) then
    let i := int_of_n (Array.get a 0) in
    if Int.lt i (r.(rnb)) then
      let (s, an, am) := Array.get (r.(ratoms)) i in (an, am, (fun _ _ => as_is r (ie_nat r an) (ie_nat r am) s))
    else
      let p := match FMap.find_opt i (r.(rpos)) with Some p => p | None => Control.zero Not_found end in
      let (sn, sm) := Array.get (r.(rshty)) p in
      (sn, sm, (fun sb d => as_is r (ie_nat r sn) (ie_nat r sm) (rel (Int.add (sb p) d))))
  else if Constr.equal h (k.(kACompose)) then
    let (nx, mx, bx) := render_a r (Array.get a 0) in
    let (ny, my, byy) := render_a r (Array.get a 1) in
    ie_eq my nx;
    (ny, mx, (fun sb d => app (k.(kcompose)) [t; ie_nat r ny; ie_nat r nx; ie_nat r mx; bx sb d; byy sb d]))
  else if Constr.equal h (k.(kAOuter)) then render_outs r e
  else if Constr.equal h (k.(kAInner)) then
    match is_ren r a with
    | Some xgb => let (x, g, b) := xgb in render_ren r x g b
    | None => render_short r e
    end
  else Control.zero Not_found
with render_outs (r : rnd) (e : constr) :=
  let k := r.(rk) in
  let t := r.(rt) in
  let rec coll e acc :=
    let (h, a) := hd_args e in
    if Constr.equal h (k.(kAOuter)) then coll (Array.get a 1) (Array.get a 0 :: acc) else (acc, e) in
  let (ys, tl) := coll e [] in
  let kn := List.length ys in
  let nbd := List.length (List.filter (is_lnone' r) ys) in
  let kk := nat_lit (r.(rns)) kn in
  let z := k.(kO) in
  let sl := app (k.(kslot)) [kk] in
  (* the output names from level [lvl] on, [j] bound ones before *)
  let rec chain ys lvl j jb bt fin nNt nN nM :=
    match ys with
    | [] => fin
    | y :: ys' =>
        let isb := is_lnone' r y in
        let inner := chain ys' (Int.add lvl 1) (if isb then Int.add j 1 else j) jb bt fin nNt nN nM in
        let jc := ie_nat r (ie_add jb j) in
        let nc := nat_lit (r.(rns)) (Int.sub (Int.sub kn lvl) 1) in
        if isb then app (k.(kONamB)) [t; kk; nNt; nN; nM; z; z; jc; nc; bt lvl; lam @a sl inner]
        else app (k.(kONamF)) [t; kk; nNt; nN; nM; z; z; jc; nc; bt lvl; rlab r y; lam @a sl inner]
    end in
  let (th, _) := hd_args tl in
  if Constr.equal th (k.(kAId)) then
    let n := new_ix r in
    let m := ie_add n nbd in
    (n, m, (fun _ _ =>
       let nN := ie_nat r n in
       let nM := ie_nat r m in
       let fin := app (k.(kOEnd)) [t; kk; nN; nN; nM; z; app (k.(kIEmpty)) [t; kk; nM; nN]] in
       let o := chain ys 0 0 n (fun _ => k.(kNone)) fin nN nN nM in
       as_is r nN nM (app (k.(kcform_id)) [t; kk; nN; nN; nM; z; o])))
  else
    let (ns, ms, bs) := render_a r tl in
    let m := ie_add ms nbd in
    (ns, m, (fun sb d =>
       let nN := ie_nat r ns in
       let nMt := ie_nat r ms in
       let nM := ie_nat r m in
       let fin := app (k.(kOEndT)) [t; kk; nN; nN; nM; z; rel (Int.add kn 1); app (k.(kIEmpty)) [t; kk; nM; nN]] in
       let o := chain ys 0 0 ms (fun lvl => app (k.(kSome)) [rel (Int.add lvl 1)]) fin nN nN nM in
       app (k.(kcform)) [t; kk; nN; nMt; nN; nM; z; lam @G (k.(ktname)) o; bs sb d]))
with render_ren (r : rnd) (x : constr) (g : constr) (b : constr) :=
  let k := r.(rk) in
  let t := r.(rt) in
  let xb := is_lnone' r x in
  let gb := is_lnone' r g in
  let one := nat_lit (r.(rns)) 1 in
  let z := k.(kO) in
  let inp nM nNt nN :=
    let i0 := app (k.(kIEmpty)) [t; one; nM; nN] in
    if xb then app (k.(kIPosB)) [t; one; nM; nNt; nN; z; i0]
    else app (k.(kIPosF)) [t; one; nM; nNt; nN; z; i0; rlab r x] in
  let pos fin nNt nN nM j bo :=
    if gb then app (k.(kOPosB)) [t; one; nNt; nN; nM; one; z; j; z; bo; fin]
    else app (k.(kOPosF)) [t; one; nNt; nN; nM; one; z; j; z; bo; fin; rlab r g] in
  let (bh, _) := hd_args b in
  if Constr.equal bh (k.(kAId)) then
    let nt := new_ix r in
    let n := ie_add nt (if xb then 1 else 0) in
    let m := ie_add nt (if gb then 1 else 0) in
    (n, m, (fun _ _ =>
       let (nNt, nN, nM) := (ie_nat r nt, ie_nat r n, ie_nat r m) in
       let fin := app (k.(kOEnd)) [t; one; nNt; nN; nM; one; inp nM nNt nN] in
       as_is r nN nM (app (k.(kcform_id)) [t; one; nNt; nN; nM; one; pos fin nNt nN nM nNt (k.(kNone))])))
  else
    let (ns, ms, bs) := render_a r b in
    let n := ie_add ns (if xb then 1 else 0) in
    let m := ie_add ms (if gb then 1 else 0) in
    (n, m, (fun sb d =>
       let (nNt, nMt, nN, nM) := (ie_nat r ns, ie_nat r ms, ie_nat r n, ie_nat r m) in
       let fin := app (k.(kOEndT)) [t; one; nNt; nN; nM; one; rel 1; inp nM nNt nN] in
       let o := pos fin nNt nN nM nMt (app (k.(kSome)) [rel 1]) in
       app (k.(kcform)) [t; one; nNt; nMt; nN; nM; one; lam @G (k.(ktname)) o; bs sb d]))
with render_short (r : rnd) (e : constr) :=
  let k := r.(rk) in
  let t := r.(rt) in
  let z := k.(kO) in
  let (acc, tl) := collect_short r e true [] in
  let be := List.length (List.filter (fun (x, _) => is_lnone' r x) acc) in
  let bl := List.length (List.filter (fun (x, o) => Bool.and (is_lnone' r x) (match o with None => true | Some _ => false end)) acc) in
  let (th, _) := hd_args tl in
  let notail := Constr.equal th (k.(kAId)) in
  let (nb0, mb0, bs) :=
    if notail then let nt := new_ix r in (nt, nt, (fun _ _ => z)) else render_a r tl in
  let n := ie_add nb0 be in
  let m := ie_add mb0 bl in
  (* the entries from [l] on, [cb] bound ones and [cl] bound lifts before *)
  let rec ents l cb cl : (int -> int) -> int -> constr :=
    match l with
    | [] => (fun _ _ => app (k.(kSEmpty)) [t; ie_nat r n; ie_nat r m])
    | xo :: l' =>
        let (x, o) := xo in
        let xb := is_lnone' r x in
        let nbi := ie_add nb0 cb in
        let mbi := ie_add mb0 cl in
        let cb' := if xb then Int.add cb 1 else cb in
        let hd sb d := [t; ie_nat r nbi; ie_nat r mbi; ie_nat r n; ie_nat r m] in
        match o with
        | None =>
            let inner := ents l' cb' (if xb then Int.add cl 1 else cl) in
            (fun sb d =>
               let s := inner sb d in
               if xb then app (k.(kSLiftB)) (List.append (hd sb d) [s])
               else app (k.(kSLiftF)) (List.append (hd sb d) [s; rlab r x]))
        | Some tm =>
            let inner := ents l' cb' cl in
            let (th, ta) := hd_args tm in
            if Constr.equal th (k.(kTVarE)) then
              (fun sb d =>
                 let s := inner sb d in
                 let w := rvar r (Array.get ta 0) (Array.get ta 1) (Array.get ta 2) (ie_nat r mbi) in
                 if xb then app (k.(kSRenB)) (List.append (hd sb d) [s; w])
                 else app (k.(kSRenF)) (List.append (hd sb d) [s; rlab r x; w]))
            else if Constr.equal th (k.(kTBindE)) then
              let u := int_of_n (Array.get ta 0) in
              let ku := const_ix r (r.(rscope) u) in
              let rr := Array.get ta 1 in
              let (rh, _) := hd_args rr in
              if Constr.equal rh (k.(kAId)) then
                (* the identity payload: the term is in its entry's scope *)
                (ie_eq ku mbi;
                 (fun sb d =>
                    let s := inner sb d in
                    let uc := r.(rterm) u sb d in
                    if xb then app (k.(kSSubB)) (List.append (hd sb d) [s; uc])
                    else app (k.(kSSubF)) (List.append (hd sb d) [s; rlab r x; uc])))
              else
                let (nr, mr, br) := render_a r rr in
                ie_eq mr mbi; ie_eq nr ku;
                (fun sb d =>
                   let s := inner sb d in
                   let uc := r.(rterm) u sb d in
                   let kr := ie_nat r nr in
                   if xb then app (k.(kSSubBA)) (List.append (hd sb d) [s; kr; uc; br sb d])
                   else app (k.(kSSubFA)) (List.append (hd sb d) [s; rlab r x; kr; uc; br sb d]))
            else if Constr.equal th (k.(kTLookE)) then
              let (nr, mr, br) := render_a r (Array.get ta 3) in
              ie_eq mr mbi;
              (fun sb d =>
                 let s := inner sb d in
                 let kr := ie_nat r nr in
                 let w := rvar r (Array.get ta 0) (Array.get ta 1) (Array.get ta 2) kr in
                 let hk := List.append (hd sb d) [kr] in
                 if xb then app (k.(kSLookB)) (List.append hk [s; w; br sb d])
                 else app (k.(kSLookF)) (List.append hk [s; rlab r x; w; br sb d]))
            else Control.zero Not_found
        end
    end in
  let es := ents acc 0 0 in
  (n, m, (fun sb d =>
     let (nN, nM) := (ie_nat r n, ie_nat r m) in
     let s := es sb d in
     if notail then
       let nNt := ie_nat r nb0 in
       if r.(rdat) then app constr:(@MShort) [t; nNt; nN; nM; s]
       else app (k.(kcform_id)) [t; z; nNt; nN; nM; z; app (k.(kOShort)) [t; z; nNt; nN; nM; z; s]]
     else if r.(rdat) then app constr:(@MShortT) [t; nN; nM; ie_nat r nb0; ie_nat r mb0; s; bs sb d]
     else
       let c := app (k.(kSTail)) [t; nN; nM; ie_nat r nb0; ie_nat r mb0; s; bs sb d] in
       app (k.(kcform_id)) [t; z; z; nN; nM; z; app (k.(kOShortT)) [t; z; z; nN; nM; z; c]])).

(** A rendering: the shared definitions in the order they are bound,
    each with its type and its scope indices, under the binders of those
    before it; the suffixes of the whole ([share]s from the [i]th on, the
    last the root alone), each under the binders before it; the whole. *)
Ltac2 Type rendered := {
  rd_k : int; rd_tys : constr array; rd_kl : (constr * constr) array; rd_defs : constr array;
  rd_sufs : constr array; rd_term : constr; rd_chain : constr; rd_n : constr }.

(** [render_all t ns labs terms atoms nb shs roots term_of]: the shared
    definitions [shs] (atom numbers and expressions, in the order they are
    bound) and the expressions [roots] (with their scope indices), the
    last the root; [term_of] gives the terms, from the builders of the
    roots. *)
Ltac2 render_all (t : constr) (ns : nats) (labs : constr array) (inds : ixs) (atoms : constr array) (nb : int)
    (shs : (int * constr) list) (roots : (constr * constr option * constr) list)
    (scope_of : int -> constr)
    (term_of : ((int -> int) -> int -> constr) list -> int -> (int -> int) -> int -> constr) (dat : bool)
    : rendered * ((int -> int) -> int -> constr) list :=
  let k := if dat then mk_kc_data () else mk_kc () in
  univs t;
  let shn := List.length shs in
  let pos := List.fold_left (fun acc (i, j) => FMap.add j i acc) (FMap.empty FSet.Tags.int_tag)
               (List.combine (List.init shn (fun i => i)) (List.map (fun (j, _) => j) shs)) in
  let r := { rk := k; rt := t; rns := ns; rctr := 0; rlabs := labs; rinds := inds; rterm := (fun _ _ _ => k.(kO)); rscope := scope_of;
             ratoms := Array.of_list []; rnb := nb; rpos := pos; rshty := Array.of_list []; rdat := dat } in
  r.(ratoms) := Array.map (fun a =>
      let s := lazy_match! a with adj_raw ?s => s end in
      let (an, am) := adj_idx (Constr.type s) in
      (s, const_ix r an, const_ix r am)) atoms;
  let shty := Array.init shn (fun _ => let x := new_ix r in (x, new_ix r)) in
  r.(rshty) := shty;
  let dbs := List.map (fun (j, d) =>
      let (n, m, b) := render_a r d in
      let (sn, sm) := Array.get shty (Option.get (FMap.find_opt j pos)) in
      ie_eq n sn; ie_eq m sm; b) shs in
  let rbs := List.map (fun (e, rn, rm) =>
      let (n, m, b) := render_a r e in
      (match rn with Some rn => ie_eq n (const_ix r rn) | None => () end);
      ie_eq m (const_ix r rm); (n, b)) roots in
  let rm := let (_, _, rm) := List.last roots in rm in
  let rn := let (n, _) := List.last rbs in ie_nat r n in
  let rbs := List.map (fun (_, b) => b) rbs in
  r.(rterm) := term_of rbs;
  let kl := Array.map (fun (sn, sm) => (ie_nat r sn, ie_nat r sm)) shty in
  let tys := Array.map (fun (a, b) => app (k.(kadj)) [t; a; b]) kl in
  let defs := Array.of_list (List.mapi (fun i b => b (fun p => Int.sub i p) 0) dbs) in
  let sufs := Array.make (Int.add shn 1) (k.(kO)) in
  Array.set sufs shn ((List.last rbs) (fun p => Int.sub shn p) 0);
  let rec nest i :=
    if Int.lt i 0 then () else
    let (a, b) := Array.get kl i in
    Array.set sufs i (app (k.(kshare)) [t; rn; rm; a; b; Array.get defs i; lam @r (Array.get tys i) (Array.get sufs (Int.add i 1))]);
    nest (Int.sub i 1) in
  nest (Int.sub shn 1);
  let rec chain i :=
    if Int.equal i shn then app constr:(@CRoot) [t; rn; rm; Array.get sufs shn]
    else let (a, b) := Array.get kl i in
         app constr:(@CShare) [t; rn; rm; a; b; Array.get defs i; lam @r (Array.get tys i) (chain (Int.add i 1))] in
  ({ rd_k := shn; rd_tys := tys; rd_kl := kl; rd_defs := defs; rd_sufs := sufs; rd_term := Array.get sufs 0;
     rd_chain := chain 0; rd_n := rn }, rbs).

(** The terms [terms], given as raw terms, and their scopes. *)
Ltac2 given_terms (terms : constr array) : ((int -> int) -> int -> constr) list -> int -> (int -> int) -> int -> constr :=
  fun _ i _ _ => let (_, u) := term_parts (Array.get terms i) in u.

Ltac2 given_scopes (terms : constr array) : int -> constr := fun i => let (k, _) := term_parts (Array.get terms i) in k.

(** [render_term t ty labs terms atoms nb shd root]: the rendering of the
    shared definitions [shd] (the atoms from [nb] on) and [root], of type
    [ty]. *)
Ltac2 render_term (t : constr) (ty : constr) (ns : nats) (labs : constr array) (inds : ixs) (terms : constr array) (atoms : constr array) (nb : int)
    (shd : constr list) (root : constr) (dat : bool) : rendered :=
  let (n, m) := adj_idx ty in
  let shs := List.mapi (fun i d => (Int.add nb i, d)) shd in
  let (rd, _) := render_all t ns labs inds atoms nb shs [(root, Some n, m)] (given_scopes terms) (given_terms terms) dat in rd.

(** ** Rendered data to Gallina

    The data ([MatShow.madj]) a rendering in the data mode gives, as the
    Gallina term it means: as shown ([mden]), or materialised ([mmat],
    with [msub K M r u] the term [u] substituted by [r]).  Shared
    definitions and their binders are kept as they are. *)
Ltac2 Type dk := {
  dAtom : constr; dComp : constr; dShort : constr; dShortT : constr; dCform : constr;
  dEmpty : constr; dLiftF : constr; dLiftB : constr; dSubF : constr; dSubB : constr; dRenF : constr; dRenB : constr;
  dSubFA : constr; dSubBA : constr; dLookF : constr; dLookB : constr;
  gshare : constr; gCShare : constr; gCRoot : constr; gk : kc }.

Ltac2 mk_dk () : dk := {
  dAtom := constr:(@MAtom); dComp := constr:(@MCompose); dShort := constr:(@MShort); dShortT := constr:(@MShortT);
  dCform := constr:(@MCform); dEmpty := constr:(@MSEmpty); dLiftF := constr:(@MSLiftF); dLiftB := constr:(@MSLiftB);
  dSubF := constr:(@MSSubF); dSubB := constr:(@MSSubB); dRenF := constr:(@MSRenF); dRenB := constr:(@MSRenB);
  dSubFA := constr:(@MSSubFA); dSubBA := constr:(@MSSubBA); dLookF := constr:(@MSLookF); dLookB := constr:(@MSLookB);
  gshare := constr:(@Indexed.share); gCShare := constr:(@CShare); gCRoot := constr:(@CRoot); gk := mk_kc () }.

(** Whether a short form has a lift ([MatShow.mlift]). *)
Ltac2 rec dlift (d : dk) (s : constr) : bool :=
  let (f, a) := split_app s in
  if Constr.equal f (d.(dEmpty)) then false
  else if Constr.equal f (d.(dLiftF)) then true
  else if Constr.equal f (d.(dLiftB)) then true
  else if Constr.equal f (d.(dLookF)) then dlift d (Array.get a 6)
  else if Constr.equal f (d.(dLookB)) then dlift d (Array.get a 6)
  else dlift d (Array.get a 5).

Ltac2 rec dconv (d : dk) (msub : constr -> constr -> constr -> constr -> constr) (mat : bool) (c : constr) : constr :=
  let k := d.(gk) in
  let z := k.(kO) in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Lambda b (dconv d msub mat body))
  | Constr.Unsafe.App f a =>
      let g i := Array.get a i in
      if Constr.equal f (d.(dAtom)) then g 3
      else if Constr.equal f (d.(dComp)) then
        app (k.(kcompose)) [g 0; g 1; g 2; g 3; dconv d msub mat (g 4); dconv d msub false (g 5)]
      else if Constr.equal f (d.(dShort)) then
        (* T Nt N M s *)
        let m' := if mat then Bool.neg (dlift d (g 4)) else false in
        app (k.(kcform_id)) [g 0; z; g 1; g 2; g 3; z; app (k.(kOShort)) [g 0; z; g 1; g 2; g 3; z; sconv d msub m' (g 4)]]
      else if Constr.equal f (d.(dShortT)) then
        (* T N M Nb Mb s σ *)
        let m' := if mat then Bool.neg (dlift d (g 5)) else false in
        let cl := app (k.(kSTail)) [g 0; g 1; g 2; g 3; g 4; sconv d msub m' (g 5); dconv d msub m' (g 6)] in
        app (k.(kcform_id)) [g 0; z; z; g 1; g 2; z; app (k.(kOShortT)) [g 0; z; z; g 1; g 2; z; cl]]
      else if Constr.equal f (d.(dCform)) then
        app (k.(kcform)) [g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7; dconv d msub false (g 8)]
      else if Constr.equal f (d.(gshare)) then
        app f [g 0; g 1; g 2; g 3; g 4; dconv d msub mat (g 5); dconv d msub mat (g 6)]
      else if Constr.equal f (d.(gCShare)) then
        app f [g 0; g 1; g 2; g 3; g 4; dconv d msub mat (g 5); dconv d msub mat (g 6)]
      else if Constr.equal f (d.(gCRoot)) then app f [g 0; g 1; g 2; dconv d msub mat (g 3)]
      else c
  | _ => c
  end
with sconv (d : dk) (msub : constr -> constr -> constr -> constr -> constr) (m : bool) (s : constr) : constr :=
  let k := d.(gk) in
  let (f, a) := split_app s in
  let g i := Array.get a i in
  let rest i := Array.mapi (fun j x => if Int.equal j i then sconv d msub m x else x) a in
  let mk h i := Constr.Unsafe.make (Constr.Unsafe.App h (rest i)) in
  if Constr.equal f (d.(dEmpty)) then app (k.(kSEmpty)) (Array.to_list a)
  else if Constr.equal f (d.(dLiftF)) then mk (k.(kSLiftF)) 5
  else if Constr.equal f (d.(dLiftB)) then mk (k.(kSLiftB)) 5
  else if Constr.equal f (d.(dSubF)) then mk (k.(kSSubF)) 5
  else if Constr.equal f (d.(dSubB)) then mk (k.(kSSubB)) 5
  else if Constr.equal f (d.(dRenF)) then mk (k.(kSRenF)) 5
  else if Constr.equal f (d.(dRenB)) then mk (k.(kSRenB)) 5
  else if Constr.equal f (d.(dSubFA)) then
    (* T Nb Mb N M s x K u r *)
    if m then app (k.(kSSubF)) [g 0; g 1; g 2; g 3; g 4; sconv d msub m (g 5); g 6; msub (g 7) (g 2) (dconv d msub true (g 9)) (g 8)]
    else app (k.(kSSubFA)) [g 0; g 1; g 2; g 3; g 4; sconv d msub m (g 5); g 6; g 7; g 8; dconv d msub false (g 9)]
  else if Constr.equal f (d.(dSubBA)) then
    (* T Nb Mb N M s K u r *)
    if m then app (k.(kSSubB)) [g 0; g 1; g 2; g 3; g 4; sconv d msub m (g 5); msub (g 6) (g 2) (dconv d msub true (g 8)) (g 7)]
    else app (k.(kSSubBA)) [g 0; g 1; g 2; g 3; g 4; sconv d msub m (g 5); g 6; g 7; dconv d msub false (g 8)]
  else if Constr.equal f (d.(dLookF)) then
    (* T Nb Mb N M K s x w r *)
    app (k.(kSLookF)) [g 0; g 1; g 2; g 3; g 4; g 5; sconv d msub m (g 6); g 7; g 8; dconv d msub m (g 9)]
  else if Constr.equal f (d.(dLookB)) then
    app (k.(kSLookB)) [g 0; g 1; g 2; g 3; g 4; g 5; sconv d msub m (g 6); g 7; dconv d msub m (g 8)]
  else s.

(** ** Proofs about renderings

    For a rendering [b] with shared definitions, a proof of [P b] from
    one of [P] of its root, with each [share] as a variable [r] and a
    hypothesis that [r] is its definition, by [chain_intro]: the
    variables and hypotheses are bound alternately.  [inner rs hs root]
    is the proof for the root, given the variables (as [adj_raw r]) and
    the hypotheses, in the order they are bound. *)
Ltac2 share_proof (t : constr) (n : constr) (m : constr) (p : constr) (rd : rendered)
    (inner : constr list -> constr list -> constr -> constr) : constr :=
  let k := rd.(rd_k) in
  let raw := constr:(@adj_raw) in
  (* the [j]th variable from the inside is the [2j]th binder: the
     definitions and the root use only the variables bound before them *)
  let rels := List.init k (fun j => rel (Int.mul 2 (Int.add j 1))) in
  let eqc := constr:(@eq) in
  let rty := app constr:(@Adjustment.radj) [raw_ty t] in
  let rec lvl i :=
    if Int.equal i k then
      let root := Constr.Unsafe.substnl rels 0 (Array.get (rd.(rd_sufs)) k) in
      let rs := List.init k (fun j => let (a, b) := Array.get (rd.(rd_kl)) j in app raw [t; a; b; rel (Int.mul 2 (Int.sub k j))]) in
      let hs := List.init k (fun j => rel (Int.sub (Int.mul 2 (Int.sub k j)) 1)) in
      inner rs hs root
    else
      let (a, b) := Array.get (rd.(rd_kl)) i in
      let ty := Array.get (rd.(rd_tys)) i in
      let d := Constr.Unsafe.substnl rels 0 (Array.get (rd.(rd_defs)) i) in
      let hty := app eqc [rty; app raw [t; a; b; rel 1]; app raw [t; a; b; Constr.Unsafe.liftn 1 1 d]] in
      lam @r ty (lam @H hty (lvl (Int.add i 1))) in
  app constr:(@chain_intro) [t; n; m; p; rd.(rd_chain); lvl 0].

(** [Forall2 rel xs ys] from proofs [hs] of [rel x y]. *)
(** [let _ : ty := v in b]. *)
Ltac2 let_in (ty : constr) (v : constr) (b : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.LetIn (Constr.Binder.unsafe_make None Constr.Binder.Relevant ty) v b).

(** [Forall2 rl xs ys] from proofs [hs] of [rl x y], as a balanced tree of
    [F2_app]s, with [rl] bound once. *)
Ltac2 forall2_proof (aty : constr) (bty : constr) (rl : constr) (xs : constr list) (ys : constr list) (hs : constr list) : constr :=
  match xs with
  | [] => app constr:(@Forall2_nil) [aty; bty; rl]
  | _ =>
      let lift c := Constr.Unsafe.liftn 1 1 c in
      let xa := Array.of_list (List.map lift xs) in
      let ya := Array.of_list (List.map lift ys) in
      let ha := Array.of_list (List.map lift hs) in
      let r := rel 1 in
      let nil_a := app constr:(@nil) [aty] in
      let nil_b := app constr:(@nil) [bty] in
      let rec go i j :=
        if Int.equal (Int.sub j i) 1 then
          let (x, y) := (Array.get xa i, Array.get ya i) in
          (app constr:(@F2_one) [aty; bty; r; x; y; Array.get ha i],
           app constr:(@cons) [aty; x; nil_a], app constr:(@cons) [bty; y; nil_b])
        else
          let mid := Int.div (Int.add i j) 2 in
          let (p1, l1, m1) := go i mid in
          let (p2, l2, m2) := go mid j in
          (app constr:(@F2_app) [aty; bty; r; l1; l2; m1; m2; p1; p2],
           app constr:(@List.app) [aty; l1; l2], app constr:(@List.app) [bty; m1; m2]) in
      let (pf, _, _) := go 0 (Array.length xa) in
      let_in '($aty -> $bty -> Prop) rl pf
  end.

(** [Forall pr xs] from proofs [hs] of [pr x], the same way. *)
Ltac2 forall_proof (aty : constr) (pr : constr) (xs : constr list) (hs : constr list) : constr :=
  match xs with
  | [] => app constr:(@Forall_nil) [aty; pr]
  | _ =>
      let lift c := Constr.Unsafe.liftn 1 1 c in
      let xa := Array.of_list (List.map lift xs) in
      let ha := Array.of_list (List.map lift hs) in
      let r := rel 1 in
      let nil_a := app constr:(@nil) [aty] in
      let rec go i j :=
        if Int.equal (Int.sub j i) 1 then
          let x := Array.get xa i in
          (app constr:(@F_one) [aty; r; x; Array.get ha i], app constr:(@cons) [aty; x; nil_a])
        else
          let mid := Int.div (Int.add i j) 2 in
          let (p1, l1) := go i mid in
          let (p2, l2) := go mid j in
          (app constr:(@F_app) [aty; r; l1; l2; p1; p2], app constr:(@List.app) [aty; l1; l2]) in
      let (pf, _) := go 0 (Array.length xa) in
      let_in '($aty -> Prop) pr pf
  end.

(** ** Environments *)

(** [xs] as a Braun tree: [bof xs]. *)
Ltac2 rec btree (ty : constr) (xs : constr list) : constr :=
  match xs with
  | [] => app constr:(@BE) [ty]
  | x :: rest =>
      let rec halves l :=
        match l with
        | [] => ([], [])
        | y :: l' => let (a, b) := halves l' in (y :: b, a)
        end in
      let (od, ev) := halves rest in
      app constr:(@BN) [ty; x; btree ty od; btree ty ev]
  end.

(** What reification gives: the environments as lists and as trees, the
    facts [l] with a proof [hl] of [lfacts_okB lt l], and the
    environments' entries. *)
Ltac2 Type env := {
  e_le : constr; e_te : constr; e_ae : constr; e_l : constr; e_hl : constr;
  e_lt : constr; e_tt : constr; e_ie : constr; e_it : constr;
  e_labs : constr array; e_inds : ixs; e_terms : constr list; e_atoms : constr array; e_nt : int; e_nb : int; e_ns : nats;
  e_defs : constr; e_defl : constr option list;
  e_sproofs : (int, constr -> constr -> constr -> constr -> constr) FMap.t }.

Ltac2 finish (s : st) (t : constr) : env :=
  let ty := raw_ty t in
  let fs := collect_facts s in
  let labs := List.rev ((s.(labs)).(items)) in
  let terms := List.rev ((s.(terms)).(items)) in
  let atoms := List.rev ((s.(atoms)).(items)) in
  let inds := List.rev ((s.(inds).(itab)).(items)) in
  let le := list_of constr:(label) labs in
  let te := list_of ty terms in
  let ae := list_of constr:(radj $ty) atoms in
  let lt := btree constr:(label) labs in
  let defl := List.init ((s.(atoms)).(size)) (fun k => FMap.find_opt k (s.(sdefs))) in
  let defl_c := List.map (fun od => match od with
                                   | Some d => app constr:(@Some aexpN) [d]
                                   | None => constr:(@None aexpN)
                                   end) defl in
  let lty := constr:((lexp * lexp)%type) in
  let pair := constr:(@pair lexp lexp) in
  let cons := constr:(@cons) in
  let l := List.fold_right (fun (x, y, _) tl => app cons [lty; app pair [x; y]; tl]) fs (app constr:(@nil) [lty]) in
  let pr := '(fun pr : lexp * lexp => let '(x, y) := pr in olabel_lt (ldenB $lt x) (ldenB $lt y)) in
  let hl := forall_proof lty pr (List.map (fun (x, y, _) => app pair [x; y]) fs) (List.map (fun (_, _, id) => Control.hyp id) fs) in
  { e_le := le; e_te := te; e_ae := ae; e_l := l; e_hl := hl;
    e_lt := lt; e_tt := btree ty terms; e_ie := list_of constr:(nat) inds; e_it := btree constr:(nat) inds;
    e_labs := Array.of_list labs; e_inds := { ix_terms := Array.of_list inds; ix_bnd := s.(inds).(ibnd) }; e_terms := terms; e_atoms := Array.of_list atoms;
    e_nt := (s.(terms)).(size); e_nb := (s.(atoms)).(size); e_ns := s.(ns);
    e_defs := list_of constr:(option aexpN) defl_c; e_defl := defl; e_sproofs := s.(sproofs) }.

(** [eq_refl : lhs = rhs], checked by the VM (when the proof is checked). *)
Ltac2 vm_eq (ty : constr) (lhs : constr) (rhs : constr) : constr :=
  Constr.Unsafe.make
    (Constr.Unsafe.Cast (app constr:(@eq_refl) [ty; rhs]) Constr.Cast.vm (app constr:(@eq) [ty; lhs; rhs])).

(** ** Tactic steps *)

Ltac2 concl () : Std.clause := { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences }.

(** The goal as it is, for a look at it: [Control.goal] first puts it
    in normal form for the evars, a walk over the whole of it (about
    ten milliseconds for a goal of 10^5 nodes), where [change] at the
    pattern [?g] matches the goal itself at once.  Its evars are seen
    through by the functions that take it apart ([Constr.Unsafe.kind],
    [Constr.equal]). *)
Ltac2 goal_now () : constr :=
  let r := { contents := None } in
  let _ := Control.case (fun () =>
    Std.change (Some pat:(?g)) (fun b => r.(contents) := Some (Array.get b 0); Control.zero Not_found) (concl ())) in
  match r.(contents) with Some g => g | None => Control.goal () end.

Ltac2 assert_by (id : ident) (t : constr) (tac : unit -> unit) : unit :=
  Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier id))) t (Some tac)).

(** Rewriting with [pf : lhs = rhs] where [lhs] occurs as it is in the
    goal: its occurrences are found syntactically ([pattern]), never by
    unifying [lhs] with other terms, which can mean comparing two large
    adjustments by computing them. *)
Ltac2 nocast (c : constr) : constr :=
  match Constr.Unsafe.kind c with Constr.Unsafe.Cast c' _ _ => c' | _ => c end.

Ltac2 rewrite_with (pf : constr) : unit :=
  lazy_match! Constr.type pf with
  | @eq ?ty ?lhs ?rhs =>
      Std.pattern [(lhs, Std.AllOccurrences)] (concl ());
      lazy_match! goal with
      | [ |- ?p _ ] =>
          match Constr.Unsafe.kind p with
          | Constr.Unsafe.Lambda _ body =>
              let g := Constr.Unsafe.substnl [rhs] 0 body in
              (* the new goal as an evar, the old one closed with no check:
                 [refine] would type check the whole term *)
              let ev := nocast '(_ : $g) in
              let evid := match Constr.Unsafe.kind ev with
                          | Constr.Unsafe.Evar e _ => e
                          | _ => Control.zero Not_found
                          end in
              Std.exact_no_check (app constr:(@eq_ind_r) [ty; rhs; p; ev; lhs; pf]);
              Control.new_goal evid
          | _ => Control.zero Not_found
          end
      end
  end.

(** The body of the goal's local definition [id] (its casts at the head
    stripped); [None] when it has none, or no goal is focussed. *)
Ltac2 local_body (id : ident) : constr option :=
  let rec uncast c := match Constr.Unsafe.kind c with Constr.Unsafe.Cast x _ _ => uncast x | _ => c end in
  match Control.case Control.hyps with
  | Val (l, _) =>
      (match List.find_opt (fun (i, _, _) => Ident.equal i id) l with
       | Some (_, Some b, _) => Some (uncast b)
       | _ => None
       end)
  | Err _ => None
  end.

(** [c] a pair [@pair A B a b]: its arguments.  The constructor is
    compared, not instantiated: [Env.instantiate] gives a template
    polymorphic one fresh universes, merged into the goal's at each
    call. *)
Ltac2 is_dpair (c : constr) : constr array option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App h a =>
      (match Constr.Unsafe.kind h with
       | Constr.Unsafe.Constructor k _ =>
           if Int.equal (Array.length a) 4 then
             (match reference:(Datatypes.pair) with
              | Std.ConstructRef p => if Constructor.equal k p then Some a else None
              | _ => None
              end)
           else None
       | _ => None
       end)
  | _ => None
  end.

(** A constant's body: [c], the constant [k] alone, one delta step at
    its head.  Not [eval_unfold], which normalises the whole body
    (beta, iota) after unfolding: an instance's body holds the syntax's
    tuples, whose types are large. *)
Ltac2 const_body (k : constant) (c : constr) : constr :=
  Std.eval_lazy { Std.rStrength := Std.Head; Std.rBeta := false; Std.rMatch := false; Std.rFix := false;
                  Std.rCofix := false; Std.rZeta := false; Std.rDelta := false; Std.rConst := [Std.ConstRef k] } c.

(** A tuple named through the syntax the user defined ([sy_ks sysF],
    [sy_cs sysF], [sysF := Syn sig ks cs]): the tuple written there. *)
Ltac2 tuple_src (t : constr) : constr :=
  let (h, a) := split_app t in
  if Int.equal (Array.length a) 3 then
    let i := if Constr.equal h constr:(@SingleSyn.sy_ks) then 2 else if Constr.equal h constr:(@SingleSyn.sy_cs) then 3 else 0 in
    if Int.equal i 0 then t else
    let s := Array.get a 2 in
    let b := match Constr.Unsafe.kind s with
      | Constr.Unsafe.Constant k _ => const_body k s
      | Constr.Unsafe.Var id => (match local_body id with Some b => b | None => s end)
      | _ => s end in
    let (sh, sa) := split_app b in
    if (if Constr.equal sh constr:(@SingleSyn.Syn) then Int.equal (Array.length sa) 4 else false) then Array.get sa i else t
  else t.

(** The entries of a tuple [(a, b, c)], [((a, b), c)], after unfolding
    the constant or local definition it is: no entry (a function, a
    constructor) is a pair; a single entry is the tuple itself. *)
Ltac2 tuple_entries (t : constr) : constr list :=
  let t := tuple_src t in
  let is_pr v := match is_dpair v with Some _ => true | None => false end in
  let rec peel v acc :=
    match is_dpair v with
    | Some a => peel (Array.get a 2) (Array.get a 3 :: acc)
    | None => v :: acc
    end in
  if is_pr t then peel t [] else
  let u := match Constr.Unsafe.kind t with
    | Constr.Unsafe.Constant k _ => const_body k t
    | Constr.Unsafe.Var id => (match local_body id with Some b => b | None => t end)
    | _ => t end in
  if is_pr u then peel u [] else [t].

(** The user's function and family of a syntax: in [c] (small, its
    variables bound in it), [kget sig l gi ks] read off the tuple [ks]
    and [fnth sig gi] off the list [sig], as [cbn] leaves them.  A
    syntax's substitution written back is then what [cbn] leaves of it
    and what the user's notation prints, [kl gi K L (asub … kl … a F) t]. *)
Ltac2 rec user_funs (c : constr) : constr :=
  let unf x := match Constr.Unsafe.kind x with
    | Constr.Unsafe.Constant k _ => const_body k x
    | _ => x end in
  let nat_of x := attempt (fun () => Some (int_of_nat x)) (fun _ => None) in
  (* the [i]th element of a chain of [hd] (its element at [k], its
     tail last) *)
  let rec nth hd k v i :=
    let (h, a) := split_app v in
    if (if Constr.equal h hd then Int.equal (Array.length a) (Int.add k 2) else false) then
      (if Int.equal i 0 then Some (Array.get a k) else nth hd k (Array.get a (Int.add k 1)) (Int.sub i 1))
    else None in
  let (h, a) := split_app c in
  let na := Array.length a in
  let rest k := List.map user_funs (Array.to_list (Array.sub a k (Int.sub na k))) in
  let got :=
    if (if Constr.equal h constr:(@SingleLaws.kget) then Int.le 5 na else false) then
      match nat_of (Array.get a 3) with
      | Some i => (match List.nth_opt (tuple_entries (Array.get a 4)) i with
                   | Some f => Some (if Int.equal na 5 then f else app f (rest 5))
                   | None => None end)
      | None => None
      end
    else if (if Constr.equal h constr:(@Single.fnth) then Int.le 3 na else false) then
      match nat_of (Array.get a 2) with
      | Some i => (match nth constr:(@cons) 1 (unf (Array.get a 1)) i with
                   | Some f => Some (if Int.equal na 3 then f else app f (rest 3))
                   | None => None end)
      | None => None
      end
    else None in
  match got with
  | Some r => r
  | None => Constr.Unsafe.map user_funs c
  end.

(** How a sort's substitution is written back ([render]): for [lsub …]
    on terms of family [fam], its body under [N M a t] as the user
    declared it, when it has one ([SingleNames.sub_render]); [names]'s
    entry points take it. *)
Ltac2 Type render := constr -> constr -> constr option.

Ltac2 no_render : render := fun _ _ => None.

(** [sub]'s body under its four binders, [N M a t]: the constant
    unfolded, a syntax's ([lsub], [gfsub]) with the user's functions
    ([user_funs]), or as the user declared it ([render]), on terms
    of family [fam]. *)
Ltac2 sub_body (render : render) (fam : constr) (sub : constr) : constr option :=
  let (h, _) := split_app sub in
  match (if (if Constr.equal h constr:(@SingleNamesLaws.lsub) then true else Constr.equal h constr:(@SingleNamesLaws.gfsub)) then render fam sub else None) with
  | Some b => Some b
  | None =>
  match Constr.Unsafe.kind h with
  | Constr.Unsafe.Constant k _ =>
      let rec strip n c := if Int.equal n 0 then Some c else
        match Constr.Unsafe.kind c with Constr.Unsafe.Lambda _ b => strip (Int.sub n 1) b | _ => None end in
      let b := strip 4 (Std.eval_unfold [(Std.ConstRef k, Std.AllOccurrences)] sub) in
      if (if Constr.equal h constr:(@SingleNamesLaws.lsub) then true else Constr.equal h constr:(@SingleNamesLaws.gfsub))
      then (match b with Some b => Some (user_funs b) | None => None end)
      else b
  | _ => None
  end
  end.

(** A substitution node ([cs] is [@csubst]). *)
Ltac2 is_csubst_in (cs : constr) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if Constr.equal f cs then Int.equal (Array.length args) 8 else false
  | _ => false
  end.

(** A node of another family ([fs] is [@fsubst]). *)
Ltac2 is_fsubst_in (fs : constr) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if Constr.equal f fs then Int.equal (Array.length args) 11 else false
  | _ => false
  end.

Ltac2 is_fsubst (c : constr) : bool := is_fsubst_in constr:(@fsubst) c.

(** The heads of nodes, [@csubst] and [@fsubst]. *)
Ltac2 node_heads () : constr * constr := (constr:(@csubst), constr:(@fsubst)).

Ltac2 is_node_in (hs : constr * constr) (c : constr) : bool :=
  let (cs, fs) := hs in if is_csubst_in cs c then true else is_fsubst_in fs c.

(** A node's [N], [M], adjustment and term: their positions (a node of
    another family has 11 arguments, one of the syntax 8). *)
Ltac2 node_off (c : constr) : int :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ a => if Int.equal (Array.length a) 11 then 7 else 4
  | _ => 4
  end.

Ltac2 node_tm (c : constr) : constr := let (_, na) := split_app c in Array.get na (Int.add (node_off c) 3).

(** A node's type: its family at its [M]. *)
Ltac2 node_ty (c : constr) : constr :=
  let (_, na) := split_app c in
  let o := node_off c in
  app (Array.get na (if Int.equal o 7 then 4 else 0)) [Array.get na (Int.add o 1)].

(** A node with [N M a t] replaced. *)
Ltac2 node_with (c : constr) (n : constr) (m : constr) (a : constr) (t : constr) : constr :=
  let (f, na) := split_app c in
  let o := node_off c in
  let na := Array.copy na in
  Array.set na o n; Array.set na (Int.add o 1) m; Array.set na (Int.add o 2) a; Array.set na (Int.add o 3) t;
  app f (Array.to_list na).

(** [b] under its [m] leading [fun]s (and casts). *)
Ltac2 rec strip_lams (m : int) (b : constr) : int * constr :=
  match Constr.Unsafe.kind b with
  | Constr.Unsafe.Lambda _ b' => strip_lams (Int.add m 1) b'
  | Constr.Unsafe.Cast b' _ _ => strip_lams m b'
  | _ => (m, b)
  end.

(** A cache of [sub_body]s, with the [render] they use. *)
Ltac2 Type sub_cache := { sc_render : render; mutable sc_tab : (constr * constr option) list }.

Ltac2 new_sub_cache (r : render) : sub_cache := { sc_render := r; sc_tab := [] }.

(** [sub] at [N M a t] ([args]), with [sub] unfolded when it is a
    constant ([sub_body], remembered in [cache]).  A node [csubst L a t]
    ([c]) as the law's [sub] at its [N M a t], which it is by
    conversion; a node [fsubst FL a t] as the family's [tsub] likewise. *)
Ltac2 sub_at (cache : sub_cache) (fam : constr) (sub : constr) (args : constr list) : constr :=
  let body :=
    match List.find_opt (fun (s, _) => Constr.equal s sub) (cache.(sc_tab)) with
    | Some (_, b) => b
    | None =>
        let b := sub_body (cache.(sc_render)) fam sub in
        cache.(sc_tab) := (sub, b) :: cache.(sc_tab); b
    end in
  match body with
  | Some b => Constr.Unsafe.substnl (List.rev args) 0 b
  | None => app sub args
  end.

Ltac2 node_to_sub (cache : sub_cache) (c : constr) : constr :=
  let (_, a) := split_app c in
  let o := node_off c in
  let (fam, sub) := if Int.equal o 7 then (Array.get a 4, Array.get a 5) else (Array.get a 0, Array.get a 2) in
  sub_at cache fam sub [Array.get a o; Array.get a (Int.add o 1); Array.get a (Int.add o 2); Array.get a (Int.add o 3)].

(** Step 5: every node in the goal written as [sub], which it is by
    conversion: [change] with the pattern of a node, each match replaced
    by [node_to_sub].  [change] does not look inside what it replaces,
    so a node in another's term is changed in a further round. *)
Ltac2 names_post (r : render) : unit :=
  let cache := new_sub_cache r in
  let rec go node h :=
    match Control.case (fun () => Pattern.matches_subterm node (Control.goal ())) with
    | Err _ => ()
    | Val _ =>
        Std.change (Some node) (fun s => node_to_sub cache (app h (Array.to_list s))) (concl ());
        go node h
    end in
  (* (the pattern's holes are bound in the order of their names) *)
  go pat:(@fsubst ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k) constr:(@fsubst);
  go pat:(@csubst ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8) constr:(@csubst).

(** ** Many rewrites at once

    [rewrite_many [(x₁, y₁, e₁); …]], each [eᵢ : xᵢ = yᵢ] with [xᵢ]
    closed: every occurrence of each [xᵢ] in the goal replaced, in one
    traversal of the goal, with one proof.  The goal is abstracted over
    the occurrences once, [F z₁ … zₙ]; a term [Q], built for [n], takes
    [F], the [xᵢ], [yᵢ], [eᵢ] and a proof of [F y₁ … yₙ], and gives one of
    [F x₁ … xₙ] by [eq_ind_r] on each, its motives mentioning only
    variables.  The kernel substitutes the arguments of [Q] in one pass.
    An [xᵢ] inside another is left for a further round; those that no
    longer occur (rewritten away inside another) are dropped. *)
Ltac2 rec abst_occ (li : inductive list) (find : constr -> int option) (n : int) (d : int) (c : constr) : constr :=
  if is_lit li c then c else
  match find c with
  | Some i => rel (Int.add d (Int.sub n i))
  | None => Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1) (abst_occ li find n) d c
  end.

Ltac2 rewrite_round (asf : constr -> (constr * constr) option) (eqs : (constr * constr * constr) list) : bool * (constr * constr * constr) list :=
  let xs := Array.of_list eqs in
  let n := Array.length xs in
  let found := Array.make n false in
  (* the [xᵢ] grouped by head; within a group, the last arguments are
     compared first *)
  let hl c := match Constr.Unsafe.kind c with
              | Constr.Unsafe.App h a => (h, Array.get a (Int.sub (Array.length a) 1))
              | _ => (c, c) end in
  let groups := { contents := [] } in
  Array.iteri (fun i (x, _, _) =>
    let (h, l) := hl x in
    let rec ins gs :=
      match gs with
      | [] => [(h, [(i, l)])]
      | (h', is) :: gs => if Constr.equal h h' then (h', (i, l) :: is) :: gs else (h', is) :: ins gs
      end in
    groups.(contents) := ins (groups.(contents))) xs;
  let groups := groups.(contents) in
  let find c :=
    let (h, lc) := hl c in
    match List.find_opt (fun (h', _) => Constr.equal h h') groups with
    | None => None
    | Some (_, is) =>
        let rec go is :=
          match is with
          | [] => None
          | (i, l) :: is =>
              if (if Constr.equal lc l then (let (x, _, _) := Array.get xs i in Constr.equal c x) else false)
              then (Array.set found i true; Some i) else go is
          end in
        go (List.rev is)
    end in
  let g := Control.goal () in
  let g' := abst_occ (lit_inds ()) find n 0 g in
  let idx := List.filter (fun i => Array.get found i) (List.init n (fun i => i)) in
  let rest := List.filter (fun i => Bool.neg (Array.get found i)) (List.init n (fun i => i)) in
  let rest := List.map (fun i => Array.get xs i) rest in
  match idx with
  | [] => (false, rest)
  | _ =>
      (* the occurrences found, renumbered [0 .. m-1] *)
      let m := List.length idx in
      let sel := Array.of_list (List.map (fun i => Array.get xs i) idx) in
      let pos := Array.make n 0 in
      List.iteri (fun j i => Array.set pos i j) idx;
      let g' := Constr.Unsafe.substnl (List.init n (fun k =>
                  let i := Int.sub (Int.sub n 1) k in
                  if Array.get found i then rel (Int.sub m (Array.get pos i)) else rel 1)) 0
                  (Constr.Unsafe.liftn m (Int.add n 1) g') in
      (* the proofs start from [asf xᵢ], [xᵢ] up to conversion: [xᵢ] is
         only in the goal *)
      let tys := Array.map (fun (x, _, _) => match asf x with Some (_, ty) => ty | None => Constr.type x end) sel in
      let sel := Array.map (fun (x, y, e) => ((match asf x with Some (s, _) => s | None => x end), y, e)) sel in
      let prop := constr:(Prop) in
      let anon ty := Constr.Binder.unsafe_make None Constr.Binder.Relevant ty in
      let fty := Array.fold_right (fun t acc => Constr.Unsafe.make (Constr.Unsafe.Prod (anon t) acc)) tys prop in
      let f := Array.fold_right (fun t acc => Constr.Unsafe.make (Constr.Unsafe.Lambda (anon t) acc)) tys g' in
      (* [Q]: binders F, (xᵢ, yᵢ, eᵢ)ᵢ, H *)
      let refp d p := rel (Int.sub d p) in
      let px i := Int.add 1 (Int.mul 3 i) in
      let py i := Int.add 2 (Int.mul 3 i) in
      let pe i := Int.add 3 (Int.mul 3 i) in
      let ph := Int.add (Int.mul 3 m) 1 in
      let dbody := Int.add ph 1 in
      let eqc := constr:(@eq) in
      let rec chain i cur :=
        if Int.lt i 0 then cur else
        let ti := Array.get tys i in
        let d1 := Int.add dbody 1 in
        let margs := List.init m (fun j => if Int.lt j i then refp d1 (py j) else if Int.equal j i then rel 1 else refp d1 (px j)) in
        let mot := Constr.Unsafe.make (Constr.Unsafe.Lambda (anon ti) (app (refp d1 0) margs)) in
        chain (Int.sub i 1)
          (app constr:(@eq_ind_r) [ti; refp dbody (py i); mot; cur; refp dbody (px i); refp dbody (pe i)]) in
      let body := chain (Int.sub m 1) (rel 1) in
      let hty := app (refp ph 0) (List.init m (fun j => refp ph (py j))) in
      let rec lams i acc :=
        if Int.lt i 0 then acc else
        let ti := Array.get tys i in
        let ety := app eqc [ti; rel 2; rel 1] in
        lams (Int.sub i 1) (Constr.Unsafe.make (Constr.Unsafe.Lambda (anon ti) (Constr.Unsafe.make (Constr.Unsafe.Lambda (anon ti)
              (Constr.Unsafe.make (Constr.Unsafe.Lambda (anon ety) acc)))))) in
      let q := Constr.Unsafe.make (Constr.Unsafe.Lambda (anon fty) (lams (Int.sub m 1) (Constr.Unsafe.make (Constr.Unsafe.Lambda (anon hty) body)))) in
      let newg := Constr.Unsafe.substnl (List.rev (List.map (fun (_, y, _) => y) (Array.to_list sel))) 0 g' in
      let ev := nocast '(_ : $newg) in
      let evid := match Constr.Unsafe.kind ev with Constr.Unsafe.Evar e _ => e | _ => Control.zero Not_found end in
      let args := List.flat_map (fun (x, y, e) => [x; y; e]) (Array.to_list sel) in
      Std.exact_no_check (app q (List.append (f :: args) [ev]));
      Control.new_goal evid;
      (true, rest)
  end.

Ltac2 rewrite_many_as (asf : constr -> (constr * constr) option) (copies : constr list) (eqs : (constr * constr * constr) list) : unit :=
  let rec rounds eqs cps :=
    match eqs with
    | [] => ()
    | _ =>
        let (progress, rest) := rewrite_round asf eqs in
        if progress then
          (* an equation used whose left side the reader also built inside
             another's result (a substitution pushed into a term): once more *)
          match cps with
          | [] => rounds rest []
          | _ =>
              let pending l := List.exist (fun (l', _, _) => Constr.equal l l') rest in
              let again := List.filter (fun (l, _, _) => if pending l then false else List.exist (Constr.equal l) cps) eqs in
              let cps := List.filter (fun c => Bool.neg (List.exist (fun (l, _, _) => Constr.equal l c) again)) cps in
              rounds (List.append rest again) cps
          end
        else ()
    end in
  rounds eqs copies.

Ltac2 rewrite_many (eqs : (constr * constr * constr) list) : unit := rewrite_many_as (fun _ => None) [] eqs.

(** Rewrites collected, to be made together ([rewrite_many]); the
    hypotheses their proofs use, to be cleared after. *)
Ltac2 Type rb := { mutable rb_eqs : (constr * constr * constr) list; mutable rb_hyps : ident list;
                   mutable rb_as : (constr * (constr * constr)) list;
                   mutable rb_nodes : constr list option;
                   mutable rb_sb : ((constr * constr) * constr option) list;
                   mutable rb_copies : constr list; rb_render : render;
                   mutable rb_mvar : bool }.

Ltac2 new_rb (r : render) : rb := { rb_eqs := []; rb_hyps := []; rb_as := []; rb_nodes := None; rb_sb := []; rb_copies := []; rb_render := r;
                                    rb_mvar := false }.

(** [sub_body fam sub], once per pass: the user's form of a
    substitution can take a type class search to find. *)
Ltac2 rb_sub_body (b : rb) (fam : constr) (sub : constr) : constr option :=
  match List.find_opt (fun ((f, s), _) => if Constr.equal s sub then Constr.equal f fam else false) (b.(rb_sb)) with
  | Some (_, r) => r
  | None =>
      let r := sub_body (b.(rb_render)) fam sub in
      b.(rb_sb) := ((fam, sub), r) :: b.(rb_sb); r
  end.

Ltac2 rb_push (b : rb) (l : constr) (r : constr) (pf : constr) : unit :=
  if List.exist (fun (l', _, _) => Constr.equal l l') (b.(rb_eqs)) then () else b.(rb_eqs) := (l, r, pf) :: b.(rb_eqs).

(** [pf : s = r] at type [ty], [s] the goal's [l] up to conversion: the
    proof starts from [s], and [l] is only in the goal. *)
Ltac2 rb_push_as (b : rb) (l : constr) (s : constr) (ty : constr) (r : constr) (pf : constr) : unit :=
  if List.exist (fun (l', _, _) => Constr.equal l l') (b.(rb_eqs)) then () else
  (b.(rb_eqs) := (l, r, pf) :: b.(rb_eqs); b.(rb_as) := (l, (s, ty)) :: b.(rb_as)).

Ltac2 rb_flush (b : rb) : unit :=
  let asl := b.(rb_as) in
  rewrite_many_as (fun x => match List.find_opt (fun (l, _) => Constr.equal l x) asl with Some (_, s) => Some s | None => None end) (b.(rb_copies))
    (List.rev (b.(rb_eqs)));
  Std.clear (b.(rb_hyps));
  b.(rb_eqs) := []; b.(rb_hyps) := []; b.(rb_as) := [].

(** The closed applications of [h] or [h'] in [c], anywhere. *)
Ltac2 rec apps_of (li : inductive list) (h : constr) (h2 : constr) (c : constr) (acc : constr list) : constr list :=
  if is_lit li c then acc else
  let acc :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App h' _ =>
        if (if Constr.equal h h' then true else Constr.equal h2 h') then
          if Constr.Unsafe.is_closed c then c :: acc else acc
        else acc
    | _ => acc
    end in
  let r := { contents := acc } in
  Constr.Unsafe.iter (fun x => r.(contents) := apps_of li h h2 x (r.(contents))) c;
  r.(contents).

(** [eid : forall t, L t = R t], [L t] an application whose last argument
    is [t]: each [L t] among [b]'s nodes, rewritten (with [eid t]) to
    [rhs t], [R t] up to conversion. *)
Ltac2 rb_instances (b : rb) (eid : ident) (rhs : constr -> constr) : unit :=
  let pf := Control.hyp eid in
  let l :=
    match Constr.Unsafe.kind (Constr.type pf) with
    | Constr.Unsafe.Prod _ e =>
        match Constr.Unsafe.kind e with
        | Constr.Unsafe.App _ a => Array.get a 1
        | _ => Control.zero Not_found
        end
    | _ => Control.zero Not_found
    end in
  let (h, args) := match Constr.Unsafe.kind l with Constr.Unsafe.App h a => (h, a) | _ => Control.zero Not_found end in
  let k := Int.sub (Array.length args) 1 in
  let inst c :=
    let (h', a') := split_app c in
    if Bool.and (Constr.equal h h') (Int.equal (Array.length a') (Array.length args)) then
      let rec same i := if Int.equal i k then true
                        else if Constr.equal (Array.get args i) (Array.get a' i) then same (Int.add i 1) else false in
      if same 0 then Some (Array.get a' k) else None
    else None in
  (* the goal's nodes, found the first time they are needed (the goal
     does not change until the rewrites are made) *)
  let nodes :=
    match b.(rb_nodes) with
    | Some ns => ns
    | None =>
        let ns := apps_of (lit_inds ()) constr:(@csubst) constr:(@fsubst) (Control.goal ()) [] in
        b.(rb_nodes) := Some ns; ns
    end in
  List.iter (fun c => match inst c with
                      | Some t => rb_push b c (rhs t) (app pf [t])
                      | None => () end) nodes;
  b.(rb_hyps) := eid :: b.(rb_hyps).

(** [pf : ty], an equation, asserted with no check and rewritten with:
    the type of [pf] is not computed. *)
Ltac2 rewrite_by (ty : constr) (pf : constr) : unit :=
  let id := fresh @E in
  assert_by id ty (fun () => Std.exact_no_check pf);
  rewrite_with (Control.hyp id); Std.clear [id].

(** ** Reading results back *)

(** A shown normal form: the shared definitions (as a list and as a
    Gallina list) and the expression. *)
Ltac2 Type shown := { sh_l : constr list; sh_c : constr; sh_root : constr; sh_val : constr }.

Ltac2 mk_shown (sh : constr) (r : constr) : shown :=
  { sh_l := of_list sh; sh_c := sh; sh_root := r; sh_val := app constr:(@pair (list aexpN) aexpN) [sh; r] }.

(** [c : option (list aexpN * aexpN)], computed. *)
Ltac2 vm_show (c : constr) : shown option :=
  lazy_match! Std.eval_vm None c with
  | Some (?sh, ?r) => Some (mk_shown sh r)
  | None => None
  end.

Ltac2 some (ty : constr) (x : constr) : constr := app constr:(@Some) [ty; x].

(** [Forall2 (fun x od => od = Some d -> x = aeden d) atoms defs]: each
    defined atom is (convertibly) its definition. *)
Ltac2 defs_proof (t : constr) (rel : constr) (atoms : constr list) (defl : constr option list)
    (sp : (int, constr -> constr -> constr -> constr -> constr) FMap.t) (lt : constr) (it : constr) (te : constr) (ael : constr)
    : constr :=
  let aty := app constr:(@radj) [raw_ty t] in
  let oty := constr:(option aexpN) in
  let ys := List.map (fun od => match od with Some d => app constr:(@Some aexpN) [d] | None => constr:(@None aexpN) end) defl in
  let hs := List.mapi (fun k (x, od) =>
              match od with
              | Some _ => match FMap.find_opt k sp with Some f => f lt it te ael | None => app constr:(@eq_refl) [aty; x] end
              | None => constr:(I)
              end) (List.combine atoms defl) in
  forall2_proof aty oty rel atoms ys hs.

(** ** The proof of a shown normal form

    Both routes for rewriting a normal form into the goal, in a node
    ([conv_one], step 3) and elsewhere ([show_adj_with]), and the
    read-back of a variable's look-up (step 3.3 and [names_apply]), end
    the same way, with only the final lemma different. *)

(** The facts that each defined atom is its definition, the atoms then
    [ats] (the shared definitions bound after them) at [at_]. *)
Ltac2 defs_hd (en : env) (t : constr) (at_ : constr) (ats : constr list) : constr :=
  let pt := raw_ty t in
  let (lt, tt, it) := (en.(e_lt), en.(e_tt), en.(e_it)) in
  let hrel := '(fun (Ae : braun (radj $pt)) (x : radj $pt) (od : option aexpN) =>
                  match od with Some d => x = aedenB $lt $tt Ae $it d | None => True end) in
  defs_proof t (app hrel [at_]) (Array.to_list (en.(e_atoms))) (en.(e_defl)) (en.(e_sproofs)) lt it (en.(e_te))
    (list_of '(radj $pt) ats).

(** The definitions a look-up goes through ([hlook_showDN]): [[]] when
    no atom has one, as the look-up needs none then; and the fact it
    needs of them at [at_] ([dfacts]): [I] when there are none. *)
Ltac2 has_defs (en : env) : bool := List.exist (fun od => match od with Some _ => true | None => false end) (en.(e_defl)).

Ltac2 look_defs (en : env) : constr := if has_defs en then en.(e_defs) else constr:(@nil (option aexpN)).

Ltac2 dfact (en : env) (t : constr) (at_ : constr) (ats : constr list) : constr :=
  if has_defs en then defs_hd en t at_ ats else constr:(I).

(** The rendering of a normal form [sh], of type [ty]; materialised as
    data when [dat]. *)
Ltac2 render_shown (en : env) (t : constr) (ty : constr) (sh : shown) (dat : bool) : rendered :=
  render_term t ty (en.(e_ns)) (en.(e_labs)) (en.(e_inds)) (Array.of_list (en.(e_terms))) (en.(e_atoms)) (en.(e_nb))
    (sh.(sh_l)) (sh.(sh_root)) dat.

(** A proof of [p] at the rendering [rd] (not materialised) of the
    normal form [sh], by [share_proof], from the lemma [q] at the shared
    definitions [rs]: [q] is applied to their list, the atom environment
    [at_] with them, the environments' equalities, [facts at_] (the
    conversion's facts, in a node), [hdefs at_ ats] (the facts for the
    atoms' definitions, [ats] the atoms then the shared variables), the
    facts that each [r] is its shown definition, and [extra].  [fin root q'] is the proof from [q'], the lemma applied,
    and [root], the rendering's root under the shared variables. *)
Ltac2 shown_proof (en : env) (t : constr) (n : constr) (m : constr) (p : constr) (rd : rendered) (sh : shown)
    (q : constr) (facts : constr -> constr list) (hdefs : constr -> constr list -> constr list) (extra : constr list)
    (fin : constr -> constr -> constr) : constr :=
  let pt := raw_ty t in
  let rty := '(radj $pt) in
  let (lt, tt, it) := (en.(e_lt), en.(e_tt), en.(e_it)) in
  let atoms := Array.to_list (en.(e_atoms)) in
  let srel := '(fun (Ae : braun (radj $pt)) (z0 : radj $pt) (d0 : aexpN) => z0 = aedenB $lt $tt Ae $it d0) in
  share_proof t n m p rd (fun rs hs root =>
    let ats := List.append atoms rs in
    let at_ := btree rty ats in
    let hd := hdefs at_ ats in
    let hsp := forall2_proof rty constr:(aexpN) (app srel [at_]) rs (sh.(sh_l)) hs in
    fin root (app q (List.concat [[list_of rty rs; at_; refl constr:(braun label) lt; refl '(braun $pt) tt;
                                     refl constr:(braun nat) it; refl '(braun (radj $pt)) at_];
                                    facts at_; hd; [hsp]; extra]))).

(** [eq_refl : c = Some sh], [c] the normal form's computation. *)
Ltac2 show_check (c : constr) (sh : shown) : constr :=
  let sty := constr:((list aexpN * aexpN)%type) in
  vm_eq '(option $sty) c (some sty (sh.(sh_val))).

(** ** Rewriting an adjustment to its normal form *)

Ltac2 Type outcome := [ Shown (constr) | NotShown ].

(** [a = b], [b] the rendering of the normal form of [a], rewritten in the
    goal by [rw]: the route of step 3 ([conv_one]) with no conversion
    and equality for the relation, by [adj_eq]. *)
Ltac2 show_adj_with (rw : constr -> constr -> unit) (a : constr) : outcome :=
  lazy_match! Constr.type a with
  | adj ?t ?n ?m =>
      let ty := Constr.type a in
      let s := new_st () in
      let e := reify_adj s t n m a in
      let en := finish s t in
      let nt := nat_lit (en.(e_ns)) (en.(e_nt)) in
      let nb := nat_lit (en.(e_ns)) (en.(e_nb)) in
      let (l, defs) := (en.(e_l), en.(e_defs)) in
      let shc := '(hshowDN (order_of $l) $nt $nb $defs $e) in
      match vm_show shc with
      | Some sh =>
          let rd := render_shown en t ty sh false in
          let b := rd.(rd_term) in
          (if Constr.equal a b then () else
           let pt := raw_ty t in
           let q := app '(@g_show $pt) [en.(e_le); en.(e_te); en.(e_ae); en.(e_ie); en.(e_lt); en.(e_tt); en.(e_it); l; defs; e;
                                       sh.(sh_c); sh.(sh_root); en.(e_hl); show_check shc sh] in
           let pf := shown_proof en t n m '(fun x : $ty => $a = x) rd sh q (fun _ => []) (fun at_ ats => [defs_hd en t at_ ats]) []
                       (fun root q' => app constr:(@adj_eq) [t; n; m; a; root; q']) in
           rw b pf);
          Shown b
      | None => NotShown
      end
  end.

Ltac2 show_adj (a : constr) : outcome := show_adj_with (fun b pf => rewrite_by '($a = $b) pf) a.

(** ** Candidates

    Adjustment expressions in [c] not inside another, and closed (so not
    under a binder they use). *)
Ltac2 Type heads := { h_comp : constr; h_cid : constr; h_cf : constr; h_at : constr; h_sh : constr; h_pm : constr }.

Ltac2 adj_heads () : heads :=
  { h_comp := constr:(@compose); h_cid := constr:(@cform_id); h_cf := constr:(@cform); h_at := constr:(@at_scope);
    h_sh := constr:(@Indexed.share); h_pm := constr:(@pmap) }.

(** An adjustment expression's head: [⨾], a context form, [at_scope] or
    [share]; or a map [pmap h a] of one ([to_adj] of a renaming written
    with forms, say), or of a map ([to_adj r <&> h], [to_adj r] as
    [Renaming] shows it), which [reify_pmap] reads.  A map of an atom
    alone is left: it is its own normal form. *)
Ltac2 rec is_adj_head_in (hs : heads) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a =>
      if Constr.equal f (hs.(h_pm)) then
        (if Int.equal (Array.length a) 6 then
           let rec uncast x := match Constr.Unsafe.kind x with Constr.Unsafe.Cast y _ _ => uncast y | _ => x end in
           let x := uncast (Array.get a 5) in
           match Constr.Unsafe.kind x with
           | Constr.Unsafe.App g b => if (if Constr.equal g (hs.(h_pm)) then Int.equal (Array.length b) 6 else false) then true
                                      else is_adj_head_in hs x
           | _ => false
           end
         else false) else
      let (f, _) := match Constr.Unsafe.kind f with Constr.Unsafe.App g a => (g, a) | _ => (f, Array.make 0 f) end in
      if Constr.equal f (hs.(h_comp)) then true
      else if Constr.equal f (hs.(h_cid)) then true
      else if Constr.equal f (hs.(h_cf)) then true
      else if Constr.equal f (hs.(h_at)) then true
      else Constr.equal f (hs.(h_sh))
  | _ => false
  end.

Ltac2 add_new (c : constr) (acc : constr list) : constr list :=
  if List.exist (Constr.equal c) acc then acc else c :: acc.

(** The result of [hlook_showDN], read back. *)
Ltac2 Type vsh := [ SVar (constr, constr, constr) | STerm (constr, shown) | SLook (constr, constr, constr, shown) ].

Ltac2 vm_vshow (c : constr) : (vsh * constr) option :=
  let res := Std.eval_vm None c in
  lazy_match! res with
  | Some (VSVarN ?h ?o ?j) => Some (SVar h o j, res)
  | Some (VSTermN ?u (?sh, ?r)) => Some (STerm u (mk_shown sh r), res)
  | Some (VSLookN ?g ?o ?j (?sh, ?r)) => Some (SLook g o j (mk_shown sh r), res)
  | None => None
  end.

(** The variable [v] at scope [k], from its reified label and index; the
    innermost bound variable as [bvar0] when [k] is written [S m], as
    the user would write it. *)
Ltac2 mk_var (labs : constr array) (inds : ixs) (ns : nats) (k : constr) (h : constr) (o : constr) (j : constr) : constr :=
  let i := int_of_n j in
  let (jn, sym) := idx_term inds ns o j in
  match sym with
  | Some a => if is_lnone h then bnd_sym inds constr:(@bvar) k jn a i else let x := lab_env labs h in '(@fvar $k $x $jn)
  | None =>
      if is_lnone h then
        let b0 :=
          if Int.equal i 0 then
            match Constr.Unsafe.kind k with
            | Constr.Unsafe.App f a =>
                if Constr.equal f constr:(S) then Some (Array.get a 0) else None
            | _ => None
            end
          else None in
        match b0 with
        | Some m => '(@bvar0 $m)
        | None => '(@bvar $k $jn stt)
        end
      else let x := lab_env labs h in '(@fvar $k $x $jn)
  end.

(** ** Variables *)

(** Step 3.3's read-back, shared with [names_apply]: the look-up [look]
    of a variable through a normal form, computed as [res], read back,
    with its proof from the final lemma [q], applied to the look-up's
    arguments.  [look_var]: the variable [w] (at scope [m]) it renames
    to; [q] then takes [w]'s reification, the check, the atom
    environment, its equalities, [facts] at it (the conversion's facts,
    in a node) and the definitions' fact ([dfact]). *)
Ltac2 look_var (en : env) (t : constr) (m : constr) (look : constr) (res : constr) (h' : constr) (o' : constr) (j : constr)
    (q : constr) (facts : constr -> constr list) : constr * constr :=
  let w := mk_var (en.(e_labs)) (en.(e_inds)) (en.(e_ns)) m h' o' j in
  let pt := raw_ty t in
  let at_ := btree '(radj $pt) (Array.to_list (en.(e_atoms))) in
  (w, app q (List.append [h'; o'; j; en.(e_hl); vm_eq constr:(option vshowN) look res; at_;
                          refl constr:(braun label) (en.(e_lt)); refl '(braun $pt) (en.(e_tt)); refl constr:(braun nat) (en.(e_it));
                          refl '(braun (radj $pt)) at_] (List.append (facts at_) [dfact en t at_ (Array.to_list (en.(e_atoms)))]))).

(** [look_term]: the term [ux] (at scope [kx]) it sends to, and its
    payload [b], shown (not materialised); [q] then takes the term's
    number, the payload's normal form, the term, the check, the rest as
    [shown_proof] with [facts] and the definitions' fact, and the term's
    look-up.  [p x kx] is the
    statement, of the payload. *)
Ltac2 look_term (en : env) (t : constr) (m : constr) (look : constr) (res : constr) (u : constr) (sh : shown)
    (q : constr) (facts : constr -> constr list) (p : constr -> constr -> constr) : constr * constr * constr * constr :=
  let x := List.nth (en.(e_terms)) (int_of_n u) in
  let (kx, ux) := term_parts x in
  let rd := render_shown en t '(adj $t $kx $m) sh false in
  let pt := raw_ty t in
  let q := app q [u; sh.(sh_c); sh.(sh_root); x; en.(e_hl); vm_eq constr:(option vshowN) look res] in
  (kx, ux, rd.(rd_term),
   shown_proof en t kx m (p x kx) rd sh q facts (fun at_ ats => [dfact en t at_ ats])
     [refl '(option $pt) (app constr:(@Some) [pt; x])] (fun _ q' => q')).

(** [apply_var a v]: when the normal form of [a] sends [v] to a variable
    or a term, an equation [id : apply_var a v = ...] for it, by step
    3.3's read-back with no conversion and equality for the relation. *)
Ltac2 var_eq (t : constr) (id : ident) : unit :=
  lazy_match! t with
  | @apply_var ?ty _ ?m ?a ?v =>
      let n := lazy_match! Constr.type a with adj _ ?n _ => n end in
      let s := new_st () in
      let (eh, eo, i) :=
        let (vf, va) := split_app (reify_var s v) in
        if Constr.equal vf (s.(heads).(r_NVarE))
        then (Array.get va 0, Array.get va 1, nat_lit (s.(ns)) (int_of_n (Array.get va 2)))
        else Control.zero Not_found in
      let e := reify_adj s ty n m a in
      let en := finish s ty in
      let nt := nat_lit (en.(e_ns)) (en.(e_nt)) in
      let nb := nat_lit (en.(e_ns)) (en.(e_nb)) in
      let l := en.(e_l) in
      let pt := raw_ty ty in
      univs ty;
      let ld := look_defs en in
      let look := '(hlook_showDN (order_of $l) $nt $nb $ld $e $eh $eo $i) in
      let lem g := app g [en.(e_le); en.(e_te); en.(e_ae); en.(e_ie); en.(e_lt); en.(e_tt); en.(e_it); l; e; eh; eo; i; ld] in
      match vm_vshow look with
      | Some (SVar h' o' j, res) =>
          let (w, pf) := look_var en ty m look res h' o' j (lem '(@g_lvar $pt)) (fun _ => []) in
          assert_by id '(apply_var $a $v = Rename $w) (fun () =>
            refine_c (fun () => '(apply_var_rename _ _ _ _)); Std.exact_no_check pf)
      | Some (STerm u sh, res) =>
          let p x kx := '(fun y : adj $ty $kx $m => rapply (adj_raw $a) (var_raw $v) = inr ($x, adj_raw y)) in
          let (kx, ux, b, pf) := look_term en ty m look res u sh (lem '(@g_lterm $pt)) (fun _ => []) p in
          assert_by id '(apply_var $a $v = Bind $ux $b) (fun () =>
            Std.exact_no_check (app constr:(@apply_var_bind) [ty; n; m; kx; a; v; ux; b; pf]))
      | _ => Control.zero Not_found
      end
  end.

Ltac2 names_apply () : unit :=
  Notations.repeat0 (fun () =>
    match! goal with
    | [ |- context [ @apply_var ?ty ?n ?m ?a ?v ] ] =>
        let t := app constr:(@apply_var) [ty; n; m; a; v] in
        let id := fresh @E in var_eq t id; rewrite_with (Control.hyp id); Std.clear [id]
    end).

(** ** Variables looked up through renamings

    [rn_var r w] is [w] looked up through [r]; nested,
    [rn_var r₂ (rn_var r₁ w)] is [w] looked up through the composite
    [r₂ ∘ r₁] ([RenamingBase.sends_compose]).  With [w] written out,
    [names] reads it so ([names_rn], before the normaliser):
    - an entry of a short form that is such a variable,
      [⟦ y as rn_var r w ⟧], becomes the entry looking [w] up,
      [⟦ y as w⟨| r ⟩ ⟧] ([sctx_ren_look_f] and the like; [to_adj r] in
      a form of another family), which the normaliser reads
      ([reify_look]);
    - any other is evaluated as [apply_var r w] is, through the normal
      form of [r]: to the variable it gives ([sends_var]), or, when [w]
      reaches an atom, to [rn_var r' w'] with [w'] looked up through
      the rest [r'] of the normal form ([sends_look]). *)

Ltac2 rn_args (c : constr) : constr array option :=
  let (f, a) := split_app c in
  if (if Constr.equal f constr:(@rn_var) then Int.equal (Array.length a) 4 else false) then Some a else None.

(** [rn_var r_k (… (rn_var r_1 w))]: [w] and the layers' arguments,
    the innermost first. *)
Ltac2 rn_layers (c : constr) : constr * constr array list :=
  let rec go c acc := match rn_args c with Some a => go (Array.get a 3) (a :: acc) | None => (c, acc) end in
  go c [].

(** Whether [w] is a variable written out ([reify_var] reads it). *)
Ltac2 var_written (s : st) (w : constr) : bool := attempt (fun () => let _ := reify_var s w in true) (fun _ => false).

(** The layers of [c = rn_var r_k (… (rn_var r_1 w))] at the family
    [t]: the composite [b] of the [r_i] (each as [to_adj r_i] unless [t]
    is [noterm]), and a proof of [sends b w c]. *)
Ltac2 rn_look (t : constr) (ls : constr array list) : constr * constr :=
  let nt := Constr.equal t constr:(noterm) in
  let step a :=
    let (n, m, r, v) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
    if nt then (r, app constr:(@sends_rn) [n; m; r; v])
    else (app constr:(@pmap) [constr:(noterm); t; app constr:(@noterm_elim) [t]; n; m; r],
          app constr:(@sends_to_adj) [t; n; m; r; v]) in
  match ls with
  | [] => Control.throw Not_found
  | a1 :: rest =>
      let (k0, w) := (Array.get a1 0, Array.get a1 3) in
      let (b1, s1) := step a1 in
      let (b, sp, _, _) :=
        List.fold_left (fun (b, sp, mp, vp) a =>
            let (ai, si) := step a in
            let m := Array.get a 1 in
            let vi := app constr:(@rn_var) (Array.to_list a) in
            (app constr:(@compose) [t; k0; mp; m; ai; b],
             app constr:(@sends_compose) [t; k0; mp; m; ai; b; w; vp; vi; sp; si], m, vi))
          (b1, s1, Array.get a1 1, app constr:(@rn_var) (Array.to_list a1)) rest in
      (b, sp)
  end.

(** [rn_var r w] with [r] a composite, as the steps nested, the first
    innermost ([rn_var_compose]): the variable, and a proof of
    [rn_var r w = ] it when it is another. *)
Ltac2 rec rn_split (n : constr) (m : constr) (r : constr) (w : constr) : constr * constr option :=
  let (f, a) := split_app r in
  if (if Constr.equal f constr:(@compose) then Int.equal (Array.length a) 6 else false) then
    let (n', p, m', ra, rb) := (Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a 5) in
    let (wb, pb) := rn_split n' p rb w in
    let (wa, pa) := rn_split p m' ra wb in
    let vm := '(var $m) in
    let c0 := app constr:(@rn_var) [n; m; r; w] in
    let c1 := app constr:(@rn_var) [p; m; ra; app constr:(@rn_var) [n'; p; rb; w]] in
    let e0 := app constr:(@rn_var_compose) [n'; p; m'; ra; rb; w] in
    let (c2, e1) :=
      match pb with
      | Some q =>
          let c2 := app constr:(@rn_var) [p; m; ra; wb] in
          (c2, app constr:(@eq_trans) [vm; c0; c1; c2; e0;
                 app constr:(@f_equal) ['(var $p); vm; app constr:(@rn_var) [p; m; ra]; app constr:(@rn_var) [n'; p; rb; w]; wb; q]])
      | None => (c1, e0)
      end in
    (wa, Some (match pa with Some q => app constr:(@eq_trans) [vm; c0; c2; wa; e1; q] | None => e1 end))
  else (app constr:(@rn_var) [n; m; r; w], None).

(** [c = rn_var r_k (… (rn_var r_1 w))], [w] written out, evaluated:
    [c = w'] for the variable [w'] the composite's normal form sends [w]
    to, or [c = rn_var r' w'] when [w'] is looked up through the rest
    [r'] of it; with its proof.  [None] when that is [c] itself. *)
Ltac2 rn_eval (c : constr) : (constr * constr) option :=
  let (w, ls) := rn_layers c in
  let t := constr:(noterm) in
  let (b, sp) := rn_look t ls in
  let n := Array.get (List.hd ls) 0 in
  let m := Array.get (List.last ls) 1 in
  let s := new_st () in
  let (eh, eo, i) :=
    let (vf, va) := split_app (reify_var s w) in
    if Constr.equal vf (s.(heads).(r_NVarE))
    then (Array.get va 0, Array.get va 1, nat_lit (s.(ns)) (int_of_n (Array.get va 2)))
    else Control.zero Not_found in
  let e := reify_adj s t n m b in
  let en := finish s t in
  let nt := nat_lit (en.(e_ns)) (en.(e_nt)) in
  let nb := nat_lit (en.(e_ns)) (en.(e_nb)) in
  let l := en.(e_l) in
  let pt := raw_ty t in
  univs t;
  let ld := look_defs en in
  let look := '(hlook_showDN (order_of $l) $nt $nb $ld $e $eh $eo $i) in
  let lem g := app g [en.(e_le); en.(e_te); en.(e_ae); en.(e_ie); en.(e_lt); en.(e_tt); en.(e_it); l; e; eh; eo; i; ld] in
  match vm_vshow look with
  | Some (SVar h' o' j, res) =>
      let (w', pf) := look_var en t m look res h' o' j (lem '(@g_lvar $pt)) (fun _ => []) in
      if Constr.equal w' c then None
      else Some (w', app constr:(@sends_var) [t; n; m; b; w; c; w'; sp; pf])
  | Some (SLook g og j sh, res) =>
      let shs := List.mapi (fun i d => (Int.add (en.(e_nb)) i, d)) (sh.(sh_l)) in
      let terms := Array.of_list (en.(e_terms)) in
      let (rd, _) := render_all t (en.(e_ns)) (en.(e_labs)) (en.(e_inds)) (en.(e_atoms)) (en.(e_nb)) shs
                       [(sh.(sh_root), None, m)] (given_scopes terms) (given_terms terms) false in
      let k := rd.(rd_n) in
      let w' := mk_var (en.(e_labs)) (en.(e_inds)) (en.(e_ns)) k g og j in
      let r' := rd.(rd_term) in
      let (c', spl) := rn_split k m r' w' in
      if Constr.equal c' c then None else
      let p := '(fun y : adj $t $k $m => rapply (adj_raw $b) (var_raw $w) = rapply (adj_raw y) (var_raw $w')) in
      let q := app (lem '(@g_llook $pt)) [g; og; j; sh.(sh_c); sh.(sh_root); en.(e_hl); vm_eq constr:(option vshowN) look res] in
      let pf := shown_proof en t k m p rd sh q (fun _ => []) (fun at_ ats => [dfact en t at_ ats]) [] (fun _ q' => q') in
      let pf := app constr:(@sends_look) [n; m; k; b; w; c; r'; w'; sp; pf] in
      Some (c', (match spl with
                 | Some ps => app constr:(@eq_trans) ['(var $m); c; app constr:(@rn_var) [k; m; r'; w']; c'; pf; ps]
                 | None => pf
                 end))
  | _ => None
  end.

(** A copy of [a] with [x] at [i]. *)
Ltac2 set_arg (a : constr array) (i : int) (x : constr) : constr array :=
  let b := Array.copy a in Array.set b i x; b.

Ltac2 app_a (f : constr) (a : constr array) : constr := Constr.Unsafe.make (Constr.Unsafe.App f a).

(** A short form [⟦ … ⟧] or [⟦ … | σ ⟧], under outputs or not: its
    entries [s], the adjustment [s] is applied to (the identity, or the
    tail [σ], the outputs on it), and the form with other entries. *)
Ltac2 short_form (c : constr) : (constr * constr * (constr -> constr)) option :=
  let (f, a) := split_app c in
  if (if Constr.equal f constr:(@cform_id) then Int.equal (Array.length a) 7 else false) then
    let tT := Array.get a 0 in
    let rec walk o base :=
      let (g, b) := split_app o in
      let n := Array.length b in
      let put i x := app_a g (set_arg b i x) in
      let is k ar := if Constr.equal g k then Int.equal n ar else false in
      (* an output, the rest at [i] (under the slot's binder when [lam]) *)
      let out i lam base' :=
        let inner := Array.get b i in
        if lam then
          match Constr.Unsafe.kind inner with
          | Constr.Unsafe.Lambda bd body =>
              if Constr.Unsafe.noccurn 1 body then
                match walk (Constr.Unsafe.substnl [constr:(I)] 0 body) base' with
                | Some (s, bs, wth) => Some (s, bs, (fun s' => put i (Constr.Unsafe.make (Constr.Unsafe.Lambda bd (wth s')))))
                | None => None
                end
              else None
          | _ => None
          end
        else
          match walk inner base' with
          | Some (s, bs, wth) => Some (s, bs, (fun s' => put i (wth s')))
          | None => None
          end in
      let ofree y := app constr:(@out_free) [tT; Array.get b 2; Array.get b 7; y; base] in
      let obound () := app constr:(@out_bound) [tT; Array.get b 2; Array.get b 7; base] in
      if is constr:(@OShort) 7 then Some (Array.get b 6, base, (fun s' => put 6 s'))
      else if is constr:(@OShortT) 7 then
        let (st, sa) := split_app (Array.get b 6) in
        if (if Constr.equal st constr:(@STail) then Int.equal (Array.length sa) 7 else false) then
          Some (Array.get sa 5, Array.get sa 6, (fun s' => put 6 (app_a st (set_arg sa 5 s'))))
        else None
      else if is constr:(@ONamF) 12 then out 11 true (ofree (Array.get b 10))
      else if is constr:(@ONamB) 11 then out 10 true (obound ())
      else if is constr:(@OPosF) 12 then out 10 false (ofree (Array.get b 11))
      else if is constr:(@OPosB) 11 then out 10 false (obound ())
      else None in
    match walk (Array.get a 6) (app constr:(@identity) [tT; Array.get a 2]) with
    | Some (s, base, wth) => Some (s, base, (fun s' => app_a f (set_arg a 6 (wth s'))))
    | None => None
    end
  else None.

(** An entry of [s] that is a variable looked up through renamings, [w]
    written out, made the entry looking [w] up: the new entries [s'] and
    a proof of [sctx_den s base = sctx_den s' base]. *)
Ltac2 short_step (sc : st) (s : constr) (base : constr) : (constr * constr) option :=
  let h := sc.(heads) in
  let node c :=
    attempt (fun () =>
      let (f, a) := view h c in
      let n := Array.length a in
      let inner :=
        if Constr.equal f (h.(h_SLookF)) then (if Int.equal n 10 then Some 6 else None)
        else if Constr.equal f (h.(h_SLookB)) then (if Int.equal n 9 then Some 6 else None)
        else if List.exist (Constr.equal f) [h.(h_SLiftF); h.(h_SLiftB); h.(h_SSubF); h.(h_SSubB); h.(h_SRenF); h.(h_SRenB);
                                             h.(h_SSubFA); h.(h_SSubBA)] then Some 5
        else None in
      match inner with Some i => Some (f, a, i) | None => None end) (fun _ => None) in
  (* the entry's variable *)
  let var_at f a :=
    let n := Array.length a in
    if Constr.equal f (h.(h_SRenF)) then (if Int.equal n 8 then Some 7 else None)
    else if Constr.equal f (h.(h_SRenB)) then (if Int.equal n 7 then Some 6 else None)
    else if Constr.equal f (h.(h_SLookF)) then Some 8
    else if Constr.equal f (h.(h_SLookB)) then Some 7
    else None in
  (* [path]: the entries outside, the nearest first *)
  let rec go c path :=
    match node c with
    | None => None
    | Some (f, a, i) =>
        let hit :=
          match var_at f a with
          | Some vp =>
              let (w, ls) := rn_layers (Array.get a vp) in
              (match ls with [] => None | _ => if var_written sc w then Some (w, ls) else None end)
          | None => None
          end in
        match hit with
        | None => go (Array.get a i) ((f, a, i) :: path)
        | Some (w, ls) =>
            let (tT, nb, mb, nn, mm, si) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a i) in
            let (b, sp) := rn_look tT ls in
            let k0 := Array.get (List.hd ls) 0 in
            (* the entries outside, ending in [SEmpty] at this one's tail *)
            let cs := List.fold_left (fun cur (f', a', i') => app_a f' (set_arg (set_arg (set_arg a' 3 nb) 4 mb) i' cur))
                        (app constr:(@SEmpty) [tT; nb; mb]) path in
            let y := match path with
                     | [] => base
                     | _ => let (_, ra, _) := List.last path in
                            app constr:(@sctx_den) [tT; Array.get ra 1; Array.get ra 2; nb; mb; cs; base]
                     end in
            let (n', lem) :=
              if Constr.equal f (h.(h_SRenF)) then
                let x := Array.get a 6 in
                (app constr:(@SLookF) [tT; nb; mb; nn; mm; k0; si; x; w; b],
                 app constr:(@sctx_ren_look_f) [tT; nb; mb; nn; mm; k0; si; x; b; w; Array.get a 7; y; sp])
              else if Constr.equal f (h.(h_SRenB)) then
                (app constr:(@SLookB) [tT; nb; mb; nn; mm; k0; si; w; b],
                 app constr:(@sctx_ren_look_b) [tT; nb; mb; nn; mm; k0; si; b; w; Array.get a 6; y; sp])
              else if Constr.equal f (h.(h_SLookF)) then
                let (l, x, r) := (Array.get a 5, Array.get a 7, Array.get a 9) in
                (app constr:(@SLookF) [tT; nb; mb; nn; mm; k0; si; x; w; app constr:(@compose) [tT; k0; l; mb; r; b]],
                 app constr:(@sctx_look_look_f) [tT; nb; mb; nn; mm; k0; l; si; x; r; b; w; Array.get a 8; y; sp])
              else
                let (l, r) := (Array.get a 5, Array.get a 8) in
                (app constr:(@SLookB) [tT; nb; mb; nn; mm; k0; si; w; app constr:(@compose) [tT; k0; l; mb; r; b]],
                 app constr:(@sctx_look_look_b) [tT; nb; mb; nn; mm; k0; l; si; r; b; w; Array.get a 7; y; sp]) in
            let s' := List.fold_left (fun cur (f', a', i') => app_a f' (set_arg a' i' cur)) n' path in
            Some (s', lem)
        end
    end in
  go s [].

(** A short form [c] with such entries, and the form with them looking
    their variables up, with a proof of the equation. *)
Ltac2 short_look (sc : st) (c : constr) : (constr * constr) option :=
  let ty := let (_, a) := split_app c in app constr:(@adj) [Array.get a 0; Array.get a 3; Array.get a 4] in
  let rec loop cur pf :=
    match short_form cur with
    | Some (s, base, wth) =>
        match short_step sc s base with
        | Some (s', lem) =>
            let nxt := wth s' in
            loop nxt (Some (match pf with None => lem | Some p => app constr:(@eq_trans) [ty; c; cur; nxt; p; lem] end))
        | None => (cur, pf)
        end
    | None => (cur, pf)
    end in
  match loop c None with
  | (c', Some pf) => Some (c', pf)
  | (_, None) => None
  end.

(** The closed subterms of [c] [pick] gives a result for, not inside one
    another, each once. *)
Ltac2 collect (pick : constr -> 'a option) (c : constr) : (constr * 'a) list :=
  let li := lit_inds () in
  let acc := { contents := [] } in
  let rec scan c :=
    if is_lit li c then ()
    else if List.exist (fun (x, _) => Constr.equal x c) (acc.(contents)) then ()
    else match (if Constr.Unsafe.is_closed c then pick c else None) with
         | Some r => acc.(contents) := (c, r) :: acc.(contents)
         | None => Constr.Unsafe.iter scan c
         end in
  scan c;
  List.rev (acc.(contents)).

(** The step: the short forms' entries, then the other variables. *)
Ltac2 names_rn () : unit :=
  let sc := new_st () in
  let is_form c := let (f, a) := split_app c in if Constr.equal f constr:(@cform_id) then Int.equal (Array.length a) 7 else false in
  let forms := collect (fun c => if is_form c then short_look sc c else None) (goal_now ()) in
  (match forms with [] => () | _ => rewrite_many (List.map (fun (x, (y, p)) => (x, y, p)) forms) end);
  let vars := collect (fun c =>
                match rn_args c with
                | Some _ =>
                    let (w, _) := rn_layers c in
                    if var_written sc w then attempt (fun () => rn_eval c) (fun _ => None) else None
                | None => None
                end) (goal_now ()) in
  match vars with [] => () | _ => rewrite_many (List.map (fun (x, (y, p)) => (x, y, p)) vars) end.


(** Terms that are variables: the law's [tv] applied to a scope and a
    variable, or what [tv] unfolds to (a syntax's variable constructor),
    found by unfolding [tv] alone. *)
(** The constants in [c]'s head and arguments, unfolded in [c] (a small
    term): a definition applied, or a class's projection applied to an
    instance, read through. *)
Ltac2 unfold_head (c : constr) : constr :=
  let (f, a) := split_app c in
  let consts := List.flat_map (fun x => match Constr.Unsafe.kind x with
                                        | Constr.Unsafe.Constant k _ => [(Std.ConstRef k, Std.AllOccurrences)]
                                        | _ => [] end) (f :: Array.to_list a) in
  match consts with [] => c | _ => Std.eval_unfold consts c end.

(** The heads a variable [vr K v] is written with: [vr] itself, the
    head it unfolds to, and constructors a syntax library names
    ([var_ctor]: the sort's variable constructor),
    written [c … v] whatever their other arguments, with [v]'s scope
    read from its type. *)
Ltac2 Type vheads := { vh_full : constr list; vh_bare : constr list }.

(** The sort's variable constructor, for the law's [SingleNamesLaws.tv]
    (its [i]th constructor [c], the user's). *)
Ltac2 var_ctor (vr : constr) : constr list :=
  let (f, x) := split_app vr in
  if (if Constr.equal f constr:(@SingleNamesLaws.tv) then Int.equal (Array.length x) 6 else false) then
    match attempt (fun () => Some (int_of_nat (Array.get x 2))) (fun _ => None) with
    | Some gii =>
        match List.nth_opt (tuple_entries (Array.get x 5)) gii with
        | Some c => let (h, _) := split_app c in if Constr.Unsafe.is_closed h then [h] else []
        | None => []
        end
    | None => []
    end
  else [].

Ltac2 var_heads (vr : constr) : vheads :=
  let probe := app vr [constr:(O); constr:(@fvar O EmptyString O)] in
  let (f, _) := split_app (unfold_head probe) in
  { vh_full := (if Constr.equal f vr then [vr] else [vr; f]); vh_bare := var_ctor vr }.

(** [u] is [h K w] for one of [heads], which may be applications
    themselves (a class's projection at an instance). *)
Ltac2 var_term (heads : vheads) (u : constr) : (constr * constr) option :=
  let (f, a) := split_app u in
  let n := Array.length a in
  if Int.lt n 1 then None else
  let bare () :=
    if List.exist (Constr.equal f) (heads.(vh_bare)) then
      let w := Array.get a (Int.sub n 1) in
      let (_, ta) := split_app (Constr.type w) in
      if Int.equal (Array.length ta) 1 then Some (Array.get ta 0, w) else None
    else None in
  if Int.lt n 2 then bare () else
  let hd := if Int.equal n 2 then f else app f (Array.to_list (Array.sub a 0 (Int.sub n 2))) in
  if List.exist (Constr.equal hd) (heads.(vh_full)) then Some (Array.get a (Int.sub n 2), Array.get a (Int.sub n 1))
  else bare ().

(** ** Substitutions as read

    A substitution in the goal, as a node: [v_occ] as it is written,
    [v_node] the node [csubst L a t] (or [fsubst]) it is, [v_pf] a proof
    of [v_occ = v_node] ([None]: by conversion), [v_ty] their type.  A
    node in the goal is read as itself; a syntax's substitution is read
    by the reader [names] is given ([SingleNames]), which knows its
    sorts.  [v_repl]: the substitution is [v_node] itself, not a node (a
    variable the substitution leaves as it is).  [v_copy]: [v_occ] is not
    in the goal but built by the reader, inside another's result. *)
Ltac2 Type rec view := { v_occ : constr; v_as : constr; v_node : constr; v_pf : constr option; v_ty : constr; v_repl : bool;
                         v_next : view option; v_copy : bool }.

Ltac2 Type reader := constr -> view option.

Ltac2 no_reader : reader := fun _ => None.

(** [v_occ = z] from [p : v_node = z]. *)
(** A view's type: its node's. *)
Ltac2 view_ty (v : view) : constr := if v.(v_repl) then v.(v_ty) else node_ty (v.(v_node)).
Ltac2 via (v : view) (z : constr) (p : constr) : constr :=
  match v.(v_pf) with
  | None => p
  | Some q => app constr:(@eq_trans) [view_ty v; v.(v_as); v.(v_node); z; q; p]
  end.

(** The rewrite of [v_occ] to [z], given [p : v_node = z]. *)
Ltac2 push_view (bt : rb) (v : view) (z : constr) (p : constr) : unit := rb_push_as bt (v.(v_occ)) (v.(v_as)) (view_ty v) z (via v z p).

(** ** Converting before normalising

    In a substitution node [csubst L a t], the terms of [a] that are
    variables, and those that are substitutions [csubst L c
    u], are converted ([aconv]): a variable to a look-up through its
    payload, a substitution to [u] with [c] in its payload.  The result
    is normalised and shown, by the law's [sl_rel]. *)
Ltac2 rec pmatch (holes : constr option array) (p : constr) (c : constr) : bool :=
  match Constr.Unsafe.kind p with
  | Constr.Unsafe.Rel i =>
      if Int.le i 4 then
        match Array.get holes (Int.sub i 1) with
        | Some x => Constr.equal x c
        | None => if Constr.Unsafe.is_closed c then (Array.set holes (Int.sub i 1) (Some c); true) else false
        end
      else Constr.equal p c
  | Constr.Unsafe.App f args =>
      (* no hole below: compared at once *)
      if Constr.Unsafe.is_closed p then Constr.equal p c else
      match Constr.Unsafe.kind c with
      | Constr.Unsafe.App g args' =>
          if Int.equal (Array.length args) (Array.length args') then
            if pmatch holes f g then
              let ok := { contents := true } in
              Array.iter2 (fun x y => if ok.(contents) then ok.(contents) := pmatch holes x y else ()) args args';
              ok.(contents)
            else false
          else false
      | _ => false
      end
  | _ => Constr.equal p c
  end.

Ltac2 as_node (cs : constr) (term : constr) (vr : constr) (sub : constr) (lw : constr) (body : constr option) (u : constr)
  : constr option :=
  let (uf, ua) := split_app u in
  if (if Constr.equal uf cs then (if Int.equal (Array.length ua) 8 then Constr.equal (Array.get ua 3) lw else false) else false)
  then Some u
  else match body with
       | Some p =>
           let holes := Array.make 4 None in
           if pmatch holes p u then
             match (Array.get holes 3, Array.get holes 2, Array.get holes 1, Array.get holes 0) with
             | (Some n, Some m, Some a, Some t) => Some (app cs [term; vr; sub; lw; n; m; a; t])
             | _ => None
             end
           else None
       | None => None
       end.

(** [let l_n := nil in let l_(n-1) := x_(n-1) :: l_n in … let l_0 := x_0 :: l_1
    in pf], [pf] given the variable for each [l_i] (from inside all the
    [let]s): a proof over every tail of a list, with each tail written
    once.  Written out instead, each tail would be an argument the kernel
    types in full, quadratic in the length. *)
Ltac2 with_tails (shared : (constr * constr) list) (ety : constr) (xs : constr list)
    (pf : (int -> constr) -> (int -> constr) -> constr) : constr :=
  let n := List.length xs in
  let xa := Array.of_list xs in
  let lty := app constr:(@list) [ety] in
  let ns := List.length shared in
  let letin ty v body := Constr.Unsafe.make (Constr.Unsafe.LetIn (Constr.Binder.unsafe_make None Constr.Binder.Relevant ty) v body) in
  let rec wrap i acc :=
    if Int.gt i n then acc else
    let v := if Int.equal i n then app constr:(@nil) [ety] else app constr:(@cons) [ety; Array.get xa i; rel 1] in
    wrap (Int.add i 1) (letin lty v acc) in
  (* [shared.(j)] is bound outside the tails, the first outermost *)
  let body := wrap 0 (pf (fun i => rel (Int.add i 1)) (fun j => rel (Int.add (Int.add n 1) (Int.sub ns j)))) in
  List.fold_right (fun (ty, v) acc => letin ty v acc) shared body.

(** Sharing [ents], closed applications with their types: each is bound
    once, by a [let] around a term, with the terms it contains as
    variables.  Terms that contain one another, written out at each
    level, would make a proof quadratic in the nesting depth, and the
    kernel would hash and lift it as a tree.  [body abst u]: [u] with
    [abst] on the parts that may hold the terms; [key]: a number equal on
    equal terms, by which they are looked up.  The result: a function
    putting the variables for the terms in a term (data that holds no
    terms is not visited), one binding the variables around a term (once
    the variables are put in it), and the variable for a term. *)
Ltac2 let_sharing (body : (constr -> constr) -> constr -> constr) (key : constr -> int) (ents : (constr * constr) list)
  : (constr -> constr) * (constr -> constr) * (constr -> constr option) :=
  let n := List.length ents in
  let ea := Array.of_list ents in
  let byk := List.fold_left (fun m i =>
               let (u, _) := Array.get ea i in
               let k := key u in
               FMap.add k (i :: Option.default [] (FMap.find_opt k m)) m)
             (FMap.empty FSet.Tags.int_tag) (List.rev (List.init n (fun i => i))) in
  let ids := Array.make n @t in
  let _ := List.fold_left (fun fr i => let id := Fresh.fresh fr @nt in Array.set ids i id; Fresh.Free.add id fr)
             (Fresh.Free.of_goal ()) (List.init n (fun i => i)) in
  let heads := List.fold_left (fun acc (u, _) => let (f, _) := split_app u in
                 if List.exist (Constr.equal f) acc then acc else f :: acc) [] ents in
  let data := [constr:(String); constr:(Ascii.Ascii); constr:(xO); constr:(xI); constr:(Npos); constr:(S)] in
  let deps := { contents := [] } in
  let find c :=
    let rec go l := match l with
                    | [] => None
                    | i :: l => let (u, _) := Array.get ea i in if Constr.equal c u then Some i else go l
                    end in
    match FMap.find_opt (key c) byk with Some l => go l | None => None end in
  let mk k := Constr.Unsafe.make k in
  let var j := mk (Constr.Unsafe.Var (Array.get ids j)) in
  let rec abst c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        if List.exist (Constr.equal f) data then c else
        match (if List.exist (Constr.equal f) heads then find c else None) with
        | Some j => deps.(contents) := j :: deps.(contents); var j
        | None => mk (Constr.Unsafe.App (abst f) (Array.map abst args))
        end
    | Constr.Unsafe.Lambda b body => mk (Constr.Unsafe.Lambda (rebind b) (abst body))
    | Constr.Unsafe.Prod b body => mk (Constr.Unsafe.Prod (rebind b) (abst body))
    | Constr.Unsafe.LetIn b v body => mk (Constr.Unsafe.LetIn (rebind b) (abst v) (abst body))
    | Constr.Unsafe.Cast c0 k t => mk (Constr.Unsafe.Cast (abst c0) k (abst t))
    | _ => c
    end
  with rebind b :=
    Constr.Binder.unsafe_make (Constr.Binder.name b) (Constr.Binder.relevance b) (abst (Constr.Binder.type b)) in
  (* each body, with the terms it contains as variables, and those terms *)
  let bodies := Array.map (fun (u, _) =>
                  deps.(contents) := [];
                  let b := body abst u in
                  (b, deps.(contents))) ea in
  (* the order: a term after those it contains; innermost [let] first *)
  let seen := Array.make n false in
  let order := { contents := [] } in
  let rec visit i :=
    if Array.get seen i then () else
    (Array.set seen i true;
     let (_, ds) := Array.get bodies i in
     List.iter visit ds;
     order.(contents) := i :: order.(contents)) in
  List.iter visit (List.init n (fun i => i));
  let inner := order.(contents) in
  let rec wrap l acc :=
    match l with
    | [] => acc
    | i :: rest =>
        let outer := List.map (fun j => Array.get ids j) rest in
        let (b, _) := Array.get bodies i in
        let (_, ty) := Array.get ea i in
        let bd := Constr.Binder.unsafe_make (Some (Array.get ids i)) Constr.Binder.Relevant ty in
        wrap rest (mk (Constr.Unsafe.LetIn bd (Constr.Unsafe.closenl outer 1 b) acc))
    end in
  let close pf := wrap inner (Constr.Unsafe.closenl (List.map (fun j => Array.get ids j) inner) 1 pf) in
  (abst, close, (fun c => match find c with Some j => Some (var j) | None => None end)).

(** Sharing the terms [xs] (raw terms, [existT _ k u]) that are
    applications ([let_sharing]).  The result: the terms, with each
    shared one as its variable, and [let_sharing]'s first two functions. *)
Ltac2 term_sharing (xs : constr list) : constr list * (constr -> constr) * (constr -> constr) :=
  let ents := List.filter (fun (_, u) =>
                match Constr.Unsafe.kind u with Constr.Unsafe.App _ _ => Constr.Unsafe.is_closed u | _ => false end)
                (List.map (fun x => let (_, a) := split_app x in (x, Array.get a 3)) xs) in
  if Int.le (List.length ents) 1 then (xs, (fun c => c), (fun c => c)) else
  let tyof x := let (_, a) := split_app x in
                let (fam, k) := (Array.get a 1, Array.get a 2) in
                match Constr.Unsafe.kind fam with
                | Constr.Unsafe.Lambda _ b => Constr.Unsafe.substnl [k] 0 b
                | _ => app fam [k]
                end in
  let args abst u := let (f, a) := split_app u in Constr.Unsafe.make (Constr.Unsafe.App f (Array.map abst a)) in
  let (abst, close, find) := let_sharing args (fun _ => 0) (List.map (fun (x, u) => (u, tyof x)) ents) in
  let vterms := List.map (fun x =>
                  let (f, a) := split_app x in
                  match find (Array.get a 3) with
                  | Some v => app f [Array.get a 0; Array.get a 1; Array.get a 2; v]
                  | None => x
                  end) xs in
  (vterms, abst, close).

Ltac2 conv_one (bt : rb) (rd : reader) (grp : view list) : unit :=
  let v0 := List.hd grp in
  let node := v0.(v_node) in
  let (_, na) := split_app node in
  let o := node_off node in
  let fam := Int.equal o 7 in
  let (term, vr, sub, lw, n, m, a, t) :=
    (Array.get na 0, Array.get na 1, Array.get na 2, Array.get na 3, Array.get na o, Array.get na (Int.add o 1),
     Array.get na (Int.add o 2), Array.get na (Int.add o 3)) in
  let ty := term in
  let pt := raw_ty ty in
  let s := new_st () in
  let e := reify_adj s ty n m a in
  let cs := constr:(@csubst) in
  let vh := var_heads vr in
  let sbody := rb_sub_body bt term sub in
  (* a nested substitution: as the law's, or as the reader reads it by
     conversion (at this node's law) *)
  let as_node_rd cs term vr sub lw sbody u :=
    match as_node cs term vr sub lw sbody u with
    | Some x => Some x
    | None =>
        match rd u with
        | Some w =>
            (match w.(v_pf) with
             | None =>
                 if w.(v_repl) then None else
                 let (wf, wa) := split_app (w.(v_node)) in
                 if (if Constr.equal wf cs then (if Int.equal (Array.length wa) 8 then Constr.equal (Array.get wa 3) lw else false) else false)
                 then Some (w.(v_node)) else None
             | Some _ => None
             end)
        | None => None
        end
    end in
  (* a sort's variable at a function of [var_laws] on a variable not
     written out, [tv K (rn_var r v)]: the substitution the reader reads
     it as (at this node's law), [rename r (tv K v)], with the reading's
     proof (a lemma, not conversion) *)
  let var_node u :=
    match rd u with
    | Some w =>
        (match w.(v_pf) with
         | Some q =>
             if w.(v_repl) then None else
             let (wf, wa) := split_app (w.(v_node)) in
             if (if Constr.equal wf cs then (if Int.equal (Array.length wa) 8 then Constr.equal (Array.get wa 3) lw else false) else false)
             then Some (w.(v_node), q) else None
         | None => None
         end)
    | None => None
    end in
  (* the node's variable, when it is on one written out *)
  let vv := match (if fam then None else var_term vh t) with
            | Some (_, v) =>
                attempt (fun () =>
                  let (vf, va) := split_app (reify_var s v) in
                  if Constr.equal vf (s.(heads).(r_NVarE)) then
                    Some (v, Array.get va 0, Array.get va 1, nat_lit (s.(ns)) (int_of_n (Array.get va 2)))
                  else None) (fun _ => None)
            | None => None
            end in
  (* the terms of [a], then those of the nested substitutions found, in
     rounds *)
  (* the term [it] (number [k]), [nd] as a node: a chain [u' [a₁] … [aₙ]],
     one fact about its composite ([pq]: a proof of [u = nd], with its
     type and sides, when not by conversion) *)
  let nest nfs k it nd pq :=
          let rec coll nd acc :=
            let (_, ua) := split_app nd in
            let acc := (Array.get ua 4, Array.get ua 5, Array.get ua 6) :: acc in
            let u' := Array.get ua 7 in
            match as_node_rd cs term vr sub lw sbody u' with
            | Some nd' => coll nd' acc
            | None => (u', acc)
            end in
          let (u', ch) := coll nd [] in
          let mc := let (_, ua) := split_app nd in Array.get ua 5 in
          let rec build l :=
            match l with
            | [(nn, mm, aa)] => (app constr:(@FOne) [term; nn; mm; aa], aa)
            | (nn, kk, aa) :: rest =>
                let (r, c) := build rest in
                (app constr:(@FCons) [term; nn; kk; mc; aa; r], app constr:(@compose) [term; nn; kk; mc; c; aa])
            | [] => Control.throw Not_found
            end in
          let (l, c) := build ch in
          let kc := let (nn, _, _) := List.hd ch in nn in
          let ce := reify_adj s ty kc mc c in
          let k' := tbl_add (s.(lets)) (s.(terms)) (raw_term ty kc u') in
          (k, k', ce, kc, mc, l, u', it, pq) :: nfs in
  let one acc ki :=
      let (nfs, vfs) := acc in let (k, it) := ki in
      let (_, u) := term_parts it in
      match var_term vh u with
      | Some (kw, w) =>
          match attempt (fun () =>
                  let ev := reify_var s w in
                  let (ef, ea) := split_app ev in
                  if Constr.equal ef (s.(heads).(r_NVarE))
                  then Some (k, Array.get ea 0, Array.get ea 1, Array.get ea 2, kw, w, it)
                  else None)
                  (fun _ => None) with
          | Some x => (nfs, x :: vfs)
          | None =>
              (* a variable's term kept as a term: it may be shown
                 materialised, [subst r (tv K v)] ([rb_mvar], for
                 [SingleNames.var_show]); noted here, where it is
                 looked at anyway, not where it is materialised, once
                 per entry *)
              (bt.(rb_mvar) := true);
              match var_node u with
              | Some (nd, q) =>
                  (* [q : u = nd] at the type of [u], its sides *)
                  let (_, qa) := split_app (Constr.type q) in
                  (nest nfs k it nd (Some (Array.get qa 0, Array.get qa 1, Array.get qa 2, q)), vfs)
              | None => (nfs, vfs)
              end
          end
      | None =>
      match as_node_rd cs term vr sub lw sbody u with
      | Some nd => (nest nfs k it nd None, vfs)
      | None => (nfs, vfs)
      end
      end in
  let rec rounds k0 acc :=
    let sz := (s.(terms)).(size) in
    if Int.ge k0 sz then acc else
    let items := List.skipn k0 (List.rev ((s.(terms)).(items))) in
    let acc := List.fold_left one acc (List.combine (List.init (Int.sub sz k0) (fun k => Int.add k0 k)) items) in
    rounds sz acc in
  let (nfs, vfs) := rounds 0 ([], []) in
  let en := finish s ty in
  (* nested substitutions: their terms, which contain one another, are
     shared in the proofs ([term_sharing]) *)
  let (abst, close, en) :=
    match nfs with
    | [] => ((fun c => c), (fun c => c), en)
    | _ => let (vts, abst, close) := term_sharing (en.(e_terms)) in
           let pt := raw_ty ty in
           (abst, close, { en with e_te := list_of pt vts; e_tt := btree pt vts })
    end in
  let nfs := List.map (fun (k, k', ce, kc, mc, c, u', itm, pq) =>
                (k, k', ce, kc, mc, abst c, abst u', abst itm,
                 (match pq with Some (ty, l, r, q) => Some (abst ty, abst l, abst r, abst q) | None => None end))) nfs in
  let vfs := List.map (fun (k, h, o, i, kw, w, itm) => (k, h, o, i, kw, w, abst itm)) vfs in
  let ns := en.(e_ns) in
  let nt := nat_lit ns (en.(e_nt)) in
  let nb := nat_lit ns (en.(e_nb)) in
  let l := en.(e_l) in
  let defs := en.(e_defs) in
  let nfty := constr:((N * (N * aexpN))%type) in
  let vfty := constr:((N * (lexp * (option N * N)))%type) in
  let (pnn, pna, pvl, pln, poi) := (constr:(@pair N (N * aexpN)), constr:(@pair N aexpN),
                                    constr:(@pair N (lexp * (option N * N))), constr:(@pair lexp (option N * N)),
                                    constr:(@pair (option N) N)) in
  let nfi := List.map (fun (k, k', ce, _, _, _, _, _, _) => app pnn [n_lit k; app pna [n_lit k'; ce]]) nfs in
  let vfi := List.map (fun (k, h, o, i, _, _, _) => app pvl [n_lit k; app pln [h; app poi [o; i]]]) vfs in
  (* the lists with their tails, shared with the facts' proofs *)
  let tails ty xs :=
    List.fold_right (fun x acc => match acc with
                                  | t :: _ => app constr:(@cons) [ty; x; t] :: acc
                                  | [] => [] end) xs [app constr:(@nil) [ty]] in
  let (ntl, vtl) := (tails nfty nfi, tails vfty vfi) in
  let (nfc, vfc) := (List.hd ntl, List.hd vtl) in
  let fuel := nat_lit ns (List.length nfs) in
  let ce := '(aconvn $nfc $vfc $fuel $e) in
  let terms := en.(e_terms) in
  let (le, te, ae, hl) := (en.(e_le), en.(e_te), en.(e_ae), en.(e_hl)) in
  let (lt, tt, ie, it) := (en.(e_lt), en.(e_tt), en.(e_ie), en.(e_it)) in
  let rty := '(radj $pt) in
  let atoms := Array.to_list (en.(e_atoms)) in
  (* the facts the conversion uses: [hv] for the variables, [hn at_] for
     the nested substitutions *)
  (* the facts, one [vf_cons] / [nf_cons] each, every tail of the list
     and the tables bound once ([with_tails]): passed to each fact, the
     kernel would type the term table once per fact *)
  let hv :=
    with_tails [(constr:(braun label), lt); ('(braun $pt), tt)] vfty vfi (fun lr sv =>
      let (lt, tt) := (sv 0, sv 1) in
      let rec go i fs :=
        match fs with
        | [] => app constr:(@vf_nil) [term; vr; lt; tt; it]
        | (k, h, o, i', kw, w, itm) :: fs =>
            app constr:(@vf_cons) [term; vr; sub; lw; lt; tt; it; n_lit k; h; o; i'; kw; w; lr (Int.add i 1);
              refl '(option $pt) (app constr:(@Some) [pt; itm]);
              refl constr:(rvar) (app constr:(@var_raw) [kw; w]); go (Int.add i 1) fs]
        end in
      go 0 vfs) in
  let hn at_ :=
    with_tails [(constr:(braun label), lt); ('(braun $pt), tt); ('(braun (radj $pt)), at_)] nfty nfi (fun lr sv =>
      let (lt, tt, at_) := (sv 0, sv 1, sv 2) in
      let rec go i fs :=
        match fs with
        | [] => app constr:(@nf_nil) [term; sub; lt; tt; it; at_]
        | (k, k', ce, kc, mc, c, u', itm, pq) :: fs =>
            (* the term is the chain: by conversion, or by the reading's
               proof [q : u = nd] *)
            let h3 := match pq with
                      | None => refl '(option $pt) (app constr:(@Some) [pt; itm])
                      | Some (tmc, ql, qr, q) =>
                          let (_, ia) := split_app itm in
                          let some_at := Constr.Unsafe.make (Constr.Unsafe.Lambda
                                           (Constr.Binder.unsafe_make None Constr.Binder.Relevant tmc)
                                           (app constr:(@Some) [pt; app constr:(@existT) [Array.get ia 0; Array.get ia 1; mc; Constr.Unsafe.make (Constr.Unsafe.Rel 1)]])) in
                          app constr:(@f_equal) [tmc; '(option $pt); some_at; ql; qr; q]
                      end in
            app constr:(@nf_cons) [term; vr; sub; lw; lt; tt; it; at_; ce; kc; mc; c; u'; n_lit k; n_lit k'; lr (Int.add i 1);
                   refl rty (app constr:(@adj_raw) [ty; kc; mc; app constr:(@fch_comp) [ty; kc; mc; c]]);
                   refl '(option $pt) (app constr:(@Some) [pt; raw_term ty kc u']);
                   h3; go (Int.add i 1) fs]
        end in
      go 0 nfs) in
  (* the conversion's facts at an atom environment *)
  let facts at_ := [hn at_; hv] in
  (* materialising what is shown: whether [safeN] holds (computed), with
     its proof; the rendering as data, and as Gallina materialised *)
  let msub kk mm rc uc := match sbody with
    | Some body => Constr.Unsafe.substnl [uc; rc; mm; kk] 0 body
    | None => app cs [term; vr; sub; lw; kk; mm; rc; uc] end in
  let dkc := mk_dk () in
  let safe_of shd root :=
      let lhs := '(safeN (N.of_nat $nt) (N.of_nat $nb) $shd $root) in
      if Constr.equal (Std.eval_vm None lhs) constr:(true) then Some (vm_eq constr:(bool) lhs constr:(true)) else None in
  (* each definition and the root converted once; the [share]s and the
     chain over them rebuilt around them *)
  let mat_rd (rdd : rendered) : rendered :=
      let cv c := dconv dkc msub true c in
      let k := rdd.(rd_k) in
      let defs := Array.map cv (rdd.(rd_defs)) in
      let sufs := Array.copy (rdd.(rd_sufs)) in
      Array.set sufs k (cv (Array.get sufs k));
      let rec nest i :=
        if Int.lt i 0 then () else
        let (f, a) := split_app (Array.get (rdd.(rd_sufs)) i) in
        let b := match Constr.Unsafe.kind (Array.get a 6) with Constr.Unsafe.Lambda b _ => b | _ => Control.throw Not_found end in
        Array.set sufs i (app f [Array.get a 0; Array.get a 1; Array.get a 2; Array.get a 3; Array.get a 4; Array.get defs i;
                                 Constr.Unsafe.make (Constr.Unsafe.Lambda b (Array.get sufs (Int.add i 1)))]);
        nest (Int.sub i 1) in
      nest (Int.sub k 1);
      let rec chain c i :=
        let (f, a) := split_app c in
        if Int.equal i k then app f [Array.get a 0; Array.get a 1; Array.get a 2; Array.get sufs k]
        else match Constr.Unsafe.kind (Array.get a 6) with
             | Constr.Unsafe.Lambda b body =>
                 app f [Array.get a 0; Array.get a 1; Array.get a 2; Array.get a 3; Array.get a 4; Array.get defs i;
                        Constr.Unsafe.make (Constr.Unsafe.Lambda b (chain body (Int.add i 1)))]
             | _ => Control.throw Not_found
             end in
      { rdd with rd_defs := defs; rd_sufs := sufs; rd_term := Array.get sufs 0; rd_chain := chain (rdd.(rd_chain)) 0 } in
  let braun_rty := '(braun (radj $pt)) in
  let at0 := btree rty atoms in
  let srel_m := '(fun (Ae' : braun (radj $pt)) (z : radj $pt) (d : aexpN) =>
                    forall v, drel (lawbase $vr $sub) (rapply (aedenB $lt $tt Ae' $it d) v) (rapply z v)) in
  (* a proof of [p] at the materialised rendering [rd] of [rdd], from
     the lemma [q] (a [_mat] one) at the shared variables [rs]: [q] is
     applied to the atoms' environment, its equalities, [pre], the conversion's
     facts, the shared variables related to the shown definitions (one
     [def_rel] each), the new atom environment, and the root's data *)
  let mat_proof (kk : constr) (p : constr) (rdd : rendered) (rd : rendered) (sh : shown) (q : constr) (pre : constr list) :=
      let hn0 := hn at0 in
      share_proof ty kk m p rd (fun rs hs root_l =>
        let k := rdd.(rd_k) in
        let rels := List.init k (fun j => rel (Int.mul 2 (Int.add j 1))) in
        let data_def i := Constr.Unsafe.liftn (Int.mul 2 (Int.sub k i)) 1
                            (Constr.Unsafe.substnl rels 0 (Array.get (rdd.(rd_defs)) i)) in
        let rootd := Constr.Unsafe.substnl rels 0 (Array.get (rdd.(rd_sufs)) k) in
        let hrel := List.mapi (fun i zh => let (z, h) := zh in let (kn, km) := Array.get (rdd.(rd_kl)) i in
                      app constr:(@def_rel) [term; vr; sub; kn; km; data_def i; z; h]) (List.combine rs hs) in
        let at' := btree rty (List.append atoms rs) in
        let hs' := forall2_proof rty constr:(aexpN) (app srel_m [at']) rs (sh.(sh_l)) hrel in
        app q (List.concat [[at0; refl constr:(braun label) lt; refl '(braun $pt) tt; refl constr:(braun nat) it; refl braun_rty at0];
                            pre;
                            [hn0; hv; list_of rty rs; at'; refl braun_rty at'; hs'; app constr:(@adj_raw) [ty; kk; m; root_l];
                             app constr:(@mat_rel_a) [term; vr; sub; kk; m; rootd]]])) in
  (* the nodes with adjustment [a] rewritten to ones with [a'], given
     [pf] relating them (the law's [sl_rel]); when [a'] is the identity, to
     their terms ([sl_id]) *)
  let is_id c := let (f, _) := split_app c in Constr.equal f constr:(@identity) in
  (* the node's own substitution, for the rewritten node: the law's, or
     the family's *)
  let nsub :=
    if fam then
      let (tf, ts, fl) := (Array.get na 4, Array.get na 5, Array.get na 6) in
      match rb_sub_body bt tf ts with
      | Some body => fun kk mm rc uc => Constr.Unsafe.substnl [uc; rc; mm; kk] 0 body
      | None => fun kk mm rc uc => app constr:(@fsubst) [term; vr; sub; lw; tf; ts; fl; kk; mm; rc; uc]
      end
    else msub in
  let node_rewrite a' pf :=
      let hid := fresh @H in
      assert_by hid '(forall v : var $n, drel (lawbase $vr $sub) (rapply (adj_raw $a) (var_raw v)) (rapply (adj_raw $a') (var_raw v)))
        (fun () => Std.exact_no_check (close pf));
      let eid := fresh @E in
      let hh := Control.hyp hid in
      (if fam then
         let (tf, ts, fl) := (Array.get na 4, Array.get na 5, Array.get na 6) in
         if is_id a' then
           assert_by eid '(forall t, @fsubst $term $vr $sub $lw $tf $ts $fl $n $m $a t = t)
             (fun () => Std.exact_no_check '(fun t => eq_trans (@fsubst_rel $term $vr $sub $lw $tf $ts $fl $n $m $a $a' $hh t)
                                                       (@fnode_id $term $vr $sub $lw $tf $ts $fl $n t)))
         else
           assert_by eid '(forall t, @fsubst $term $vr $sub $lw $tf $ts $fl $n $m $a t = @fsubst $term $vr $sub $lw $tf $ts $fl $n $m $a' t)
             (fun () => Std.exact_no_check '(@fsubst_rel $term $vr $sub $lw $tf $ts $fl $n $m $a $a' $hh))
       else if is_id a' then
         assert_by eid '(forall t, @csubst $term $vr $sub $lw $n $m $a t = t)
           (fun () => Std.exact_no_check '(fun t => eq_trans (@csubst_rel $term $vr $sub $lw $n $m $a $a' $hh t)
                                                     (@node_id $term $vr $sub $lw $n t)))
       else
         assert_by eid '(forall t, @csubst $term $vr $sub $lw $n $m $a t = @csubst $term $vr $sub $lw $n $m $a' t)
           (fun () => Std.exact_no_check '(@csubst_rel $term $vr $sub $lw $n $m $a $a' $hh)));
      Std.clear [hid];
      List.iter (fun v =>
        let t := node_tm (v.(v_node)) in
        let z := if is_id a' then t else nsub n m a' t in
        push_view bt v z (app (Control.hyp eid) [t])) grp;
      bt.(rb_hyps) := eid :: bt.(rb_hyps) in
  (* a node on a variable rewritten to the term [ux] with the payload
     [b] ([sl_res]); to [ux] itself when [b] is the identity ([sl_id]) *)
  let term_rewrite b kx ux v pf :=
      let pf := close pf in
      let nt := app constr:(@node_term) [term; vr; sub; lw; n; m; a; v; kx; ux; b; pf] in
      if is_id b then
        push_view bt v0 ux '(eq_trans $nt (@node_id $term $vr $sub $lw $kx $ux))
      else push_view bt v0 (msub kx m b ux) nt in
  (* the arguments the node's lemmas share: the law, the facts, the
     environments, the conversion's fuel and the reified adjustment *)
  let glue g := app g [vr; sub; nfc; vfc; le; te; ae; ie; lt; tt; it; fuel; e; l] in
  (* the node's adjustment: [shc] its normal form's computation, [adj_p]
     the statement *)
  let adj_path_mat shc adj_p sh :=
      let (shd, root) := (sh.(sh_c), sh.(sh_root)) in
      match safe_of shd root with
      | None => Control.zero Not_found
      | Some hm =>
          let rdd := render_shown en ty '(adj $ty $n $m) sh true in
          let rd := mat_rd rdd in
          let a' := rd.(rd_term) in
          (* already as shown: nothing to do (not a failure, which would
             show it again without materialising) *)
          if (if Constr.equal a a' then Bool.neg (is_id a') else false) then () else
          let q := app (glue '(@g_adj_mat $term)) [defs; shd; root; n; hl; show_check shc sh; hm] in
          node_rewrite a' (mat_proof n adj_p rdd rd sh q [defs_hd en ty at0 atoms])
      end in
  let adj_path () :=
      let shc := '(hshowDN (order_of $l) $nt $nb $defs $ce) in
      let adj_p := '(fun y : adj $ty $n $m => forall v : var $n, drel (lawbase $vr $sub) (rapply (adj_raw $a) (var_raw v)) (rapply (adj_raw y) (var_raw v))) in
      match vm_show shc with
      | Some sh => attempt (fun () => adj_path_mat shc adj_p sh) (fun _ =>
          let rd := render_shown en ty '(adj $ty $n $m) sh false in
          let a' := rd.(rd_term) in
          (if (if Constr.equal a a' then Bool.neg (is_id a') else false) then Control.zero Not_found else ());
          let q := app (glue '(@g_adj $term)) [defs; sh.(sh_c); sh.(sh_root); n; hl; show_check shc sh] in
          node_rewrite a' (shown_proof en ty n m adj_p rd sh q facts (fun at_ ats => [defs_hd en ty at_ ats]) [] (fun _ q' => q')))
      | None => Control.zero Not_found
      end in
  (* a node on a variable: the normal form followed from it, once *)
  let var_path v eh eo i :=
      let ld := look_defs en in
      let look := '(hlook_showDN (order_of $l) $nt $nb $ld $ce $eh $eo $i) in
      let lem g := app (glue g) [eh; eo; i; ld] in
      match vm_vshow look with
      | Some (SVar h' o' j, res) =>
          let (w, pf) := look_var en ty m look res h' o' j (lem '(@g_var_var $term)) facts in
          push_view bt v0 '($vr $m $w) (app constr:(@node_var) [term; vr; sub; lw; n; m; a; v; w; close pf])
      | Some (STerm u sh, res) =>
          let p x kx := '(fun y : adj $ty $kx $m => drel (lawbase $vr $sub) (rapply (adj_raw $a) (var_raw $v)) (inr ($x, adj_raw y))) in
          match safe_of (sh.(sh_c)) (sh.(sh_root)) with
          | Some hm =>
              (* the payload shown materialised ([term_rel], [mat_rel]) *)
              let x := List.nth terms (int_of_n u) in
              let (kx, ux) := term_parts x in
              let rdd := render_shown en ty '(adj $ty $kx $m) sh true in
              let rd := mat_rd rdd in
              let q := app (lem '(@g_var_term_mat $term)) [u; sh.(sh_c); sh.(sh_root); x; hl; vm_eq constr:(option vshowN) look res; hm] in
              term_rewrite (rd.(rd_term)) kx ux v
                (mat_proof kx (p x kx) rdd rd sh q [refl '(option $pt) (app constr:(@Some) [pt; x]); dfact en ty at0 atoms])
          | None =>
              let (kx, ux, b, pf) := look_term en ty m look res u sh (lem '(@g_var_term $term)) facts p in
              term_rewrite b kx ux v pf
          end
      | Some (SLook g og j sh, res) =>
          let shs := List.mapi (fun i d => (Int.add (en.(e_nb)) i, d)) (sh.(sh_l)) in
          let hres := vm_eq constr:(option vshowN) look res in
          let render dat :=
            let (rd, _) := render_all ty ns (en.(e_labs)) (en.(e_inds)) (en.(e_atoms)) (en.(e_nb)) shs [(sh.(sh_root), None, m)]
                             (given_scopes (Array.of_list terms)) (given_terms (Array.of_list terms)) dat in rd in
          let p k w := '(fun y : adj $ty $k $m => drel (lawbase $vr $sub) (rapply (adj_raw $a) (var_raw $v)) (rapply (adj_raw y) (var_raw $w))) in
          let (k, b, w, pf) :=
            match safe_of (sh.(sh_c)) (sh.(sh_root)) with
            | Some hm =>
                (* the rest shown materialised ([look_rel], [mat_rel]) *)
                let rdd := render true in
                let rd := mat_rd rdd in
                let k := rd.(rd_n) in
                let w := mk_var (en.(e_labs)) (en.(e_inds)) ns k g og j in
                let q := app (lem '(@g_var_look_mat $term)) [g; og; j; sh.(sh_c); sh.(sh_root); hl; hres; hm] in
                (k, rd.(rd_term), w, mat_proof k (p k w) rdd rd sh q [dfact en ty at0 atoms])
            | None =>
                let rd := render false in
                let k := rd.(rd_n) in
                let w := mk_var (en.(e_labs)) (en.(e_inds)) ns k g og j in
                let q := app (lem '(@g_var_look $term)) [g; og; j; sh.(sh_c); sh.(sh_root); hl; hres] in
                (k, rd.(rd_term), w, shown_proof en ty k m (p k w) rd sh q facts (fun at_ ats => [dfact en ty at_ ats]) [] (fun _ q' => q'))
            end in
          push_view bt v0 (msub k m b (app vr [k; w])) (app constr:(@node_look) [term; vr; sub; lw; n; m; k; a; v; b; w; close pf])
      | None => Control.zero Not_found
      end in
  match vv with
  | Some (v, eh, eo, i) => attempt (fun () => var_path v eh eo i) (fun _ => match (nfs, vfs) with ([], []) => Control.zero Not_found | _ => adj_path () end)
  | None => adj_path ()
  end.

(** ** The passes *)

(** [f c], once, for each of [cs]; a failure is ignored. *)
Ltac2 each (f : 'a -> unit) (cs : 'a list) : unit :=
  List.iter (fun c => match Control.case (fun () => Control.once (fun () => f c)) with _ => () end) cs.

(** The adjustment of a node. *)
Ltac2 node_adj (c : constr) : constr := let (_, na) := split_app c in Array.get na (Int.add (node_off c) 2).

(** A node of the goal, read as itself. *)
Ltac2 self_view (c : constr) : view := { v_occ := c; v_as := c; v_node := c; v_pf := None; v_ty := constr:(True); v_repl := false; v_next := None; v_copy := false }.

(** [c] read: a node, or what the reader makes of it (the reader tests
    heads first and closedness after, so that a traversal stays linear). *)
Ltac2 read_at (cs : constr * constr) (rd : reader) (c : constr) : view option :=
  if is_node_in cs c then (if Constr.Unsafe.is_closed c then Some (self_view c) else None) else rd c.

(** [w], read from [v]'s term, is a substitution of the same law: the
    two are a chain. *)
Ltac2 chainable (v : view) (w : view) : bool :=
  if (if v.(v_repl) then true else w.(v_repl)) then false else
  let (f, a) := split_app (v.(v_node)) in
  let (g, b) := split_app (w.(v_node)) in
  if Bool.neg (Constr.equal f g) then false else
  if Bool.neg (Int.equal (Array.length a) (Array.length b)) then false else
  let li := if Int.equal (node_off (v.(v_node))) 7 then 6 else 3 in
  Constr.equal (Array.get a li) (Array.get b li).

(** A chain of views, outermost first, as one: [t [a₁] … [aₙ]] is
    [t [aₙ ∘ … ∘ a₁]] ([fch_fuse]), the views' own proofs taken through
    the nodes around them. *)
Ltac2 fuse_views (vs : view list) : view :=
  match vs with
  | [v] => v
  | [] => Control.throw Not_found
  | top :: _ =>
      let x := top.(v_node) in
      let (_, na) := split_app x in
      let o := node_off x in
      let fam := Int.equal o 7 in
      let m := Array.get na (Int.add o 1) in
      let term := Array.get na 0 in
      let rv := List.rev vs in
      let inner := List.hd rv in
      let t0 := node_tm (inner.(v_node)) in
      let n0 := let (_, ia) := split_app (inner.(v_node)) in Array.get ia o in
      (* the nodes nested as written ([xs]), and [occ = xs] when some
         view has a proof *)
      let rec nest l :=
        match l with
        | [] => (t0, None)
        | v :: l =>
            let (inner_x, e) := nest l in
            let nd := v.(v_node) in
            let (_, va) := split_app nd in
            let xi := node_with nd (Array.get va o) (Array.get va (Int.add o 1)) (Array.get va (Int.add o 2)) inner_x in
            let fe := match e with
              | None => None
              | Some e =>
                  let inner_occ := node_tm nd in
                  let aty := match l with w :: _ => node_ty (w.(v_node)) | [] => node_ty nd end in
                  let fn := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make None Constr.Binder.Relevant aty)
                              (node_with nd (Array.get va o) (Array.get va (Int.add o 1)) (Array.get va (Int.add o 2)) (rel 1))) in
                  Some (app constr:(@f_equal) [aty; node_ty nd; fn; inner_occ; inner_x; e])
              end in
            let e' := match v.(v_pf), fe with
              | None, None => None
              | Some q, None => Some q
              | None, Some f => Some f
              | Some q, Some f => Some (app constr:(@eq_trans) [node_ty nd; v.(v_occ); nd; xi; q; f])
              end in
            (xi, e')
        end in
      let (xs, e) := nest vs in
      (* innermost first, as [fch] takes them *)
      let ch := List.map (fun v => let (_, va) := split_app (v.(v_node)) in
                                   (Array.get va o, Array.get va (Int.add o 1), Array.get va (Int.add o 2))) rv in
      let rec build l :=
        match l with
        | [(nn, mm, aa)] => (app constr:(@FOne) [term; nn; mm; aa], aa)
        | (nn, kk, aa) :: rest =>
            let (r, c) := build rest in
            (app constr:(@FCons) [term; nn; kk; m; aa; r], app constr:(@compose) [term; nn; kk; m; c; aa])
        | [] => Control.throw Not_found
        end in
      let (l, ac) := build ch in
      let pre := List.firstn o (Array.to_list na) in
      let fz := if fam then app constr:(@ffch_fuse) (List.append pre [n0; m; l; t0])
                else app constr:(@fch_fuse) (List.append pre [n0; m; l; t0]) in
      let fused := node_with x n0 m ac t0 in
      let ty := node_ty x in
      (* with no proof but conversion, the proof starts from [xs] *)
      let (pf, st) := match e with
                | None => (fz, xs)
                | Some e => (app constr:(@eq_trans) [ty; top.(v_occ); xs; fused; e; fz], top.(v_occ))
                end in
      { v_occ := top.(v_occ); v_as := st; v_node := fused; v_pf := Some pf; v_ty := ty; v_repl := false; v_next := None; v_copy := top.(v_copy) }
  end.

Ltac2 Type item := [ INode (view) | IAdj (constr) | ICopy (constr) ].

(** The substitutions and adjustments of [c] not inside an adjustment,
    each substitution read once (a chain as one): inside one, only its
    term is looked in. *)
Ltac2 rec outer_v (li : inductive list) (cs : constr * constr) (hs : heads) (rd : reader) (c : constr) (acc : item list) : item list :=
  if is_lit li c then acc else
  match read_at cs rd c with
  | Some v => outer_from li cs hs rd v acc
  | None =>
      if (if is_adj_head_in hs c then Constr.Unsafe.is_closed c else false) then
        (if List.exist (fun it => match it with IAdj d => Constr.equal c d | _ => false end) acc then acc else IAdj c :: acc)
      else
        let r := { contents := acc } in
        Constr.Unsafe.iter (fun x => r.(contents) := outer_v li cs hs rd x (r.(contents))) c;
        r.(contents)
  end
with outer_from (li : inductive list) (cs : constr * constr) (hs : heads) (rd : reader) (v : view) (acc : item list) : item list :=
  let acc := if v.(v_copy) then ICopy (v.(v_occ)) :: acc else acc in
  let seen := List.exist (fun it => match it with INode w => Constr.equal (w.(v_occ)) (v.(v_occ)) | _ => false end) acc in
  if seen then acc else
  if v.(v_repl) then INode v :: acc else
  (* the chain from [v], outermost first, and what is under it *)
  let rec coll v vs :=
    let t := node_tm (v.(v_node)) in
    (* what is under [v]: as the reader gave it with [v], or read *)
    match (match v.(v_next) with Some w => Some w | None => if is_lit li t then None else read_at cs rd t end) with
    | Some w => if chainable v w then coll w (v :: vs) else (List.rev (v :: vs), Some w, t)
    | None => (List.rev (v :: vs), None, t)
    end in
  let (vs, next, t) := coll v [] in
  let acc := INode (fuse_views vs) :: acc in
  match next with
  | Some w => outer_from li cs hs rd w acc
  | None => outer_v li cs hs rd t acc
  end.

(** [h : a = b], rewritten in each view of [grp] (nodes [csubst L a t]
    alike but for [t]). *)
Ltac2 node_rw (bt : rb) (grp : view list) (b : constr) (h : constr) : unit :=
  let node := (List.hd grp).(v_node) in
  let (_, na) := split_app node in
  let o := node_off node in
  let (term, vr, sub, lw, n, m, a) :=
    (Array.get na 0, Array.get na 1, Array.get na 2, Array.get na 3, Array.get na o, Array.get na (Int.add o 1),
     Array.get na (Int.add o 2)) in
  let eid := fresh @E in
  (if Int.equal o 7 then
     let (tf, ts, fl) := (Array.get na 4, Array.get na 5, Array.get na 6) in
     assert_by eid '(forall t, @fsubst $term $vr $sub $lw $tf $ts $fl $n $m $a t = @fsubst $term $vr $sub $lw $tf $ts $fl $n $m $b t)
       (fun () => Std.exact_no_check
          (app '(fun (h0 : $a = $b) t => f_equal (fun x => @fsubst $term $vr $sub $lw $tf $ts $fl $n $m x t) h0) [h]))
   else
     assert_by eid '(forall t, @csubst $term $vr $sub $lw $n $m $a t = @csubst $term $vr $sub $lw $n $m $b t)
       (fun () => Std.exact_no_check
          (app '(fun (h0 : $a = $b) t => f_equal (fun x => @csubst $term $vr $sub $lw $n $m x t) h0) [h])));
  let cache := new_sub_cache (bt.(rb_render)) in
  List.iter (fun v =>
    let t := node_tm (v.(v_node)) in
    push_view bt v (node_to_sub cache (node_with node n m b t)) (app (Control.hyp eid) [t])) grp;
  bt.(rb_hyps) := eid :: bt.(rb_hyps).

(** A node on a variable written out. *)
Ltac2 is_var_node (c : constr) : bool :=
  if Int.equal (node_off c) 7 then false else
  let (_, na) := split_app c in
  match var_term (var_heads (Array.get na 1)) (Array.get na 7) with Some _ => true | None => false end.

(** A node but for its term: the views alike in it are normalised
    together. *)
Ltac2 node_key (c : constr) : constr :=
  let (f, a) := split_app c in app f (List.firstn (Int.sub (Array.length a) 1) (Array.to_list a)).

(** Pass 1: the substitutions read ([rd] for a syntax's), each chain
    fused; each node's adjustment, with its nested substitutions and its
    variables converted to payloads and look-ups, normalised, and a node
    on a variable evaluated (the normal form followed from the variable);
    each other adjustment normalised.  Nodes on variables go first, each
    on its own; the others in groups of one node but for the term.  Each
    substitution is rewritten from its form in the goal, its reading's
    proof composed with the normal form's; one read with a proof but
    already normal is rewritten to its node, as the user's substitution.
    Whether a variable's term was kept as a term in an entry, which may
    then be shown materialised ([rb_mvar]). *)
Ltac2 names_norm_with (rd : reader) (r : render) : bool :=
  let cs := node_heads () in
  let items := phase "read" (fun () => List.rev (outer_v (lit_inds ()) cs (adj_heads ()) rd (Control.goal ()) [])) in
  let views := List.flat_map (fun it => match it with INode v => [v] | _ => [] end) items in
  let adjs := List.flat_map (fun it => match it with IAdj a => [a] | _ => [] end) items in
  let copies := List.flat_map (fun it => match it with ICopy c => [c] | _ => [] end) items in
  let (repls, views) := List.partition (fun v => v.(v_repl)) views in
  (* the universe constraints the lemmas on each family need, once *)
  let fams := List.fold_left (fun acc v => let t := Array.get (snd (split_app (v.(v_node)))) 0 in
                                if List.exist (Constr.equal t) acc then acc else t :: acc) [] views in
  phase "univs" (fun () => List.iter univs_node fams);
  let bt := new_rb r in
  bt.(rb_copies) := copies;
  List.iter (fun v =>
    rb_push_as bt (v.(v_occ)) (v.(v_as)) (v.(v_ty)) (v.(v_node))
      (match v.(v_pf) with Some p => p | None => app constr:(@eq_refl) [v.(v_ty); v.(v_node)] end)) repls;
  let (vs, xs) := List.partition (fun v => is_var_node (v.(v_node))) views in
  (* the others grouped by their node but for the term *)
  let groups := List.fold_left (fun acc v =>
                  let k := node_key (v.(v_node)) in
                  let rec ins l := match l with
                    | [] => [(k, [v])]
                    | (k', g) :: l => if Constr.equal k k' then (k', v :: g) :: l else (k', g) :: ins l end in
                  ins acc) [] xs in
  let groups := List.map (fun (_, g) => List.rev g) groups in
  let run grp :=
    let (e0, h0) := (bt.(rb_eqs), bt.(rb_hyps)) in
    let undo () := bt.(rb_eqs) := e0; bt.(rb_hyps) := h0 in
    attempt (fun () =>
      attempt (fun () => conv_one bt rd grp)
        (fun _ => undo (); let _ := show_adj_with (node_rw bt grp) (node_adj ((List.hd grp).(v_node))) in ()))
      (fun e => undo (); Control.zero e) in
  phase "vars" (fun () => each (fun v => run [v]) vs);
  phase "groups" (fun () => each run groups);
  phase "adjs" (fun () => each (fun a => let _ := show_adj_with (rb_push bt a) a in ()) adjs);
  (* read with a proof, and normal already: as the node is *)
  let cache := new_sub_cache r in
  List.iter (fun v =>
    match v.(v_pf) with
    | Some p =>
        if List.exist (fun (l, _, _) => Constr.equal l (v.(v_occ))) (bt.(rb_eqs)) then ()
        else rb_push_as bt (v.(v_occ)) (v.(v_as)) (view_ty v) (node_to_sub cache (v.(v_node))) p
    | None => ()
    end) views;
  phase "flush" (fun () => rb_flush bt);
  bt.(rb_mvar).

Ltac2 names_norm () : unit := let _ := names_norm_with no_reader no_render in ().

(** ** The steps

    The [names] tactic ([SingleNames]), in one pass:
    1. reads a variable looked up through renamings, [rn_var r w] with
       [w] written out, as [apply_var r w] is read ([names_rn]): a
       short form's entry onto one becomes the entry looking [w] up
       through [r], and any other is rewritten to what the normal form
       of [r] sends [w] to, or, undecided, to [rn_var] of the rest on
       what the look-up has reached;
    2. normalises ([names_norm_with]), reading the goal's substitutions
       as nodes [csubst L a t] (and a family's [fsubst]) through the
       syntax's [reader], each with the proof the reading needs (none
       for a conversion; for a syntax of several sorts, a stack of
       substitutions read sorted, by the commuting laws); a chain of
       nodes is read as one
       ([fuse_views]); in each node's adjustment, the terms
       that are substitutions become payloads (a sort's variable at a
       renaming, [tv K (rn_var r v)], read as one by the reader, with
       its proof) and those that are variables look-ups, all the way
       down ([conv_one]); then a node on a variable [v] becomes what the
       normal form, followed from [v] (through the atoms' definitions),
       gives (a variable, a term with its payload, or a variable looked
       up through the rest), and any other node's adjustment, and any
       other adjustment, is normalised; in a node, payloads shown are
       rendered as substitutions, [u⟨| b ⟩] as [u [b]] ([MatShow]), and
       an adjustment shown as the identity goes; the rewrites are made
       together, in one traversal and one proof ([rewrite_many]);
    3. evaluates [apply_var a v] for variables the normal form of [a]
       renames or sends to a term ([names_apply]);
    4. writes the nodes back as the law's substitution, by conversion
       ([names_post]), then in the syntax's notations.
    Each step's results need nothing from the ones before: a payload's
    normal form is normal, and what a node on a variable becomes is a
    variable, or a node whose term is not one and whose adjustment is
    normal. *)
