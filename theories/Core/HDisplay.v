(** * Showing [HNorm]'s normal forms

    A normal form is a word whose values are absolute: read at the end
    of the word.  It is shown as an expression ([aexp]) that [names]
    renders as context forms, cell by cell:
    - an entry [h ↦ v] is an input entry with its absolute value over
      the rest of the word: [AInner h t rest];
    - a run of entries whose payload is the rest of the word after the
      run is the form [⟦ hᵢ := uᵢ ⟧] composed with the rest;
    - a weakening or an atom is composed with the rest of the word;
    - the empty word is the identity.
    A cell the expression refers to at least twice (as the rest of a
    word, or as a payload or a lookup) is shown once, as a shared
    definition, unless it is small; the others are shown in place.
    References to shared definitions are atoms numbered from [base].
    The work is linear in the number of cells.

    [HDisplaySound] proves that the expression means the word. *)

From Stdlib Require Import List PArith NArith Bool FMapPositive Arith.
From ShiftedNames.Core Require Import Label Normalise.
From ShiftedNames.Core Require HNorm.
Import ListNotations.
Import HNorm.

Section Display.

Variable T : st.

Definition cell (i : positive) : option (step * positive) := PositiveMap.find i (cells T).

(** ** How often each cell is referred to *)

Definition vrefs (v : val) : list positive := match v with VVar _ _ _ => [] | VTerm _ p => [p] | VLook _ _ _ x => [x] end.

(** The references of the cell [i]: its rest, and its value's, except a
    payload that is absorbed into a run ([grp], below). *)
Definition srefs (grp : PositiveMap.t positive) (i : positive) (s : step) (t : positive) : list positive :=
  t :: match s with
       | SE _ v => match v, PositiveMap.find i grp with VTerm _ q, Some q' => if Pos.eqb q q' then [] else vrefs v | _, _ => vrefs v end
       | _ => []
       end.

(** Each cell's references are followed once, when it is first met. *)
Fixpoint count (grp : PositiveMap.t positive) (fuel : nat) (todo : list positive) (c : PositiveMap.t nat) : PositiveMap.t nat :=
  match fuel with
  | 0 => c
  | S f =>
      match todo with
      | [] => c
      | i :: todo' =>
          match PositiveMap.find i c with
          | Some m => count grp f todo' (PositiveMap.add i (S m) c)
          | None =>
              let c' := PositiveMap.add i 1 c in
              match cell i with
              | Some (s, t) => count grp f (srefs grp i s t ++ todo') c'
              | None => count grp f todo' c'
              end
          end
      end
  end.

(** ** Runs of entries sharing the rest as payload

    A run of leading entries [hᵢ ↦ uᵢ⟨p⟩] whose payload is the cell [p]
    just after the run is the form [⟦ hᵢ := uᵢ ⟧] composed with [p].
    [groups] finds where such runs start, in one pass over the cells in
    order (a cell's rest has a smaller id); a run only goes through cells
    referred to once, so each cell is in at most one run.  References
    are counted again with the payloads of runs left out, as a run's form
    does not refer to its payload.  [lead_pay]
    reads the run off the cells, checking it. *)

Definition one (cnt : PositiveMap.t nat) (i : positive) : bool := match PositiveMap.find i cnt with Some 1 => true | _ => false end.

Fixpoint groups (cnt : PositiveMap.t nat) (fuel : nat) (c : positive) (g : PositiveMap.t positive) : PositiveMap.t positive :=
  match fuel with
  | 0 => g
  | S f =>
      let g' := match cell c with
                | Some (SE _ (VTerm _ q), t) =>
                    if Pos.eqb t q then PositiveMap.add c q g
                    else if one cnt t then
                      match PositiveMap.find t g with
                      | Some q' => if Pos.eqb q q' then PositiveMap.add c q g else g
                      | None => g
                      end
                    else g
                | _ => g
                end in
      groups cnt f (Pos.succ c) g'
  end.

Fixpoint lead_pay (fuel : nat) (j p : positive) : option (list (lexp * nat)) :=
  match fuel with
  | 0 => None
  | S f =>
      if Pos.eqb j p then Some []
      else match cell j with
           | Some (SE h (VTerm u q), t) => if Pos.eqb q p then option_map (cons (h, u)) (lead_pay f t p) else None
           | _ => None
           end
  end.

(** The form [⟦ hᵢ := uᵢ ⟧]: each term with the identity payload. *)
Definition sform (ts : list (lexp * nat)) : aexp :=
  fold_right (fun '(h, u) a => AInner h (TBindE u AId) a) AId ts.

(** ** Showing cells *)

Variable base : nat.
Variable shr : bool.
Variable cnt : PositiveMap.t nat.
Variable grp : PositiveMap.t positive.

(** What a cell shown before is shown as ([dmemo]), and the shared
    definitions, latest first, with their cells. *)
Record dstate := mk_dstate { dmemo : PositiveMap.t aexp; ddefs : list (positive * aexp); dn : nat }.

Definition dstart : dstate := mk_dstate (PositiveMap.empty _) [] 0.

(** Whether [d] has at most [n] nodes (looking at most that far). *)
Fixpoint small (n : nat) (d : aexp) : bool :=
  match n with
  | 0 => false
  | S n =>
      match d with
      | AId | AAtom _ => true
      | ACompose a b => small n a && small n b
      | AOuter _ a | ALift _ a => small n a
      | AInner _ (TVarE _ _ _) a => small n a
      | AInner _ _ _ => false
      end
  end.

(** A definition too small to be worth sharing: it is shown where it is
    used. *)
Definition trivial (d : aexp) : bool := small 3 d.

Definition acomp (r x : aexp) : aexp := match r with AId => x | _ => ACompose r x end.

Definition many (i : positive) : bool := match PositiveMap.find i cnt with Some (S (S _)) => true | _ => false end.

Fixpoint dref (fuel : nat) (i : positive) (D : dstate) {struct fuel} : option (aexp * dstate) :=
  match fuel with
  | 0 => None
  | S f =>
      match PositiveMap.find i (dmemo D) with
      | Some r => Some (r, D)
      | None =>
          match dbody f i D with
          | Some (d, D1) =>
              match PositiveMap.find i (dmemo D1) with
              | Some r => Some (r, D1)
              | None =>
                  if many i then
                    if shr && negb (trivial d) then
                      let r := AAtom (base + dn D1) in
                      Some (r, mk_dstate (PositiveMap.add i r (dmemo D1)) ((i, d) :: ddefs D1) (S (dn D1)))
                    else Some (d, mk_dstate (PositiveMap.add i d (dmemo D1)) (ddefs D1) (dn D1))
                  else Some (d, D1)
              end
          | None => None
          end
      end
  end
with dbody (fuel : nat) (i : positive) (D : dstate) {struct fuel} : option (aexp * dstate) :=
  match fuel with
  | 0 => None
  | S f =>
      match cell i with
      | None => Some (AId, D)
      | Some (SA a, t) => match dref f t D with Some (r, D1) => Some (acomp r (AAtom a), D1) | None => None end
      | Some (SW h, t) => match dref f t D with Some (r, D1) => Some (acomp r (AOuter h AId), D1) | None => None end
      | Some (SE h v, t) =>
          match match PositiveMap.find i grp with Some p => match lead_pay f i p with Some ((_ :: _) as ts) => Some (ts, p) | _ => None end | None => None end with
          | Some (ts, p) => match dref f p D with Some (r, D1) => Some (acomp r (sform ts), D1) | None => None end
          | None =>
              match dval f v D with
              | Some (tv, D1) => match dref f t D1 with Some (r, D2) => Some (AInner h tv r, D2) | None => None end
              | None => None
              end
          end
      end
  end
with dval (fuel : nat) (v : val) (D : dstate) {struct fuel} : option (texp * dstate) :=
  match fuel with
  | 0 => None
  | S f =>
      match v with
      | VVar g o j => Some (TVarE g o j, D)
      | VTerm u p => match dref f p D with Some (r, D1) => Some (TBindE u r, D1) | None => None end
      | VLook g o j x => match dref f x D with Some (r, D1) => Some (TLookE g o j r, D1) | None => None end
      end
  end.

End Display.

(** ** Compositions nested to the left, as [⨾] is read: [(a ⨾ b) ⨾ c] *)

Fixpoint lassoc (d : aexp) : aexp :=
  match d with
  | AId => AId
  | AAtom n => AAtom n
  | ACompose a b => lassoc_to a (lassoc b)
  | AOuter h a => AOuter h (lassoc a)
  | AInner h t a => AInner h (tlassoc t) (lassoc a)
  | ALift h a => ALift h (lassoc a)
  end
(** [lassoc_to d y] is [ACompose (lassoc d) y], renested. *)
with lassoc_to (d : aexp) (y : aexp) : aexp :=
  match d with
  | ACompose a b => lassoc_to a (lassoc_to b y)
  | AId => ACompose AId y
  | AAtom n => ACompose (AAtom n) y
  | AOuter h a => ACompose (AOuter h (lassoc a)) y
  | AInner h t a => ACompose (AInner h (tlassoc t) (lassoc a)) y
  | ALift h a => ACompose (ALift h (lassoc a)) y
  end
with tlassoc (t : texp) : texp :=
  match t with
  | TVarE h o i => TVarE h o i
  | TBindE u p => TBindE u (lassoc p)
  | TShiftE h t => TShiftE h (tlassoc t)
  | TLookE h o i a => TLookE h o i (lassoc a)
  end.

(** ** Lifts and renamings shown as such

    The word of a lift [⟦ h | a ⟧] is the entry [h ↦ h₀] in front of
    [a] and a weakening of [h] at its end, which [dbody] shows as an
    entry over a composition ending in [⟦ \ h ⟧].  The renderer shows a
    lift (or the renaming [⟦ x | Γ \ h | Γ[a] ⟧]) when the entry's rest
    is the weakening applied to the rest: [AOuter h a].  [unwk h d] is
    [d] with its last weakening on [h] taken off, every value read
    before it, when that is a matter of syntax: [d] means [unwk h d]
    followed by [⟦ \ h ⟧].  It is tried only on small expressions, so
    the pass stays linear. *)

Section Lifts.

Variable F : order.

(** A composite of weakenings only, and their labels. *)
Fixpoint wks (d : aexp) : option (list lexp) :=
  match d with
  | AId => Some []
  | AOuter h b => option_map (cons h) (wks b)
  | ACompose a b =>
      match wks a, wks b with
      | Some l1, Some l2 => Some (l1 ++ l2)
      | _, _ => None
      end
  | _ => None
  end.

(** A variable seen past a weakening of [h]. *)
Definition untvv (h : lexp) (t : texp) : option texp :=
  match t with
  | TVarE g o j =>
      if lexp_eqb g h then match j with 0 => None | S j' => Some (TVarE g o j') end
      else if HNorm.kd F g h then Some (TVarE g o j) else None
  | _ => None
  end.

(** [d] that a weakening of [h] after it can be moved before: [d],
    seen past it, when it has only steps on labels known distinct from
    [h] and entries onto variables. *)
Fixpoint cpast (h : lexp) (d : aexp) : option aexp :=
  match d with
  | AId => Some AId
  | AOuter g a => if HNorm.kd F g h then option_map (AOuter g) (cpast h a) else None
  | AInner g t a =>
      if HNorm.kd F g h then
        match untvv h t, cpast h a with
        | Some t', Some a' => Some (AInner g t' a')
        | _, _ => None
        end
      else None
  | ACompose a b =>
      match cpast h a, cpast h b with
      | Some a', Some b' => Some (ACompose a' b')
      | _, _ => None
      end
  | _ => None
  end.

(** [unwk h d]: see above; a weakening of [h] before steps that do not
    touch [h] is moved after them ([cpast]). *)
Fixpoint unwk (h : lexp) (d : aexp) : option aexp :=
  match d with
  | AOuter g b =>
      if lexp_eqb g h then Some b
      else if HNorm.kd F g h then option_map (AOuter g) (unwk h b) else None
  | ACompose x y =>
      match unwk h x with
      | Some AId => Some y
      | Some x' => Some (ACompose x' y)
      | None =>
          match cpast h x with
          | Some x' => option_map (fun y' => match y' with AId => x' | _ => ACompose x' y' end) (unwk h y)
          | None => None
          end
      end
  | AInner g t b =>
      match untv h t with
      | Some t' => option_map (AInner g t') (unwk h b)
      | None => None
      end
  | _ => None
  end
with untv (h : lexp) (t : texp) : option texp :=
  match t with
  | TVarE g o j =>
      if lexp_eqb g h then match j with 0 => None | S j' => Some (TVarE g o j') end
      else if HNorm.kd F g h then Some (TVarE g o j) else None
  | TBindE u p => option_map (TBindE u) (unwk h p)
  | TLookE g o j p => option_map (TLookE g o j) (unwk h p)
  | TShiftE _ _ => None
  end.

(** At most [n] nodes, looking at most that far. *)
Fixpoint asmall (n : nat) (d : aexp) : bool :=
  match n with
  | 0 => false
  | S n =>
      match d with
      | AId | AAtom _ => true
      | ACompose a b => asmall n a && asmall n b
      | AOuter _ a | ALift _ a => asmall n a
      | AInner _ t a => tsmall n t && asmall n a
      end
  end
with tsmall (n : nat) (t : texp) : bool :=
  match n with
  | 0 => false
  | S n =>
      match t with
      | TVarE _ _ _ => true
      | TBindE _ p | TLookE _ _ _ p => asmall n p
      | TShiftE _ t => tsmall n t
      end
  end.

Definition unwk_small (h : lexp) (d : aexp) : option aexp := if asmall 64 d then unwk h d else None.

(** A run of entries [a] before weakenings [W] by the labels [hs]: the
    entries whose label is known distinct from all of [hs] are put over
    [W], as cells, so that an opening, the entry [· ↦ x⁰] before the
    weakening past [x], is shown as the cell [⟦ · \ x ⟧]. *)
Fixpoint pushrun (hs : list lexp) (W : aexp) (a : aexp) : aexp :=
  match a with
  | AInner g t a' => if forallb (HNorm.kd F g) hs then AInner g t (pushrun hs W a') else ACompose a W
  | AId => W
  | _ => ACompose a W
  end.

Definition pushin (x y : aexp) : aexp :=
  match wks y with Some hs => pushrun hs y x | None => ACompose x y end.

(** A variable looked up through the identity is the variable. *)
Definition tlook (t : texp) : texp :=
  match t with
  | TLookE h o j AId => TVarE h o j
  | _ => t
  end.

(** ** Contractions shown with the forms there are

    An entry onto a variable that is neither a lift nor a renaming,
    [h ↦ v], is shown with the remaining forms, the simplest first:
    - [v] looked up through [X] where the rest is [X] after [P] (with
      entries before it looking up through [X], or through something
      then [X], too): the entry onto the
      variable over [P], then [X] ([strip]), so that [⟦ x \ y ⟧ ⨾ s]
      shows as written; or the same with the last step of [X] for [X]
      ([stripc]);
    - [v = g ^ (j + 1)] where the rest ends in a weakening of [g]: the
      entry onto [g ^ j] over the rest before it, then the weakening;
    - [v = g ^ j], or [g ^ j] seen past weakenings [zs] (a look-up
      through them), with [j] a number: a full form ([cform]).  Its
      output context is [zs], [j] outputs [g] and a slot [g as a]; its
      input context sends [h] to the slot and each output's own label to
      it.  The entries of the rest go in it too when it has only entries
      onto terms (with the identity payload) and onto variables whose
      outputs are the same, or some of the first of them ([fpath]);
      otherwise the form is that of [h] alone, then a lift of [h] over
      the rest;
    - [v] looked up through what ends in a weakening of [k], with a lift
      of [k] (or a renaming onto [k]) after a run of such entries: the
      entries inside the lift ([pullrun]), where the rules above may
      apply, so that [⟦ · | ⟦ x \ · ⟧ ⨾ t ⟧] shows as written.
    A variable with an index atom, or looked up through anything else,
    has no form: the renderer gives up there. *)

Fixpoint aeqb (a b : aexp) : bool :=
  match a, b with
  | AId, AId => true
  | AAtom n, AAtom m => Nat.eqb n m
  | ACompose a1 a2, ACompose b1 b2 => aeqb a1 b1 && aeqb a2 b2
  | AOuter h a, AOuter g b => lexp_eqb h g && aeqb a b
  | AInner h t a, AInner g s b => lexp_eqb h g && teqb t s && aeqb a b
  | ALift h a, ALift g b => lexp_eqb h g && aeqb a b
  | _, _ => false
  end
with teqb (t s : texp) : bool :=
  match t, s with
  | TVarE h o i, TVarE g o' j => lexp_eqb h g && oeqb o o' && Nat.eqb i j
  | TBindE u p, TBindE v q => Nat.eqb u v && aeqb p q
  | TShiftE h t, TShiftE g s => lexp_eqb h g && teqb t s
  | TLookE h o i a, TLookE g o' j b => lexp_eqb h g && oeqb o o' && Nat.eqb i j && aeqb a b
  | _, _ => false
  end.

(** [X'] is [R], then [X]: [R]. *)
Fixpoint cpre (X X' : aexp) {struct X'} : option aexp :=
  match X' with
  | ACompose y1 y2 =>
      if aeqb X y1 then Some y2 else
      match X with
      | ACompose x1 x2 => if aeqb x1 y1 then cpre x2 y2 else None
      | _ => None
      end
  | _ => None
  end.

(** A look-up through [R], then [X]: [R]'s. *)
Definition stript (X : aexp) (t : texp) : option texp :=
  match t with
  | TLookE h o j X' => if aeqb X X' then Some (TVarE h o j) else option_map (TLookE h o j) (cpre X X')
  | _ => None
  end.

(** [b] is [P], then [X] (on variables): [P]. *)
Fixpoint strip (X b : aexp) {struct b} : option aexp :=
  if aeqb X b then Some AId else
  match b with
  | ACompose b1 b2 =>
      if aeqb X b1 then Some b2 else
      match X with
      | ACompose x1 X' => if aeqb x1 b1 then strip X' b2 else None
      | _ => None
      end
  | AInner g t b' =>
      match stript X t with
      | Some t' => option_map (AInner g t') (strip X b')
      | None => None
      end
  | _ => None
  end.

(** [b] with the entries of a composition moved past its weakenings
    ([pushin]) and its compositions renested. *)
Definition prep (b : aexp) : aexp := lassoc (match b with ACompose x y => pushin x y | _ => b end).

(** An entry [t] looked up through [X] over [b], with [b] [P] then
    [X] ([prep]): [X], the entry's target before [X], and [P]. *)
Definition stripe (X : aexp) (t : texp) (b : aexp) : option (aexp * texp * aexp) :=
  match stript X t, strip X (prep b) with
  | Some t', Some P => Some (X, t', P)
  | _, _ => None
  end.

(** [stripe] through the whole of the look-up's [X], or, when that
    fails and [X] is not weakenings only, through its last step. *)
Definition stripc (t : texp) (b : aexp) : option (aexp * texp * aexp) :=
  match t with
  | TLookE _ _ _ X =>
      match stripe X t b with
      | Some r => Some r
      | None =>
          match X, wks X with
          | ACompose x1 _, None => stripe x1 t b
          | _, _ => None
          end
      end
  | _ => None
  end.

(** A run of at most [n] entries before a lift or a renaming
    [g ↦ k⁰] over [B] after a weakening of [k]: [g], [k], and the run
    put inside it, over [B], when each entry's label is known distinct
    from [g] and its target is seen past the weakening of [k].
    Weakenings after a run are moved into it first ([pushin]). *)
Fixpoint pullrun (n : nat) (d : aexp) : option (lexp * lexp * aexp) :=
  match n with
  | 0 => None
  | S n =>
      match d with
      | AInner g t b =>
          match match tlook t with
                | TVarE k None 0 => option_map (fun B => (g, k, B)) (unwk_small k b)
                | _ => None
                end with
          | Some r => Some r
          | None =>
              match pullrun n b with
              | Some (g0, k, B) =>
                  if HNorm.kd F g g0 then
                    match (if tsmall 64 t then untv k t else None) with
                    | Some t' => Some (g0, k, AInner g t' B)
                    | None => None
                    end
                  else None
              | None => None
              end
          end
      | ACompose x y =>
          match pushin x y with
          | AInner g t b => pullrun n (AInner g t b)
          | _ => None
          end
      | _ => None
      end
  end.

(** [a] composed before [b] as a left-nested composition is: [a]'s
    parts first. *)
Fixpoint rnest (a b : aexp) : aexp :=
  match a with
  | ACompose a1 a2 => rnest a1 (rnest a2 b)
  | _ => ACompose a b
  end.

(** The entries [E] over [d]. *)
Definition ins (E : list (lexp * texp)) (d : aexp) : aexp := fold_right (fun ht a => AInner (fst ht) (snd ht) a) d E.

(** The outputs [os], innermost first, over [d]. *)
Definition outs (os : list lexp) (d : aexp) : aexp := fold_right AOuter d os.

(** An input for each output [os], onto it, as a full form gives the
    output's variable: past the outputs inside it ([pre]). *)
Fixpoint idin (pre os : list lexp) (d : aexp) : aexp :=
  match os with
  | [] => d
  | o :: os' => AInner o (fold_right TShiftE (TVarE o None 0) pre) (idin (pre ++ [o]) os' d)
  end.

(** A target a full form shows: [g ^ j] past the weakenings [zs]. *)
Definition ctgt (t : texp) : option (list lexp * lexp * nat) :=
  match t with
  | TVarE g None j => Some ([], g, j)
  | TLookE g None j X => option_map (fun zs => (zs, g, j)) (wks X)
  | _ => None
  end.

(** The outputs a target needs, innermost first, the last its own. *)
Definition fpath (t : texp) : option (list lexp) :=
  option_map (fun '(zs, g, j) => zs ++ repeat g (S j)) (ctgt t).

(** The target as the full form gives it. *)
Definition fprobe (t : texp) : texp :=
  match ctgt t with
  | Some (zs, g, j) => fold_right TShiftE (TVarE g None 0) (zs ++ repeat g j)
  | None => t
  end.

(** Entries onto terms with the identity payload or onto targets a full
    form shows, over the identity. *)
Fixpoint fents (b : aexp) : option (list (lexp * texp)) :=
  match b with
  | AId => Some []
  | AInner h t b' =>
      match t, ctgt t with
      | TBindE _ AId, _ | _, Some _ => option_map (cons (h, t)) (fents b')
      | _, _ => None
      end
  | _ => None
  end.

Fixpoint lprefix (l m : list lexp) : bool :=
  match l, m with
  | [], _ => true
  | x :: l', y :: m' => lexp_eqb x y && lprefix l' m'
  | _ :: _, [] => false
  end.

(** The outputs of entries [E]: the longest of their paths, when the
    others start it. *)
Definition fouts (E : list (lexp * texp)) : option (list lexp) :=
  let ps := flat_map (fun ht => match fpath (snd ht) with Some p => [p] | None => [] end) E in
  let os := fold_left (fun m p => if Nat.ltb (length m) (length p) then p else m) ps [] in
  if forallb (fun p => lprefix p os) ps then Some os else None.

(** The full form of entries [E] with outputs [os]. *)
Definition cform (E : list (lexp * texp)) (os : list lexp) : aexp :=
  ins (map (fun ht => (fst ht, fprobe (snd ht))) E) (idin [] os (outs os AId)).

(** An entry [g ↦ t] over [b], [t] a variable, shown through [la] (and
    [lt]) on what is left. *)
Definition contr (la : aexp -> aexp) (lt : texp -> texp) (g : lexp) (t : texp) (b : aexp) : aexp :=
  match stripc t b with
  | Some (X, t', P) => rnest (la X) (la (AInner g t' P))
  | None =>
  match match t with TVarE h o (S j) => option_map (fun b' => (h, o, j, b')) (unwk_small h b) | _ => None end with
  | Some (h, o, j, b') => rnest (AOuter h AId) (la (AInner g (TVarE h o j) b'))
  | None =>
  match fpath t with
  | Some p =>
      match match fents b with Some E => option_map (pair E) (fouts ((g, t) :: E)) | None => None end with
      | Some (E, os) => cform ((g, t) :: E) os
      | None => ACompose (cform [(g, t)] p) (AInner g (TVarE g None 0) (AOuter g (la b)))
      end
  | None =>
      match pullrun 64 (AInner g t b) with
      | Some (g0, k, B) => AInner g0 (TVarE k None 0) (AOuter k (la (lassoc B)))
      | None => AInner g (lt t) (la b)
      end
  end
  end
  end.

Fixpoint asize (d : aexp) : nat :=
  match d with
  | AId | AAtom _ => 1
  | ACompose a b => S (asize a + asize b)
  | AOuter _ a | ALift _ a => S (asize a)
  | AInner _ t a => S (tsize t + asize a)
  end
with tsize (t : texp) : nat :=
  match t with
  | TVarE _ _ _ => 1
  | TBindE _ p | TLookE _ _ _ p => S (asize p)
  | TShiftE _ t => S (tsize t)
  end.

(** ** Renamings

    Entries onto variables [g ↦ h ^ j] over weakenings only, no entry a
    lift, weakenings after entries pushed in ([pushin]): the entries and
    the weakenings.  [fuel] bounds the steps, each an entry, a push or a
    composition reassociated. *)
Fixpoint rrun (fuel : nat) (d : aexp) : option (list (lexp * lexp * nat) * list lexp) :=
  match fuel with
  | 0 => None
  | S f =>
      match d with
      | AInner g (TVarE h None j) b =>
          if lexp_eqb g h then None else option_map (fun '(E, os) => ((g, h, j) :: E, os)) (rrun f b)
      | ACompose (AInner _ _ _ as x) y =>
          match pushin x y with
          | AInner _ _ _ as d' => rrun f d'
          | _ => None
          end
      | ACompose (ACompose a b) y => rrun f (ACompose a (ACompose b y))
      | _ => option_map (pair []) (wks d)
      end
  end.

(** [h ^ j] among the outputs [os], past [pre]: the [j]th [h], past
    outputs known distinct from [h]; its position and the variable a full
    form gives it. *)
Fixpoint opos (h : lexp) (j : nat) (pre os : list lexp) : option (nat * texp) :=
  match os with
  | [] => None
  | o :: os' =>
      if lexp_eqb o h then
        match j with
        | 0 => Some (length pre, fold_right TShiftE (TVarE h None 0) pre)
        | S j' => opos h j' (pre ++ [o]) os'
        end
      else if HNorm.kd F o h then opos h j (pre ++ [o]) os' else None
  end.

Fixpoint rposs (os : list lexp) (E : list (lexp * lexp * nat)) : option (list (lexp * nat * texp)) :=
  match E with
  | [] => Some []
  | (g, h, j) :: E' =>
      match opos h j [] os, rposs os E' with
      | Some (k, t), Some l => Some ((g, k, t) :: l)
      | _, _ => None
      end
  end.

Fixpoint nodupb (l : list nat) : bool :=
  match l with [] => true | k :: l' => negb (existsb (Nat.eqb k) l') && nodupb l' end.

(** The entry onto output [k] first, moving only past entries known
    distinct. *)
Fixpoint ipick (k : nat) (l : list (lexp * nat * texp)) : option ((lexp * nat * texp) * list (lexp * nat * texp)) :=
  match l with
  | [] => None
  | (g, k', t) :: l' =>
      if Nat.eqb k k' then Some ((g, k', t), l')
      else
        match ipick k l' with
        | Some ((g', k'', t'), r) => if HNorm.kd F g g' then Some ((g', k'', t'), (g, k', t) :: r) else None
        | None => None
        end
  end.

(** The entries in the order of their outputs, from [k]. *)
Fixpoint isort (n k : nat) (l : list (lexp * nat * texp)) : option (list (lexp * nat * texp)) :=
  match n with
  | 0 => match l with [] => Some [] | _ => None end
  | S n' =>
      match ipick k l with
      | Some (e, r) => option_map (cons e) (isort n' (S k) r)
      | None => None
      end
  end.

(** [x] out of the outputs [os], past outputs known distinct from it. *)
Fixpoint oremove (x : lexp) (os : list lexp) : option (list lexp) :=
  match os with
  | [] => None
  | o :: os' =>
      if lexp_eqb o x then Some os'
      else if HNorm.kd F o x then option_map (cons o) (oremove x os') else None
  end.

(** The outputs [os] in the order [ns], moving only past outputs known
    distinct. *)
Fixpoint operm (os ns : list lexp) : bool :=
  match ns with
  | [] => match os with [] => true | _ => false end
  | x :: ns' => match oremove x os with Some os' => operm os' ns' | None => false end
  end.

(** Two renamings or more, each output taken once: one form,
    [⟦ g₁; g₂; … \ h₁; h₂; … ⟧], its outputs in the order of the
    entries when they can be, else its entries in the order of the
    outputs when they can be. *)
Definition rform (d : aexp) : option aexp :=
  match rrun (4 * asize d) d with
  | Some (E, os) =>
      let ns := map (fun '(_, h, _) => h) E in
      let os' := if operm os ns then ns else os in
      match rposs os' E with
      | Some l =>
          if Nat.leb 2 (length l) && Nat.eqb (length l) (length os') && nodupb (map (fun '(_, k, _) => k) l)
          then
            let l' := match isort (length l) 0 l with Some l' => l' | None => l end in
            Some (ins (map (fun '(g, _, t) => (g, t)) l') (outs os' AId))
          else None
      | None => None
      end
  | None => None
  end.

(** [h ^ j] past the outputs [pre] is the variable of the first output
    after them: [j] of [pre] are [h], the others known distinct. *)
Fixpoint pchk (h : lexp) (j : nat) (pre : list lexp) : bool :=
  match pre with
  | [] => Nat.eqb j 0
  | o :: pre' =>
      if lexp_eqb o h then match j with 0 => false | S j' => pchk h j' pre' end
      else HNorm.kd F o h && pchk h j pre'
  end.

Fixpoint rchk (pre : list lexp) (E : list (lexp * lexp * nat)) : bool :=
  match E with
  | [] => true
  | (_, h, j) :: E' => pchk h j pre && rchk (pre ++ [h]) E'
  end.

Fixpoint rnested (l : list (lexp * lexp)) (r : aexp) : aexp :=
  match l with
  | [] => r
  | (g, h) :: l' => AInner g (TVarE h None 0) (AOuter h (rnested l' r))
  end.

(** The renamings [⟦ g₁ | Γ \ h₁ | Γ[⟦ g₂ | Γ \ h₂ | … ⟧] ⟧] when each
    entry takes the output after the ones before it. *)
Definition rnestf (d : aexp) : option aexp :=
  match rrun (4 * asize d) d with
  | Some (E, os) =>
      let l := map (fun '(g, h, _) => (g, h)) E in
      if operm os (map snd l) && rchk [] E then Some (rnested l AId) else None
  | None => None
  end.

(** At least [k] renamings in a row from [d].  A form of [k] entries
    has [k] outputs and its variables are past [k] of them, so a run
    longer than [rmax] is shown as nested renamings ([rnestf]), or, when
    it cannot be, without any form for renamings inside it ([rf]
    false). *)
Fixpoint rlong (k : nat) (d : aexp) : bool :=
  match k with
  | 0 => true
  | S k' =>
      match d with
      | AInner g (TVarE h None _) b => if lexp_eqb g h then false else rlong k' b
      | ACompose x _ => rlong k x
      | AOuter _ b => rlong k b
      | _ => false
      end
  end.

Definition rmax : nat := 16.

Fixpoint lifts (fuel : nat) (rf : bool) (d : aexp) : aexp :=
  match fuel with
  | 0 => d
  | S f =>
      match d with
      | ACompose x y =>
          match pushin x y with
          | ACompose x' y' => rnest (lifts f rf x') (lifts f rf y')
          | d' => lifts f rf d'
          end
      | AInner g t b =>
          let lg := rlong (S rmax) d in
          let rf' := rf && negb lg in
          match if rf && rlong 2 d then (if lg then rnestf d else rform d) else None with
          | Some d' => d'
          | None =>
          match tlook t with
          | TVarE h None 0 =>
              match unwk_small h b with
              | Some b' => AInner g (TVarE h None 0) (AOuter h (lifts f rf' b'))
              | None => contr (lifts f rf') (tlifts f) g (TVarE h None 0) b
              end
          | (TVarE _ _ _ | TLookE _ _ _ _) as t' => contr (lifts f rf') (tlifts f) g t' b
          | t' => AInner g (tlifts f t') (lifts f rf' b)
          end
          end
      | AOuter g b => AOuter g (lifts f rf b)
      | ALift g b => ALift g (lifts f rf b)
      | AId | AAtom _ => d
      end
  end
with tlifts (fuel : nat) (t : texp) : texp :=
  match fuel with
  | 0 => t
  | S f =>
      match t with
      | TBindE u p => TBindE u (lifts f true p)
      | TLookE g o j p => TLookE g o j (lifts f true p)
      | TShiftE g t' => TShiftE g (tlifts f t')
      | TVarE _ _ _ => t
      end
  end.

(** Renested, then lifts shown as such. *)
Definition post (d : aexp) : aexp := let d' := lassoc d in lifts (asize d') true d'.

End Lifts.

(** Showing the word from the cell [i]: shared definitions, numbered
    from [base], and the expression; with [shr] false, nothing is
    shared. *)
Definition display_s (F : order) (base : nat) (shr : bool) (T : st) (i : positive) : option (list aexp * aexp) :=
  let fuel := 4 * Pos.to_nat (next T) + 16 in
  let cnt0 := count T (PositiveMap.empty _) fuel [i] (PositiveMap.empty _) in
  let grp := groups T cnt0 (Pos.to_nat (next T)) 2 (PositiveMap.empty _) in
  let cnt := count T grp fuel [i] (PositiveMap.empty _) in
  match dref T base shr cnt grp fuel i dstart with
  | Some (r, D) => Some (map (fun d => post F (snd d)) (rev (ddefs D)), post F r)
  | None => None
  end.

(** A look-up left in the expression: no form shows it. *)
Fixpoint alook (d : aexp) : bool :=
  match d with
  | AId | AAtom _ => false
  | ACompose a b => alook a || alook b
  | AOuter _ a | ALift _ a => alook a
  | AInner _ t a => tlook_left t || alook a
  end
with tlook_left (t : texp) : bool :=
  match t with
  | TVarE _ _ _ => false
  | TBindE _ p => alook p
  | TShiftE _ t => tlook_left t
  | TLookE _ _ _ _ => true
  end.

(** Shared, unless sharing hides what the forms need (a definition
    hides the end of a look-up's adjustment, which [stripc] and
    [pullrun] look at): then without sharing. *)
Definition display (F : order) (base : nat) (T : st) (i : positive) : option (list aexp * aexp) :=
  match display_s F base true T i with
  | Some (sh, r) => if existsb alook (r :: sh) then display_s F base false T i else Some (sh, r)
  | None => None
  end.
