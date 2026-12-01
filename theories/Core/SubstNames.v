(** * [names] on the sorts' substitutions

    What [cbn] leaves of a substitution [sub0 Bo N M a t] is the sort's
    Kleisli function along [apply Bo a], pushed through the term's
    constructors: at each binder gone under, the descent is one [under]
    longer, and at a variable it is [apply Bo a] itself on the descent.
    Before [names] normalises, this file's hooks write that back as
    substitutions:
    1. ([names_fold_hook]) the user's function, as [cbn] unfolds it, is
       written as the class's [skleisli], by conversion;
    2. the descents are emptied, the root binder first: under one of the
       sort's own binders, the adjustment is lifted ([kl_apply_lift],
       [apply_lift_rebase]); under one of another sort's, its payloads
       are weakened along it ([kl_apply_other], [apply_other]), by the
       other sorts' functions on the family ([OtherKl], [wks_of]), with
       the scopes of the other sorts one up, and shown as that sort's
       substitution by [⟦ \ · as _ ⟧] ([wks_display]); the weakening's
       facts the lemmas take are found for the family's shape
       ([wk_facts_build]);
    3. ([names_node_hook]) what is left at the root is a node of the
       substitution law, by conversion: [sub0 Bo N M a t], the Kleisli
       function at [here], and [apply Bo a] at [here] on a variable [v],
       whose term is [svar_at Bo N v];
    4. a substitution of the family's one other sort outside one of its
       own is pushed inside it, by the pair's law ([comm10_sub0],
       [comm01_sub0]);
    5. ([names_post_hook]) after [names], the sort's variables are
       written with the user's constructor again.
    Variables written with the user's constructor are read as the
    sort's variables ([Names.var_ctor_hook]). *)

From Stdlib Require Import Arith StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Sorts Subst PMap Pair Weak Names.
From Ltac2 Require Import Ltac2.

(** The sorts' families are in [fam]'s universe: the constraints the
    lemmas [names] uses on them need, once. *)
Definition univ_pmap {a b} (F : arity (radd a (S b))) (B B' : scopes a b) :=
  (@g_pmap_def (sterm (F := F) B) (sterm (F := F) B'), @pmap (sterm (F := F) B) (sterm (F := F) B'),
   @pmapf (sterm (F := F) B) (sterm (F := F) B')).

(** ** Reading the goal *)

(** A descent [under tₖ (… (under t₁ here))]: the binders [t₁ … tₖ],
    the root's first. *)
Ltac2 rec unders (x : constr) (acc : constr list) : constr list option :=
  let (h, a) := Names.split_app x in
  if Constr.equal h constr:(@under) then
    if Int.equal (Array.length a) 8 then unders (Array.get a 7) (Array.get a 2 :: acc) else None
  else if Constr.equal h constr:(@here) then Some acc else None.

(** [under tₖ (… (under t₂ here))] from bases [B M], with its target
    scopes. *)
Ltac2 rebuild_k (na : constr) (nb : constr) (b : constr) (m : constr) (ts : constr list) : constr * constr * constr :=
  List.fold_left (fun (x, k, l) t =>
    (Names.app constr:(@under) [na; nb; t; b; m; k; l; x],
     Names.app constr:(@zup) [na; nb; t; k],
     Names.app constr:(@lup) [na; t; l]))
    (Names.app constr:(@here) [na; nb; b; m], b, m) ts.

Ltac2 rebuild (na : constr) (nb : constr) (b : constr) (m : constr) (ts : constr list) : constr :=
  let (x, _, _) := rebuild_k na nb b m ts in x.

(** [refocus Z k] with [Z] written out, written out. *)
Ltac2 rec norm_scopes (b : constr) : constr :=
  let (h, a) := Names.split_app b in
  if (if Constr.equal h constr:(@refocus) then Int.equal (Array.length a) 4 else false) then
    let z := norm_scopes (Array.get a 2) in
    let (zh, za) := Names.split_app z in
    if (if Constr.equal zh constr:(@pair) then Int.equal (Array.length za) 4 else false) then
      let (h2, a2) := Names.split_app (Array.get za 3) in
      if (if Constr.equal h2 constr:(@pair) then Int.equal (Array.length a2) 4 else false) then
        Names.app zh [Array.get za 0; Array.get za 1; Array.get za 2;
                      Names.app h2 [Array.get a2 0; Array.get a2 1; Array.get a 3; Array.get a2 3]]
      else b
    else b
  else b.

(** [v] (a vector written out) with its [p]th scope one up. *)
Ltac2 rec vbump (p : int) (v : constr) : constr option :=
  let (h, a) := Names.split_app v in
  if (if Constr.equal h constr:(@pair) then Int.equal (Array.length a) 4 else false) then
    if Int.equal p 0 then Some (Names.app h [Array.get a 0; Array.get a 1; Names.app constr:(S) [Array.get a 2]; Array.get a 3])
    else match vbump (Int.sub p 1) (Array.get a 3) with
         | Some y => Some (Names.app h [Array.get a 0; Array.get a 1; Array.get a 2; y])
         | None => None
         end
  else None.

(** [zup t Bo], computed when [Bo] is written out. *)
Ltac2 zup_of (na : constr) (nb : constr) (t : constr) (bo : constr) : constr :=
  let bo := norm_scopes bo in
  let (ia, it) := (Names.int_of_nat na, Names.int_of_nat t) in
  let dflt := Names.app constr:(@zup) [na; nb; t; bo] in
  let (h, a) := Names.split_app bo in
  if (if Constr.equal h constr:(@pair) then Int.equal (Array.length a) 4 else false) then
    let (l, kr) := (Array.get a 2, Array.get a 3) in
    if Int.equal it ia then
      match vbump 0 kr with
      | Some kr' => Names.app h [Array.get a 0; Array.get a 1; l; kr']
      | None => dflt
      end
    else if Int.lt it ia then
      match vbump (Int.sub ia (Int.add it 1)) l with
      | Some l' => Names.app h [Array.get a 0; Array.get a 1; l'; kr]
      | None => dflt
      end
    else
      let (h2, a2) := Names.split_app kr in
      if (if Constr.equal h2 constr:(@pair) then Int.equal (Array.length a2) 4 else false) then
        match vbump (Int.sub it (Int.add ia 1)) (Array.get a2 3) with
        | Some r' => Names.app h [Array.get a 0; Array.get a 1; l; Names.app h2 [Array.get a2 0; Array.get a2 1; Array.get a2 2; r']]
        | None => dflt
        end
      else dflt
  else dflt.

(** Whether the mask [s] keeps sort [p]. *)
Ltac2 mask_keeps (s : constr) (p : int) : bool option :=
  let rec go l p :=
    let (h, a) := Names.split_app l in
    if Constr.equal h constr:(@cons) then
      if Int.equal p 0 then
        let b := Array.get a 1 in
        if Constr.equal b constr:(true) then Some true else if Constr.equal b constr:(false) then Some false else None
      else go (Array.get a 2) (Int.sub p 1)
    else if Constr.equal h constr:(@nil) then Some false
    else None in
  match go s p with
  | Some b => Some b
  | None => go (Names.unfold_head s) p
  end.

(** The number of sorts before sort [p] that the mask [s] keeps: sort
    [p]'s number in the carrier. *)
Ltac2 mask_rank (s : constr) (p : int) : int option :=
  let rec go l p acc :=
    if Int.equal p 0 then Some acc else
    let (h, a) := Names.split_app l in
    if Constr.equal h constr:(@cons) then
      let b := Array.get a 1 in
      if Constr.equal b constr:(true) then go (Array.get a 2) (Int.sub p 1) (Int.add acc 1)
      else if Constr.equal b constr:(false) then go (Array.get a 2) (Int.sub p 1) acc else None
    else None in
  match go s p 0 with
  | Some r => Some r
  | None => go (Names.unfold_head s) p 0
  end.

(** [B] with focus [0], when written out. *)
Ltac2 focus0 (b : constr) : constr :=
  let b := norm_scopes b in
  let (h, a) := Names.split_app b in
  if (if Constr.equal h constr:(@pair) then Int.equal (Array.length a) 4 else false) then
    let (h2, a2) := Names.split_app (Array.get a 3) in
    if (if Constr.equal h2 constr:(@pair) then Int.equal (Array.length a2) 4 else false) then
      Names.app h [Array.get a 0; Array.get a 1; Array.get a 2;
                   Names.app h2 [Array.get a2 0; Array.get a2 1; constr:(O); Array.get a2 3]]
    else b
  else b.

(** ** Bases in one written form

    [names] compares substitution laws syntactically, so the bases in the
    laws it is given are written one way: [⟪l | k | r⟫] with the vectors
    written out and their types [vec n], whatever [cbn] or the user wrote
    ([refocus], [zup], [zsub], [zrestr] of written-out bases computed). *)

Ltac2 is_app (h : constr) (n : int) (c : constr) : constr array option :=
  let (f, a) := Names.split_app c in
  if (if Constr.equal f h then Int.equal (Array.length a) n else false) then Some a else None.

Ltac2 rec vec_list (v : constr) : constr list option :=
  match is_app constr:(@pair) 4 v with
  | Some a => match vec_list (Array.get a 3) with Some r => Some (Array.get a 2 :: r) | None => None end
  | None => if Constr.equal v constr:(tt) then Some [] else None
  end.

Ltac2 rec thin_list (th : constr) (xs : constr list) : constr list option :=
  match is_app constr:(@tid) 1 th with
  | Some _ => Some xs
  | None =>
  let keep a := match xs with
                | x :: r => match thin_list (Array.get a 2) r with Some r' => Some (x :: r') | None => None end
                | [] => None end in
  match is_app constr:(@tkeep) 3 th with
  | Some a => keep a
  | None =>
  match is_app constr:(@tkeep') 3 th with
  | Some a => keep a
  | None =>
  match is_app constr:(@tskip) 3 th with
  | Some a => match xs with _ :: r => thin_list (Array.get a 2) r | [] => None end
  | None => None
  end end end end.

Ltac2 rec bump_at (p : int) (xs : constr list) : constr list :=
  match xs with
  | [] => []
  | x :: r => if Int.equal p 0 then Names.app constr:(S) [x] :: r else x :: bump_at (Int.sub p 1) r
  end.

Ltac2 rec mask_list (s : constr) (base : int) (xs : constr list) : constr list option :=
  match xs with
  | [] => Some []
  | x :: r =>
      match (mask_keeps s base, mask_list s (Int.add base 1) r) with
      | (Some true, Some r') => Some (x :: r')
      | (Some false, Some r') => Some r'
      | _ => None
      end
  end.

(** [y] at position [q] of [r] (at its end when past it). *)
Ltac2 rec ins_at (q : int) (y : constr) (r : constr list) : constr list :=
  if Int.equal q 0 then y :: r else
  match r with [] => [y] | x :: r' => x :: ins_at (Int.sub q 1) y r' end.

(** The parts of a base: the left sorts (nearest first), the focus, the
    right sorts. *)
Ltac2 rec scopes_parts (z : constr) : (constr list * constr * constr list) option :=
  match is_app constr:(@pair) 4 z with
  | Some a =>
      match is_app constr:(@pair) 4 (Array.get a 3) with
      | Some a2 =>
          match (vec_list (Array.get a 2), vec_list (Array.get a2 3)) with
          | (Some l, Some r) => Some (l, Array.get a2 2, r)
          | _ => None
          end
      | None => None
      end
  | None =>
  match is_app constr:(@refocus) 4 z with
  | Some a => match scopes_parts (Array.get a 2) with Some (l, _, r) => Some (l, Array.get a 3, r) | None => None end
  | None =>
  match is_app constr:(@zup) 4 z with
  | Some a =>
      match scopes_parts (Array.get a 3) with
      | Some (l, k, r) =>
          let (ia, it) := (Names.int_of_nat (Array.get a 0), Names.int_of_nat (Array.get a 2)) in
          if Int.equal it ia then Some (l, Names.app constr:(S) [k], r)
          else if Int.lt it ia then Some (bump_at (Int.sub ia (Int.add it 1)) l, k, r)
          else Some (l, k, bump_at (Int.sub it (Int.add ia 1)) r)
      | None => None
      end
  | None =>
  match is_app constr:(@Pair.zi) 4 z with
  | Some a =>
      (* the first sort's view of a two-hole zipper: the second sort's
         scope inserted at [q] of the right part *)
      match is_app constr:(@pair) 4 (Array.get a 3) with
      | Some p =>
          match scopes_parts (Array.get p 2) with
          | Some (l, k, r) => Some (l, k, ins_at (Names.int_of_nat (Array.get a 2)) (Array.get p 3) r)
          | None => None
          end
      | None => None
      end
  | None =>
  match is_app constr:(@zsub) 4 z with
  | Some a =>
      match scopes_parts (Array.get a 3) with
      | Some (l, k, r) =>
          let ia := Names.int_of_nat (Array.get a 0) in
          (* left: nearest first, sort [a-1-i] *)
          match (mask_list (Array.get a 2) 0 (List.rev l), mask_list (Array.get a 2) (Int.add ia 1) r) with
          | (Some l', Some r') => Some (List.rev l', k, r')
          | _ => None
          end
      | None => None
      end
  | None =>
  match is_app constr:(@zrestr) 7 z with
  | Some a =>
      match scopes_parts (Array.get a 6) with
      | Some (l, k, r) =>
          match (thin_list (Array.get a 4) l, thin_list (Array.get a 5) r) with
          | (Some l', Some r') => Some (l', k, r')
          | _ => None
          end
      | None => None
      end
  | None => None
  end end end end end end.

Ltac2 rec nat_of_int (n : int) : constr :=
  if Int.equal n 0 then constr:(O) else Names.app constr:(S) [nat_of_int (Int.sub n 1)].

Ltac2 rec build_vec (xs : constr list) : constr :=
  match xs with
  | [] => constr:(tt)
  | x :: r => Names.app constr:(@pair) [constr:(nat); Names.app constr:(vec) [nat_of_int (List.length r)]; x; build_vec r]
  end.

(** Scopes from their parts, written out. *)
Ltac2 mk_scopes (l : constr list) (k : constr) (r : constr list) : constr :=
  let (va, vb) := (Names.app constr:(vec) [nat_of_int (List.length l)], Names.app constr:(vec) [nat_of_int (List.length r)]) in
  Names.app constr:(@pair) [va; Names.app constr:(both) [constr:(nat); vb]; build_vec l;
                           Names.app constr:(@pair) [constr:(nat); vb; k; build_vec r]].

(** [z] written out, when it can be. *)
Ltac2 canon_scopes (z : constr) : constr :=
  match scopes_parts z with
  | Some (l, k, r) => mk_scopes l k r
  | None => z
  end.

(** [c] with [x] replaced by [y] (closed terms; by conversion). *)
Ltac2 rec replace_c (x : constr) (y : constr) (c : constr) : constr :=
  if Constr.equal c x then y else Constr.Unsafe.map (replace_c x y) c.

(** The sort's family at bases [bo] written out, as the user's family:
    [F @ refocus bo k] is [F l… k r…] ([plug]: the left sorts reversed),
    so [F l…] when the focus is last. *)
Ltac2 user_family (fF : constr) (bo : constr) : constr option :=
  match scopes_parts bo with
  | Some (l, _, r) =>
      let pre := Names.app fF (List.rev l) in
      match r with
      | [] => Some pre
      | _ => Some (Names.lam @k constr:(nat) (Names.app pre (Names.rel 1 :: r)))
      end
  | None => None
  end.

(** ** Payloads weakened, as the user writes it

    Under a binder of another sort [t], a substitution's payloads are
    weakened along it: by the class's weakening, which is sort [t]'s
    substitution by [⟦ \ · as _ ⟧].  It is written so (by conversion):
    [fun k u => fsub0 Bt N (S N) ⟦ \ · as _ ⟧ u], unfolded to the Kleisli
    function as [names] writes substitutions back, with sort [t]'s
    instances found by resolution, [Bt] the scopes seen from sort [t]. *)

(** [sub N M a t] with [sub] unfolded (as [Names.sub_body]). *)
Ltac2 unfold_sub (c : constr) : constr :=
  let (h, a) := Names.split_app c in
  let n := Array.length a in
  match Names.sub_body (Names.app h (Array.to_list (Array.sub a 0 (Int.sub n 4)))) with
  | Some b => Constr.Unsafe.substnl [Array.get a (Int.sub n 1); Array.get a (Int.sub n 2);
                                     Array.get a (Int.sub n 3); Array.get a (Int.sub n 4)] 0 b
  | None => c
  end.

Ltac2 weak_fun (na : constr) (nb : constr) (fF : constr) (bo : constr) (t : int) : constr option :=
  match scopes_parts bo with
  | None => None
  | Some (l, _, r) =>
      let (ina, inb) := (List.length l, List.length r) in
      if Int.equal t ina then None else
      let (ik, iu) := (Names.fresh @k, Names.fresh @u) in
      Names.attempt (fun () => Some (
        Constr.in_context ik constr:(nat) (fun () =>
          let k := Control.hyp ik in
          let g := List.append (List.rev l) (k :: r) in
          let (lft, rest) := (List.firstn t g, List.skipn t g) in
          let (nN, rgt) := match rest with x :: rr => (x, rr) | [] => Control.throw Not_found end in
          let bt := mk_scopes (List.rev lft) constr:(O) rgt in
          let (aT, bT) := (nat_of_int t, nat_of_int (Int.sub (Int.add ina inb) t)) in
          let uty := match user_family fF bo with
                     | Some f => Names.app f [k]
                     | None => constr:(@sterm $na $nb $fF $bo $k) end in
          let body := Constr.in_context iu uty (fun () =>
            let u := Control.hyp iu in
            (* sort [t]'s substitution into the family: its instance first,
               which gives the mask and the carrier *)
            let kt := constr:(_ : FamKleisli $aT $bT _ _ $fF) in
            let (_, ka) := Names.split_app (Constr.type kt) in
            let (sm, cF) := (Array.get ka 2, Array.get ka 3) in
            let e := constr:(@fsub0 $aT $bT $sm $cF _ _ $fF $kt _ $bt $nN (S $nN) ⟦ \ · as _ ⟧ $u) in
            (* the carrier's sort counts written out, as the user's terms have them *)
            let e := unfold_sub e in
            let e := match scopes_parts (canon_scopes (Names.app constr:(@zsub) [aT; bT; sm; bt])) with
                     | Some (cl, _, cr) =>
                         replace_c (Names.app constr:(@rkept) [sm; aT; bT]) (nat_of_int (List.length cr))
                           (replace_c (Names.app constr:(@lkept) [sm; aT]) (nat_of_int (List.length cl)) e)
                     | None => e
                     end in
            Control.refine (fun () => e)) in
          Control.refine (fun () => body)))) (fun _ => None)
  end.

(** The facts of a family's weakening, from the lemma for its shape
    ([wk_facts_build]); once per family in a run of [names]. *)
Ltac2 Type wfc := { mutable wf_items : (constr * constr) list; mutable ok_items : (constr * constr) list }.

Ltac2 new_wfc () : wfc := { wf_items := []; ok_items := [] }.

Ltac2 rec uncast (c : constr) : constr :=
  match Constr.Unsafe.kind c with Constr.Unsafe.Cast c' _ _ => uncast c' | _ => c end.

(** A family's other sorts' functions, as instance search finds them at
    the sort counts written out: one term for the family, whatever the
    goal's (which [cbn] may have changed), so that its laws are one. *)
Ltac2 canon_ok (wc : wfc) (na : constr) (nb : constr) (fF : constr) : constr :=
  let ty := constr:(@OtherKl $na $nb $fF) in
  match List.find_opt (fun (t, _) => Constr.equal t ty) (wc.(ok_items)) with
  | Some (_, o) => o
  | None =>
      let o := uncast constr:(_ : $ty) in
      wc.(ok_items) := (ty, o) :: wc.(ok_items); o
  end.

Ltac2 wf_of (wc : wfc) (na : constr) (nb : constr) (fF : constr) (kp : constr) (sy : constr) (ok : constr) : constr :=
  let ty := constr:(@wk_facts $na $nb $fF (@svar $na $nb $fF $kp $sy) $kp (@wks_of $na $nb $fF $ok)) in
  match List.find_opt (fun (t, _) => Constr.equal t ty) (wc.(wf_items)) with
  | Some (_, w) => w
  | None =>
      let w := uncast constr:(ltac:(wk_facts_build) : $ty) in
      wc.(wf_items) := (ty, w) :: wc.(wf_items); w
  end.

(** [pf : c0 = c], [c] along a family's weakening of an [apply]'s
    adjustment, along one binder of another sort: with the weakening
    written [hu] ([weak_fun]), by its shape's equation ([wks_display]):
    the new right-hand side and proof. *)
Ltac2 weak_eq (pf : constr) (hu : constr) : (constr * constr) option :=
  let c := lazy_match! Constr.type pf with @eq _ _ ?rhs => rhs end in
  let (ch, ca) := Names.split_app c in
  let fi := if Constr.equal ch constr:(@skleisli) then 6 else 8 in
  let (_, fa) := Names.split_app (Array.get ca fi) in
  if Int.lt (Array.length fa) 10 then None else
  let ad := Array.get fa 9 in
  match is_app constr:(@pmap) 6 ad with
  | Some pa =>
      let (tT, tU, h, nN, mM, a) :=
        (Array.get pa 0, Array.get pa 1, Array.get pa 2, Array.get pa 3, Array.get pa 4, Array.get pa 5) in
      match Control.case (fun () => uncast constr:(ltac:(wks_display) : forall K (u : $tT K), $h K u = $hu K u)) with
      | Val (e, _) =>
          let peq := constr:(@pmap_ext $tT $tU $h $hu $e $nN $mM $a) in
          let ix := Names.fresh @x in
          let fn := Constr.in_context ix (Constr.type ad) (fun () =>
                      let x := Control.hyp ix in Control.refine (fun () => replace_c ad x c)) in
          let ad' := Names.app constr:(@pmap) [tT; tU; hu; nN; mM; a] in
          Some (replace_c ad ad' c, constr:(eq_trans $pf (f_equal $fn $peq)))
      | Err _ => None
      end
  | None => None
  end.

(** ** Step 2: emptying the descents *)

(** The indices [0 … n-1] as numbers. *)
Ltac2 nat_list (n : int) : constr list := List.init n (fun i => nat_of_int i).

Ltac2 rec index_of (c : constr) (l : constr list) (i : int) : int option :=
  match l with [] => None | x :: r => if Constr.equal x c then Some i else index_of c r (Int.add i 1) end.

(** For a carrier's descent [restrict_lr tl tr X] ([X] a family's,
    focused on sort [aT] of the family): where the family's sort [t]
    is in the carrier: its focus, another of its sorts (its number), or
    not there. *)
Ltac2 Type place := [ PFocus | PKept (int) | PDropped ].

Ltac2 carrier_place (na : int) (aT : int) (bT : int) (tl : constr) (tr : constr) (t : int) : place option :=
  if Int.equal t aT then Some PFocus
  else if Int.lt t aT then
    match thin_list tl (nat_list aT) with
    | Some kept =>
        match index_of (nat_of_int (Int.sub aT (Int.add t 1))) kept 0 with
        | Some p' => Some (PKept (Int.sub na (Int.add p' 1)))
        | None => Some PDropped
        end
    | None => None
    end
  else
    match thin_list tr (nat_list bT) with
    | Some kept =>
        match index_of (nat_of_int (Int.sub t (Int.add aT 1))) kept 0 with
        | Some q' => Some (PKept (Int.add na (Int.add q' 1)))
        | None => Some PDropped
        end
    | None => None
    end.

(** [c], the Kleisli function along [apply Bo a] (or [apply Bo a] on a
    variable) at a descent with binders, rewritten one binder down:
    [(c', pf)] with [pf : c = c'].  The descent is the user's
    ([under … here]) or a carrier's, restricted from a family's
    ([restrict_lr tl tr X]); a restricted one with no binders is [here]. *)
Ltac2 peel (wc : wfc) (c : constr) : (constr * constr) option :=
  let (h, a) := Names.split_app c in
  let n := Array.length a in
  let kl := if Constr.equal h constr:(@skleisli) then Int.equal n 11 else false in
  let ap := if Constr.equal h constr:(@Subst.apply) then Int.equal n 14 else false in
  if Bool.neg (Bool.or kl ap) then None else
  let (f, xi, last) :=
    if kl then (Array.get a 6, 9, Array.get a 10)
    else (Names.app h (Array.to_list (Array.sub a 0 10)), 12, Array.get a 13) in
  let x := Array.get a xi in
  let (fh, fa) := Names.split_app f in
  if Bool.neg (if Constr.equal fh constr:(@Subst.apply) then Int.equal (Array.length fa) 10 else false) then None else
  let (na, nb, fF, kp, sy, ok, bo, nn, m, ad) :=
    (Array.get fa 0, Array.get fa 1, Array.get fa 2, Array.get fa 3, Array.get fa 4, Array.get fa 5,
     canon_scopes (Array.get fa 6), Array.get fa 7, Array.get fa 8, Array.get fa 9) in
  let wf () := wf_of wc na nb fF kp sy ok in
  let lift_pf x2 :=
    let wf := wf () in
    if kl then constr:(@kl_apply_lift $na $nb $fF $kp $sy $ok $wf $bo $nn $m _ _ $ad $x2 $last)
    else constr:(@apply_lift_rebase $na $nb $fF $kp $sy $ok $wf $bo $nn $m _ _ $ad $x2 $last) in
  let shere_pf x2 :=
    let wf := wf () in
    if kl then constr:(@kl_apply_shere $na $nb $fF $kp $sy $ok $wf $bo $nn $m _ _ $ad $x2 $last)
    else constr:(@apply_shere $na $nb $fF $kp $sy $ok $wf $bo $nn $m _ _ $ad $x2 $last) in
  let other_pf bo' s x2 :=
    let wf := wf () in
    if kl then constr:(@kl_apply_other $na $nb $fF $kp $sy $ok $wf $bo $bo' (first $s) (second (second $s)) $nn $m $ad _ _ $x2 $last)
    else constr:(@apply_other $na $nb $fF $kp $sy $ok $wf $bo $bo' (first $s) (second (second $s)) $nn $m $ad _ _ $x2 $last) in
  let rhs_of pf := lazy_match! Constr.type pf with @eq _ _ ?rhs => rhs end in
  match unders x [] with
  | Some (t1 :: ts) =>
      let pf :=
        if Int.equal (Names.int_of_nat t1) (Names.int_of_nat na) then
          lift_pf (rebuild na nb constr:(@refocus $na $nb $bo (S $nn)) constr:(S $m) ts)
        else
          let bo' := zup_of na nb t1 bo in
          let b0 := constr:(@refocus $na $nb $bo $nn) in
          let s := constr:(@sunder $na $nb $t1 $b0 $m $b0 $m (@shere $na $nb $b0 $m)) in
          other_pf bo' s (rebuild na nb constr:(@refocus $na $nb $bo' $nn) m ts) in
      let rhs := rhs_of pf in
      if Int.equal (Names.int_of_nat t1) (Names.int_of_nat na) then Some (rhs, pf)
      else match weak_fun na nb fF bo (Names.int_of_nat t1) with
           | Some h => match weak_eq pf h with Some r => Some r | None => Some (rhs, pf) end
           | None => Some (rhs, pf) end
  | Some [] => None
  | None =>
  (* a carrier's descent, restricted from a family's *)
  match is_app constr:(@restrict_lr) 11 x with
  | None => None
  | Some ra =>
      let (aT, bT, tl, tr, bf, mf, xf) :=
        (Array.get ra 2, Array.get ra 3, Array.get ra 4, Array.get ra 5, Array.get ra 6, Array.get ra 7, Array.get ra 10) in
      let restr xf2 bf2 mf2 kf2 lf2 :=
        Names.app constr:(@restrict_lr) [na; nb; aT; bT; tl; tr; bf2; mf2; kf2; lf2; xf2] in
      match unders xf [] with
      | Some [] =>
          (* no binders: the root *)
          let (b0, m0) := if kl then (Array.get a 4, Array.get a 5) else (constr:(@refocus $na $nb $bo $nn), m) in
          let r := Names.app h (List.concat [Array.to_list (Array.sub a 0 xi);
                     [Names.app constr:(@here) [na; nb; b0; m0]];
                     Array.to_list (Array.sub a (Int.add xi 1) (Int.sub n (Int.add xi 1)))]) in
          Some (r, Names.app constr:(@eq_refl) [Constr.type c; c])
      | Some (t1 :: ts) =>
          let (ina, iaT, ibT, it) := (Names.int_of_nat na, Names.int_of_nat aT, Names.int_of_nat bT, Names.int_of_nat t1) in
          let bf1 := zup_of aT bT t1 bf in
          let mf1 := if Int.equal it iaT then constr:(S $mf) else mf in
          let (xf2, kf2, lf2) := rebuild_k aT bT bf1 mf1 ts in
          let x2 := restr xf2 bf1 mf1 kf2 lf2 in
          match carrier_place ina iaT ibT tl tr it with
          | Some PFocus => let pf := lift_pf x2 in Some (rhs_of pf, pf)
          | Some PDropped => let pf := shere_pf x2 in Some (rhs_of pf, pf)
          | Some (PKept t1') =>
              let s := constr:(@srestrict_lr $na $nb $aT $bT $tl $tr $bf $mf _ _ (@sunder $aT $bT $t1 $bf $mf $bf $mf (@shere $aT $bT $bf $mf))) in
              let pf := other_pf (zup_of na nb (nat_of_int t1') bo) s x2 in
              match weak_fun na nb fF bo t1' with
              | Some h => match weak_eq pf h with Some r => Some r | None => Some (rhs_of pf, pf) end
              | None => Some (rhs_of pf, pf) end
          | None => None
          end
      | None => None
      end
  end
  end.

(** A family's function along its carrier's [apply], at a descent with
    binders: rebased one binder down ([fk_rebase_apply]), the carrier's
    [apply] lifted under the family's focus, left alone under a sort the
    carrier does not have. *)
Ltac2 peel_fam (wc : wfc) (c : constr) : (constr * constr) option :=
  let (h, a) := Names.split_app c in
  if Bool.neg (if Constr.equal h constr:(@fkleisli) then Int.equal (Array.length a) 13 else false) then None else
  let (aT, bT, s, fF, tT, kt, b, m0, f, x, t) :=
    (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a 5,
     Array.get a 6, Array.get a 7, Array.get a 8, Array.get a 11, Array.get a 12) in
  let (fh, fa) := Names.split_app f in
  if Bool.neg (if Constr.equal fh constr:(@Subst.apply) then Int.equal (Array.length fa) 10 else false) then None else
  let (na, nb, cF, kp, sy, ok, bo, nn, m, ad) :=
    (Array.get fa 0, Array.get fa 1, Array.get fa 2, Array.get fa 3, Array.get fa 4, Array.get fa 5,
     canon_scopes (Array.get fa 6), Array.get fa 7, Array.get fa 8, Array.get fa 9) in
  let wf () := wf_of wc na nb cF kp sy ok in
  match unders x [] with
  | Some (t1 :: ts) =>
      let it := Names.int_of_nat t1 in
      let own := Int.equal it (Names.int_of_nat aT) in
      let gE :=
        if own then
          let wf := wf () in
          Some (constr:(@Subst.apply $na $nb $cF $kp $sy $ok $bo (S $nn) (S $m) (lift $ad)),
                constr:(fun K L y v => @apply_lift_rebase $na $nb $cF $kp $sy $ok $wf $bo $nn $m K L $ad y v), None)
        else match mask_keeps s it with
             | Some false =>
                 let wf := wf () in
                 Some (f, constr:(fun K L y v => @apply_shere $na $nb $cF $kp $sy $ok $wf $bo $nn $m K L $ad y v), None)
             | Some true =>
                 (* a sort the carrier keeps: its payloads weakened along it *)
                 match mask_rank s it with
                 | Some it' =>
                     let st := constr:(@srestrict_lr $na $nb $aT $bT (tl_of $s $aT) (tr_of $s $aT $bT) $b $m0 _ _
                                         (@sunder $aT $bT $t1 $b $m0 $b $m0 (@shere $aT $bT $b $m0))) in
                     let bo' := zup_of na nb (nat_of_int it') bo in
                     let wf := wf () in
                     let e := constr:(fun K L y v => @apply_other $na $nb $cF $kp $sy $ok $wf $bo $bo' (first $st) (second (second $st)) $nn $m $ad K L y v) in
                     let rec strip c n :=
                       if Int.equal n 0 then c else
                       match Constr.Unsafe.kind c with Constr.Unsafe.Prod _ bd => strip bd (Int.sub n 1) | _ => c end in
                     let (_, ea) := Names.split_app (strip (Constr.type e) 4) in
                     let (gh, ga) := Names.split_app (Array.get ea 2) in
                     let g := Names.app gh (Array.to_list (Array.sub ga 0 (Int.sub (Array.length ga) 4))) in
                     Some (g, e, Some it')
                 | None => None
                 end
             | _ => None
             end in
      match gE with
      | Some (g, e, wt) =>
          let x1 := Names.app constr:(@under) [aT; bT; t1; b; m0; b; m0; Names.app constr:(@here) [aT; bT; b; m0]] in
          let b1 := zup_of aT bT t1 b in
          let m1 := if own then constr:(S $m0) else m0 in
          let x2 := rebuild aT bT b1 m1 ts in
          let pf := constr:(@fk_rebase_apply $aT $bT $s $cF $kp $sy $tT $kt _ $b $m0 $b1 $m1 $x1 $f $g $e _ _ $x2 $t) in
          let rhs := lazy_match! Constr.type pf with @eq _ _ ?rhs => rhs end in
          match wt with
          | Some t' =>
              match weak_fun na nb cF bo t' with
              | Some h => match weak_eq pf h with Some r => Some r | None => Some (rhs, pf) end
              | None => Some (rhs, pf) end
          | None => Some (rhs, pf) end
      | None => None
      end
  | _ => None
  end.

(** Each round, every such term one binder down, in one rewrite. *)
(** Whether [p] matches somewhere in the goal (matched in OCaml, without
    an Ltac2 traversal). *)
Ltac2 has_sub (p : pattern) : bool :=
  match Control.case (fun () => Pattern.matches_subterm p (Control.goal ())) with
  | Val _ => true
  | Err _ => false
  end.

(** The closed applications of [skleisli], [apply] and [fkleisli]. *)
Ltac2 rec kl_apps (li : inductive list) (c : constr) (acc : constr list) : constr list :=
  if Names.is_lit li c then acc else
  let acc :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App h _ =>
        if (if Constr.equal h constr:(@skleisli) then true
            else if Constr.equal h constr:(@Subst.apply) then true else Constr.equal h constr:(@fkleisli))
        then (if Constr.Unsafe.is_closed c then c :: acc else acc) else acc
    | _ => acc
    end in
  let r := Ref.ref acc in
  Constr.Unsafe.iter (fun x => Ref.set r (kl_apps li x (Ref.get r))) c;
  Ref.get r.

(** Each such term to the root, its binders one after the other, in one
    proof; all of them in one rewrite (one inside another in a further
    round: as many rounds as substitutions are nested); only when there
    are binders gone under ([cbn] has run) or a carrier's descent. *)
Ltac2 rec push_descents (wc : wfc) : unit :=
  if Bool.or (has_sub pat:(@under _ _ _ _ _ _ _ _)) (has_sub pat:(@restrict_lr _ _ _ _ _ _ _ _ _ _ _)) then
    let step c := match peel_fam wc c with Some x => Some x | None => peel wc c end in
    let chain c :=
      match step c with
      | None => None
      | Some (r, pf) =>
          let ty := Constr.type c in
          let rec go r pf :=
            match step r with
            | Some (r2, pf2) => go r2 (Names.app constr:(@eq_trans) [ty; c; r; r2; pf; pf2])
            | None => (r, pf)
            end in
          Some (go r pf)
      end in
    let cs := kl_apps (Names.lit_inds ()) (Control.goal ()) [] in
    let bt := Names.new_rb () in
    List.iter (fun c => match chain c with
                        | Some (r, pf) => Names.rb_push bt c r pf
                        | None => () end) cs;
    match bt.(Names.rb_eqs) with
    | [] => ()
    | _ => Names.rb_flush bt; push_descents wc
    end
  else ().

(** ** Conversions *)

(** The goal with [f] applied at each subterm it rewrites (and not inside
    the result), changed to it by conversion. *)
Ltac2 rec map_terms (li : inductive list) (f : constr -> constr option) (c : constr) : constr :=
  if Names.is_lit li c then c else
  match f c with
  | Some c' => c'
  | None => Constr.Unsafe.map_with_binders (fun d _ => d) (fun _ x => map_terms li f x) 0 c
  end.

Ltac2 change_terms (f : constr -> constr option) : unit :=
  let g := Control.goal () in
  let g' := map_terms (Names.lit_inds ()) f g in
  if Constr.equal g g' then () else Std.change None (fun _ => g') (Names.concl ()).

(** The user's [svar] of the sort's class instance [sy], as a function
    of the scopes and the variable (a closed body under two binders),
    when the instance is a constant written out. *)
Ltac2 svar_body (sy : constr) : constr option :=
  let (h, _) := Names.split_app sy in
  match Constr.Unsafe.kind h with
  | Constr.Unsafe.Constant _ _ =>
      let r := Names.unfold_head sy in
      let (_, ra) := Names.split_app r in
      if Int.lt (Array.length ra) 5 then None else
      match Constr.Unsafe.kind (Array.get ra 4) with
      | Constr.Unsafe.Lambda _ b1 =>
          match Constr.Unsafe.kind b1 with
          | Constr.Unsafe.Lambda _ b2 => Some b2
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** The user's variable constructor, for the law's [svar_at Bo]. *)
Ltac2 var_ctor (vr : constr) : constr list :=
  let (h, a) := Names.split_app vr in
  if (if Constr.equal h constr:(@svar_at) then Int.equal (Array.length a) 6 else false) then
    match svar_body (Array.get a 4) with
    | Some b => let (f, _) := Names.split_app b in if Constr.Unsafe.is_closed f then [f] else []
    | None => []
    end
  else [].

#[global] Ltac2 Set Names.var_ctor_hook := var_ctor.

(** Step 1: the user's Kleisli function, as [cbn] unfolds the class's,
    written as the class's, for each sort substituted in the goal. *)
Ltac2 fold_kleisli () : unit :=
  let seen := { contents := [] } in
  let _ := Control.case (fun () =>
    multi_match! goal with
    | [ |- context [ @Subst.apply ?na ?nb ?f ?kp _ _ _ _ _ _ ] ] =>
        let g := constr:(@skleisli $na $nb $f $kp) in
        (if List.exist (Constr.equal g) (seen.(contents)) then () else seen.(contents) := g :: seen.(contents));
        Control.zero Not_found
    end) in
  List.iter (fun g =>
    let sk := Names.unfold_head g in
    if Constr.equal sk g then () else
    Names.attempt (fun () => ltac1:(sk gk |- change sk with gk) (Ltac1.of_constr sk) (Ltac1.of_constr g)) (fun _ => ()))
    (seen.(contents)).

(** Step 3: the substitutions at the root, as nodes. *)
(** A node's term family: the user's, when it can be written so (by
    conversion), as the user's terms and adjustments have it. *)
Ltac2 law_term (fF : constr) (bo : constr) (dflt : constr) : constr :=
  match user_family fF bo with Some t => t | None => dflt end.

(** An adjustment's terms written with the node's family: the library's
    lemmas give [sterm Bo] where the user's terms have their own. *)
Ltac2 adj_as (na : constr) (nb : constr) (fF : constr) (bo : constr) (ut : constr) (ad : constr) : constr :=
  let st := Names.app constr:(@sterm) [na; nb; fF; bo] in
  if Constr.equal st ut then ad else
  (* (a match in OCaml first: most adjustments have none) *)
  match Control.case (fun () => Pattern.matches_subterm pat:(@sterm _ _ _ _) ad) with
  | Val _ => replace_c st ut ad
  | Err _ => ad
  end.

Ltac2 node_of (wc : wfc) (na : constr) (nb : constr) (fF : constr) (kp : constr) (sy : constr) (ok : constr) (bo : constr)
    (n : constr) (m : constr) (ad : constr) (t : constr) : constr :=
  let bo := canon_scopes bo in
  let ok := match scopes_parts bo with
            | Some (l, _, r) => canon_ok wc (nat_of_int (List.length l)) (nat_of_int (List.length r)) fF
            | None => ok end in
  let lw := Names.app constr:(@subst_law) [na; nb; fF; kp; sy; ok; wf_of wc na nb fF kp sy ok; bo] in
  let (_, ta) := Names.split_app (Constr.type lw) in
  let ut := law_term fF bo (Array.get ta 0) in
  Names.app constr:(@csubst) [ut; Array.get ta 1; Array.get ta 2; lw; n; m; adj_as na nb fF bo ut (uncast ad); t].

(** The universe constraints [names]'s lemmas on family nodes need, for
    the family [T] (as [Names.univs_node] does for the substituted
    sort). *)
Ltac2 univs_fam (ta : constr array) : unit :=
  let (a0, a1, a2, a3, a4, a5) := (Array.get ta 0, Array.get ta 1, Array.get ta 2, Array.get ta 3, Array.get ta 4, Array.get ta 5) in
  let _ := constr:(@fsubst $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@fsubst_rel $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@fnode_id $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@ffch_apply $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@ffch_fuse $a0 $a1 $a2 $a3 $a4 $a5) in
  ().

(** A family node: its carrier's law at the carrier's bases written out,
    as the carrier's own nodes have it. *)
Ltac2 fam_node (wc : wfc) (aT : constr) (bT : constr) (s : constr) (cF : constr) (kp : constr) (sy : constr) (okc : constr)
    (tT : constr) (kt : constr) (bt : constr) (n : constr) (m : constr) (ad : constr) (t : constr) : constr :=
  let bt := focus0 (canon_scopes bt) in
  let bc := canon_scopes (Names.app constr:(@zsub) [aT; bT; s; bt]) in
  let (cl, cr) := match scopes_parts bc with
                  | Some (l, _, r) => (nat_of_int (List.length l), nat_of_int (List.length r))
                  | None => (constr:(lkept $s $aT), constr:(rkept $s $aT $bT)) end in
  let okc := canon_ok wc cl cr cF in
  let wfc := wf_of wc cl cr cF kp sy okc in
  let lw := constr:(@fam_law $aT $bT $s $cF $kp $sy $tT $kt _ $okc $wfc $bt) in
  let (_, ta) := Names.split_app (Constr.type lw) in
  let (ta0, ta1, ta2, ta3) :=
    match scopes_parts bc with
    | Some (l, _, r) =>
        let lc := Names.app constr:(@subst_law) [nat_of_int (List.length l); nat_of_int (List.length r); cF; kp; sy; okc; wfc; bc] in
        let (_, la) := Names.split_app (Constr.type lc) in
        (law_term cF bc (Array.get la 0), Array.get la 1, Array.get la 2, lc)
    | None => (Array.get ta 0, Array.get ta 1, Array.get ta 2, Array.get ta 3)
    end in
  let args := [ta0; ta1; ta2; ta3; Array.get ta 4; Array.get ta 5] in
  univs_fam (Array.of_list args);
  let ad := uncast ad in
  let ad := match scopes_parts bc with
            | Some (l, _, r) => adj_as (nat_of_int (List.length l)) (nat_of_int (List.length r)) cF bc ta0 ad
            | None => ad end in
  Names.app constr:(@fsubst) (List.append args [lw; n; m; ad; t]).

Ltac2 as_node_with (wc : wfc) (inner : constr -> constr) (li : inductive list) (c : constr) : constr option :=
  if Bool.neg (Constr.Unsafe.is_closed c) then None else
  let (h, a) := Names.split_app c in
  let n := Array.length a in
  let g i := Array.get a i in
  let at_here x := let (xh, _) := Names.split_app x in Constr.equal xh constr:(@here) in
  if (if Constr.equal h constr:(@sub0) then Int.equal n 11 else false) then
    Some (node_of wc (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (inner (g 9)) (inner (g 10)))
  else if (if Constr.equal h constr:(@skleisli) then Int.equal n 11 else false) then
    let (fh, fa) := Names.split_app (g 6) in
    let ga i := Array.get fa i in
    if (if Constr.equal fh constr:(@Subst.apply) then (if Int.equal (Array.length fa) 10 then at_here (g 9) else false) else false)
    then Some (node_of wc (ga 0) (ga 1) (ga 2) (ga 3) (ga 4) (ga 5) (ga 6) (ga 7) (ga 8) (inner (ga 9)) (inner (g 10)))
    else None
  else if (if Constr.equal h constr:(@fkleisli) then Int.equal n 13 else false) then
    let (fh, fa) := Names.split_app (g 8) in
    let ga i := Array.get fa i in
    if (if Constr.equal fh constr:(@Subst.apply) then (if Int.equal (Array.length fa) 10 then at_here (g 11) else false) else false)
    then
      Some (fam_node wc (g 0) (g 1) (g 2) (ga 2) (ga 3) (ga 4) (ga 5) (g 4) (g 5) (g 6)
              (ga 7) (ga 8) (inner (ga 9)) (inner (g 12)))
    else None
  else if (if Constr.equal h constr:(@fsub0) then Int.equal n 14 else false) then
    Some (fam_node wc (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 8) (g 6) (g 7) (g 9)
            (g 10) (g 11) (inner (g 12)) (inner (g 13)))
  else if (if Constr.equal h constr:(@Subst.apply) then (if Int.equal n 14 then at_here (g 12) else false) else false) then
    let (na, nb, fF, kp, sy, ok, bo, nn) := (g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7) in
    Some (node_of wc na nb fF kp sy ok bo nn (g 8) (inner (g 9))
            (Names.app constr:(@svar_at) [na; nb; fF; kp; sy; canon_scopes bo; nn; g 13]))
  else None.

(** Each kind of substitution at the root, a node, an instance at a time
    (the matching is OCaml's; each [change] replaces every occurrence of
    the instance).  The patterns name every argument, in order. *)
Ltac2 rec rounds (p : pattern) (f : constr array -> constr) : unit :=
  if has_sub p then Names.attempt (fun () => Std.change (Some p) f (Names.concl ()); rounds p f) (fun _ => ()) else ().

(** The substitution [c] is, of a family's other sort, as [cbn] leaves it
    or as written: its carrier, Kleisli function, scopes, adjustment and
    term (and its carrier's other sorts' functions). *)
Ltac2 fam_sub_of (c : constr) : (constr * constr * constr * constr * constr * constr * constr) option :=
  let (h, x) := Names.split_app c in
  if (if Constr.equal h constr:(@fkleisli) then Int.equal (Array.length x) 13 else false) then
    let (ha, xa) := Names.split_app (Array.get x 8) in
    if (if Constr.equal ha constr:(@Subst.apply) then Int.equal (Array.length xa) 10 else false) then
      Some (Array.get x 3, Array.get x 5, Array.get xa 5, Array.get xa 7, Array.get xa 8, Array.get xa 9, Array.get x 12)
    else None
  else if (if Constr.equal h constr:(@fsub0) then Int.equal (Array.length x) 14 else false) then
    Some (Array.get x 3, Array.get x 7, Array.get x 8, Array.get x 10, Array.get x 11, Array.get x 12, Array.get x 13)
  else None.

(** The substitution [c] is, of a sort's own family: its sort counts,
    family and Kleisli function, its class, other sorts' functions,
    scopes, adjustment and term. *)
Ltac2 sort_sub_of (c : constr) : (constr array * constr * constr * constr * constr * constr * constr) option :=
  let (h, x) := Names.split_app c in
  if (if Constr.equal h constr:(@skleisli) then Int.equal (Array.length x) 11 else false) then
    let (ha, xa) := Names.split_app (Array.get x 6) in
    if (if Constr.equal ha constr:(@Subst.apply) then Int.equal (Array.length xa) 10 else false) then
      Some (Array.sub xa 0 4, Array.get xa 4, Array.get xa 5, Array.get xa 7, Array.get xa 8, Array.get xa 9, Array.get x 10)
    else None
  else if (if Constr.equal h constr:(@sub0) then Int.equal (Array.length x) 11 else false) then
    Some (Array.sub x 0 4, Array.get x 4, Array.get x 5, Array.get x 7, Array.get x 8, Array.get x 9, Array.get x 10)
  else None.

(** [c] without its casts (the user's notations' type ascriptions, on
    the pieces a rewrite moves). *)
Ltac2 rec strip_casts (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Cast x _ _ => strip_casts x
  | _ => Constr.Unsafe.map strip_casts c
  end.

(** The law's term families [sterm Bo] in [c], as the user's (by
    conversion). *)
Ltac2 rec sterm_as_user (c : constr) : constr :=
  let (h, a) := Names.split_app c in
  if (if Constr.equal h constr:(@sterm) then Int.ge (Array.length a) 4 else false) then
    let rest := List.map sterm_as_user (Array.to_list (Array.sub a 4 (Int.sub (Array.length a) 4))) in
    match user_family (Array.get a 2) (canon_scopes (Array.get a 3)) with
    | Some t =>
        match rest with
        | [] => t
        | x :: rest' =>
            match Constr.Unsafe.kind t with
            | Constr.Unsafe.Lambda _ b =>
                let t1 := Constr.Unsafe.substnl [x] 0 b in
                match rest' with [] => t1 | _ => Names.app t1 rest' end
            | _ => Names.app t rest
            end
        end
    | None => Names.app h (List.append (Array.to_list (Array.sub a 0 4)) rest)
    end
  else Constr.Unsafe.map sterm_as_user c.

(** Beta-reduction of the redexes [names] builds (on a built term, not
    the goal). *)
Ltac2 rec beta_head (f : constr) (args : constr list) : constr :=
  match args with
  | [] => f
  | x :: rest =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda _ b => beta_head (Constr.Unsafe.substnl [x] 0 b) rest
      | _ => Names.app f args
      end
  end.

Ltac2 rec beta_all (c : constr) : constr :=
  let c := Constr.Unsafe.map beta_all c in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => beta_head f (Array.to_list args)
  | _ => c
  end.

Ltac2 const_ref (c : constr) : Std.reference :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => Std.ConstRef k
  | _ => Control.throw Not_found
  end.

(** The first sort's function without the second ([IKl], found from the
    user's [FamKleisli] [kt]): whether it is [kt]'s. *)
Ltac2 rec ikl_has_kt (k : constr) (kt : constr) : bool :=
  match Constr.Unsafe.kind k with
  | Constr.Unsafe.Lambda _ b => ikl_has_kt b kt
  | Constr.Unsafe.Cast b _ _ => ikl_has_kt b kt
  | _ =>
      let (h, a) := Names.split_app k in
      if Constr.equal h constr:(@fkleisli) then
        (if Int.ge (Array.length a) 6 then Constr.equal (Array.get a 5) kt else false)
      else false
  end.

(** The first closed application of [h] in [c]. *)
Ltac2 rec find_app (h : constr) (c : constr) : constr option :=
  let here :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f _ => if Constr.equal f h then (if Constr.Unsafe.is_closed c then Some c else None) else None
    | _ => None
    end in
  match here with
  | Some x => Some x
  | None =>
      let r := Ref.ref None in
      Constr.Unsafe.iter (fun x => match Ref.get r with None => Ref.set r (find_app h x) | Some _ => () end) c;
      Ref.get r
  end.

(** ** Commuting: a substitution of another sort outside a term
    substitution, pushed inside it by the pair's commuting law, the term
    substitution's payloads mapped by it ([comm10_sub0]).  The term
    family's other sorts' functions ([OtherKl]) name the other sort's:
    when it is the outer substitution's, the pair's law is found by
    search. *)
Ltac2 comm_of (wc : wfc) (c : constr) : (constr * constr) option :=
  match fam_sub_of c with
  | None => None
  | Some (cC, kx, okc, n, n', b, u) =>
      match sort_sub_of u with
      | None => None
      | Some (hd, sy, ok, k, k', a, t) =>
          let (na, nb, fF, kp) := (Array.get hd 0, Array.get hd 1, Array.get hd 2, Array.get hd 3) in
          (* the family's one other sort, to its left or to its right: the
             law, the class and functions it states the substitution
             with, and the other sort's substitution it is about *)
          let shape :=
            if Bool.and (Constr.equal na constr:(1)) (Constr.equal nb constr:(0))
            then Some (constr:(@comm10_sub0), constr:(@Weak.sy10), constr:(@Weak.ok10), constr:(@Weak.hb))
            else if Bool.and (Constr.equal na constr:(0)) (Constr.equal nb constr:(1))
            then Some (constr:(@comm01_sub0), constr:(@Weak.sy01), constr:(@Weak.ok01), constr:(@Weak.hb01))
            else None in
          match shape with None => None | Some (lem, syc, okc0, hbc) =>
          let okb := match Constr.Unsafe.kind (fst (Names.split_app ok)) with
                     | Constr.Unsafe.Constant _ _ => Names.unfold_head ok
                     | _ => ok end in
          match find_app constr:(@OkEntry) (uncast okb) with
          | None => None
          | Some e =>
              let (_, es) := Names.split_app e in
              if Int.lt (Array.length es) 10 then None else
              let (s1, eC, ekc, esc, ekx) := (Array.get es 5, Array.get es 6, Array.get es 7, Array.get es 8, Array.get es 9) in
              (* the outer substitution's carrier and Kleisli function: the entry's *)
              if Bool.neg (if Constr.equal cC eC then ikl_has_kt ekx kx else false) then None else
              Names.attempt (fun () =>
                (* the variables as the user's instances have them *)
                let tv := Std.eval_hnf constr:(@svar $na $nb $fF $kp $sy) in
                let lf := constr:(@slaws $na $nb $fF $kp $sy) in
                let wfc := wf_of wc constr:(lkept $s1 0) constr:(rkept $s1 0 0) eC ekc esc okc in
                let pf := constr:($lem $fF $kp $tv $s1 $eC $ekx $ekc $esc _ _ $okc $wfc $lf $n $n' $k $k' $b $a $t) in
                let (_, ea) := Names.split_app (Constr.type pf) in
                (* the law's class and other sorts' functions are the user's,
                   by conversion; the other sort's substitution as the user's
                   Kleisli function *)
                let syl := constr:($syc $fF $kp $tv $lf) in
                let okl := constr:($okc0 $fF $s1 $eC $ekx $ekc $esc) in
                let r := replace_c okl ok (replace_c syl sy (Array.get ea 2)) in
                let r := beta_all (Std.eval_unfold [(const_ref hbc, Std.AllOccurrences)] r) in
                Some (strip_casts (sterm_as_user r), pf)) (fun _ => None)
          end
          end
      end
  end.

(** The closed applications of [fkleisli] and [fsub0]. *)
Ltac2 rec fam_apps (li : inductive list) (c : constr) (acc : constr list) : constr list :=
  if Names.is_lit li c then acc else
  let acc :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App h _ =>
        if (if Constr.equal h constr:(@fkleisli) then true else Constr.equal h constr:(@fsub0))
        then (if Constr.Unsafe.is_closed c then c :: acc else acc) else acc
    | _ => acc
    end in
  let r := Ref.ref acc in
  Constr.Unsafe.iter (fun x => Ref.set r (fam_apps li x (Ref.get r))) c;
  Ref.get r.

(** Each round, every such pair; one inside another in a further round. *)
Ltac2 rec commute_subs (wc : wfc) : unit :=
  if Bool.and (Bool.or (has_sub pat:(@fkleisli _ _ _ _ _ _ _ _ _ _ _ _ _)) (has_sub pat:(@fsub0 _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
              (Bool.or (has_sub pat:(@skleisli _ _ _ _ _ _ _ _ _ _ _)) (has_sub pat:(@sub0 _ _ _ _ _ _ _ _ _ _ _))) then
    let cs := fam_apps (Names.lit_inds ()) (Control.goal ()) [] in
    let bt := Names.new_rb () in
    List.iter (fun c => match comm_of wc c with
                        | Some (r, pf) => Names.rb_push bt c r pf
                        | None => () end) cs;
    match bt.(Names.rb_eqs) with
    | [] => ()
    | _ => Names.rb_flush bt; commute_subs wc
    end
  else ().

Ltac2 subst_nodes () : unit :=
  let wc := new_wfc () in
  push_descents wc;
  commute_subs wc;
  let li := Names.lit_inds () in
  (* a chain [t [a₁] … [aₙ]] at once: the node's term converted too *)
  let rec chain t := match as_node_with wc chain li t with Some n => n | None => t end in
  let flat c := match as_node_with wc chain li c with Some n => n | None => Control.throw Not_found end in
  let app := Names.app in
  let sub x i j := Array.to_list (Array.sub x i j) in
  rounds pat:(@skleisli ?va ?vb ?vc ?vd ?ve ?vf (@Subst.apply ?vg ?vh ?vi ?vj ?vk ?vl ?vm ?vn ?vo ?vp) ?vq ?vr
                (@here ?vs ?vt ?vu ?vv) ?vw)
    (fun x => flat (app constr:(@skleisli)
                      (List.concat [sub x 0 6; [app constr:(@Subst.apply) (sub x 6 10)]; sub x 16 2;
                                    [app constr:(@here) (sub x 18 4)]; [Array.get x 22]])));
  rounds pat:(@fkleisli ?va ?vb ?vc ?vd ?ve ?vf ?vg ?vh (@Subst.apply ?vi ?vj ?vk ?vl ?vm ?vn ?vo ?vp ?vq ?vr) ?vs ?vt
                (@here ?vu ?vv ?vw ?vx) ?vy)
    (fun x => flat (app constr:(@fkleisli)
                      (List.concat [sub x 0 8; [app constr:(@Subst.apply) (sub x 8 10)]; sub x 18 2;
                                    [app constr:(@here) (sub x 20 4)]; [Array.get x 24]])));
  rounds pat:(@Subst.apply ?va ?vb ?vc ?vd ?ve ?vf ?vg ?vh ?vi ?vj ?vk ?vl (@here ?vm ?vn ?vo ?vp) ?vq)
    (fun x => flat (app constr:(@Subst.apply)
                      (List.concat [sub x 0 12; [app constr:(@here) (sub x 12 4)]; [Array.get x 16]])));
  rounds pat:(@sub0 ?va ?vb ?vc ?vd ?ve ?vf ?vg ?vh ?vi ?vj ?vk) (fun x => flat (app constr:(@sub0) (Array.to_list x)));
  rounds pat:(@fsub0 ?va ?vb ?vc ?vd ?ve ?vf ?vg ?vh ?vi ?vj ?vk ?vl ?vm ?vn)
    (fun x => flat (app constr:(@fsub0) (Array.to_list x))).

(** Step 4: [svar_at Bo k v] with the user's constructor. *)
Ltac2 unfold_vars () : unit :=
  if has_sub pat:(@svar_at _ _ _ _ _ _ _ _) then
    let cache := { contents := [] } in
    let body sy :=
      match List.find_opt (fun (s, _) => Constr.equal s sy) (cache.(contents)) with
      | Some (_, b) => b
      | None => let b := svar_body sy in cache.(contents) := (sy, b) :: cache.(contents); b
      end in
    change_terms (fun c =>
      let (h, a) := Names.split_app c in
      if (if Constr.equal h constr:(@svar_at) then Int.equal (Array.length a) 8 else false) then
        match body (Array.get a 4) with
        | Some b =>
            let k := Names.app constr:(@refocus) [Array.get a 0; Array.get a 1; Array.get a 5; Array.get a 6] in
            Some (Constr.Unsafe.substnl [Array.get a 7; k] 0 b)
        | None => None
        end
      else None)
  else ().

#[global] Ltac2 Set Names.names_fold_hook := fold_kleisli.
#[global] Ltac2 Set Names.names_node_hook := subst_nodes.
#[global] Ltac2 Set Names.names_post_hook := unfold_vars.
