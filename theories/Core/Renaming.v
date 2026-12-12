(** * Renamings

    [renaming N M] is the type of renamings from [N] bound variables to
    [M]: it is [adj noterm N M], the adjustments over the family with no
    terms ([noterm]), whose every entry is therefore a variable.  Two may
    go to the same one: contraction is a renaming.  A renaming is written
    with the context forms, as any adjustment is:

    - the identity [⟦ ⟧], [identity];
    - weakening by a name [⟦ \ x as _ ⟧], and by the bound label
      [⟦ \ · as _ ⟧];
    - opening [⟦ · \ x ⟧] and closing [⟦ x \ · ⟧];
    - renaming one name to another [⟦ x \ y ⟧];
    - contracting a name into a variable [⟦ x as w ⟧] (with [w = x⁰], the
      inverse of weakening by [x]);
    - going under a binder, bound or named: [⟦ · | r ⟧], [⟦ x | r ⟧];
    - and composition [s ⨾ r], [s] first.

    A substitution is not one: it has terms.

    [to_adj r] makes one an adjustment of any family (its [pmap] by the
    empty elimination), and [rename r t] and [rename_on r t] apply one
    through the family's [Subst] and [SubstOn] instances: they are
    [subst (to_adj r) t] and [subst_on (to_adj r) t], by name only.
    [rn_var r v] is where [r] sends [v] ([apply_var_to_adj]).

    [r ∷ Γ ⇒ Δ]: [r] sends each entry of [Γ] to an entry of [Δ] with the
    same value.  It is [Context.vrel] at [r]: read off [apply_var], it
    names no family of terms.

    [names] reads a renaming as the adjustment it is, and [to_adj] of one
    as a mapped adjustment ([GPMap.pmap]); an equation between renamings
    is one between adjustments.  It shows a renaming mapped (its
    payloads, of which it has none, mapped by another sort's
    substitution, under that sort's binder say) as the renaming, and a
    substitution whose adjustment is a renaming of renaming atoms as
    [rename]. *)
From Stdlib Require Import String StrictProp List Bool Arith.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed GPMap NamesLaws VMap Context SingleNames.

(** The family with no terms. *)
Definition noterm (K : nat) : Set := Empty_set.

Abbreviation renaming N M := (adj noterm N M).

(** ** Where a variable goes *)

Definition rn_var {N M} (r : renaming N M) (v : var N) : var M :=
  match apply_var r v with Rename w => w | Bind u _ => match u with end end.

Lemma apply_var_rn {N M} (r : renaming N M) (v : var N) : apply_var r v = Rename (rn_var r v).
Proof. unfold rn_var; destruct (apply_var r v) as [w|K u ρ]; [reflexivity|destruct u]. Qed.

Lemma apply_rn_var {N M} (r : renaming N M) (v : var N) : apply r v = inl (var_raw (rn_var r v)).
Proof. rewrite <- to_target_apply_var, apply_var_rn; reflexivity. Qed.

(** ** As adjustments of any family *)

Definition noterm_elim {T : nat -> Type} (K : nat) (u : noterm K) : T K := match u with end.

Abbreviation to_adj r := (pmap (@noterm_elim _) r).

Theorem apply_var_to_adj {T : nat -> Type} {N M} (r : renaming N M) (v : var N) :
  apply_var (pmap (@noterm_elim T) r) v = Rename (rn_var r v).
Proof.
  apply apply_var_rename.
  assert (Ep : adj_raw (pmap (@noterm_elim T) r) = rmap (pmapf (@noterm_elim T)) (adj_raw r))
    by reflexivity.
  rewrite Ep, rapply_rmap.
  pose proof (apply_rn_var r v) as A; unfold apply in A; rewrite A; reflexivity.
Qed.

(** [pmap] on the primitive constructors, and the forms of renamings as
    primitives. *)
Section PMapPrim.

Context {T U : nat -> Type} (h : forall K, T K -> U K).

Lemma pmap_out_free {N M} x (a : adj T N M) : pmap h (out_free x a) = out_free x (pmap h a).
Proof. apply adj_eq; exact (rmap_push_outer _ _ _). Qed.

Lemma pmap_out_bound {N M} (a : adj T N M) : pmap h (out_bound a) = out_bound (pmap h a).
Proof. apply adj_eq; exact (rmap_push_outer _ _ _). Qed.

Lemma pmap_in_free {N M} x (w : var M) (a : adj T N M) : pmap h (in_free x (Rename w) a) = in_free x (Rename w) (pmap h a).
Proof. apply adj_eq; exact (rmap_push_inner _ _ _ _). Qed.

Lemma pmap_in_bound {N M} (w : var M) (a : adj T N M) : pmap h (in_bound (Rename w) a) = in_bound (Rename w) (pmap h a).
Proof. apply adj_eq; exact (rmap_push_inner _ _ _ _). Qed.

Lemma pmap_lift {N M} (a : adj T N M) : pmap h ⟦ · | a ⟧ = ⟦ · | pmap h a ⟧.
Proof. apply adj_eq; exact (rmap_lift _ _ _). Qed.

Lemma pmap_lift_free {N M} x (a : adj T N M) : pmap h ⟦ x | a ⟧ = ⟦ x | pmap h a ⟧.
Proof. apply adj_eq; exact (rmap_lift _ _ _). Qed.

End PMapPrim.

Section Forms.

Context {T : nat -> Type} {N : nat}.

Lemma form_weaken x : (⟦ \ x as _ ⟧ : adj T N N) = out_free x identity.
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_weaken_bound : (⟦ \ · as _ ⟧ : adj T N (S N)) = out_bound identity.
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_open x : (⟦ · \ x ⟧ : adj T (S N) N) = in_bound (Rename (fvar x 0)) (out_free x identity).
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_close x : (⟦ x \ · ⟧ : adj T N (S N)) = in_free x (Rename bvar0) (out_bound identity).
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_rename x y : (⟦ x \ y ⟧ : adj T N N) = in_free x (Rename (fvar y 0)) (out_free y identity).
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_contract x (w : var N) : (⟦ x as w ⟧ : adj T N N) = in_free x (Rename w) identity.
Proof. apply adj_eq; reflexivity. Qed.

End Forms.

(** The forms of renamings, as adjustments of any family: the same
    forms.  [names] needs none of these; they are for proofs that rewrite. *)
Section ToAdj.

Context {T : nat -> Type}.

Local Ltac prim :=
  rewrite ?form_weaken, ?form_weaken_bound, ?form_open, ?form_close, ?form_rename, ?form_contract,
    ?pmap_in_free, ?pmap_in_bound, ?pmap_out_free, ?pmap_out_bound, (pmap_identity (@noterm_elim T)); reflexivity.

Lemma to_adj_id {N} : to_adj (identity : renaming N N) = (identity : adj T N N).
Proof. apply pmap_identity. Qed.

Lemma to_adj_weaken {N} x : to_adj (⟦ \ x as _ ⟧ : renaming N N) = (⟦ \ x as _ ⟧ : adj T N N).
Proof. prim. Qed.

Lemma to_adj_weaken_bound {N} : to_adj (⟦ \ · as _ ⟧ : renaming N (S N)) = (⟦ \ · as _ ⟧ : adj T N (S N)).
Proof. prim. Qed.

Lemma to_adj_open {N} x : to_adj (⟦ · \ x ⟧ : renaming (S N) N) = (⟦ · \ x ⟧ : adj T (S N) N).
Proof. prim. Qed.

Lemma to_adj_close {N} x : to_adj (⟦ x \ · ⟧ : renaming N (S N)) = (⟦ x \ · ⟧ : adj T N (S N)).
Proof. prim. Qed.

Lemma to_adj_rename {N} x y : to_adj (⟦ x \ y ⟧ : renaming N N) = (⟦ x \ y ⟧ : adj T N N).
Proof. prim. Qed.

Lemma to_adj_contract {N} x w : to_adj (⟦ x as w ⟧ : renaming N N) = (⟦ x as w ⟧ : adj T N N).
Proof. prim. Qed.

Lemma to_adj_lift {N M} (r : renaming N M) : to_adj (⟦ · | r ⟧ : renaming (S N) (S M)) = (⟦ · | to_adj r ⟧ : adj T (S N) (S M)).
Proof. apply pmap_lift. Qed.

Lemma to_adj_lift_free {N M} x (r : renaming N M) : to_adj (⟦ x | r ⟧ : renaming N M) = (⟦ x | to_adj r ⟧ : adj T N M).
Proof. apply pmap_lift_free. Qed.

Lemma to_adj_compose {N M K} (r : renaming M K) (s : renaming N M) :
  to_adj (compose r s) = (compose (to_adj r) (to_adj s) : adj T N K).
Proof. apply pmap_compose. Qed.

(** A renaming's payloads mapped (as a substitution going under another
    sort's binder maps them): the renaming.  [names] shows them so
    itself ([pmap_noterm]); this is for proofs that rewrite. *)
Lemma pmap_to_adj {U : nat -> Type} (h : forall K, T K -> U K) {N M} (r : renaming N M) :
  pmap h (to_adj r) = to_adj r.
Proof. rewrite pmap_pmap; apply pmap_ext; intros k []. Qed.

(** Any map of a renaming's payloads, of which it has none: the
    renaming. *)
Lemma pmap_noterm {U : nat -> Type} (h : forall K, noterm K -> U K) {N M} (r : renaming N M) :
  to_adj r = pmap h r.
Proof. apply pmap_ext; intros k []. Qed.

End ToAdj.

(** ** Applying a renaming *)

Abbreviation rename r := (subst (to_adj r)).

Abbreviation rename_on r := (subst_on (to_adj r)).

(** A variable goes where the renaming sends it. *)
Lemma rename_var {T tv} {Sb : Subst T tv} {N M} (r : renaming N M) (v : var N) : rename r (tv N v) = tv M (rn_var r v).
Proof.
  rewrite (sl_var _ _ _ (@subst_law T tv Sb)); unfold Indexed.eval; rewrite apply_var_to_adj; reflexivity.
Qed.

(** A variable a renaming sends somewhere is the variable renamed:
    [names] reads [tv M (rn_var r v)] as [rename r (tv N v)]
    ([SingleNames.var_laws]). *)
Lemma tv_rn_var {T tv} {Sb : Subst T tv} {N M} (r : renaming N M) (v : var N) : tv M (rn_var r v) = rename r (tv N v).
Proof. symmetry; apply rename_var. Qed.

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

#[global] Ltac2 Set SingleNames.var_laws as prev := fun () => (pat:(@rn_var), constr:(@rn_var), constr:(@tv_rn_var)) :: prev ().

(** ** Renamings between contexts *)

(** [r] sends each entry of [Γ] to an entry of [Δ] with the same value. *)
Notation "r ∷ Γ ⇒ Δ" := (vrel r Γ Δ)
  (at level 70, Γ at next level, Δ at next level, format "r  ∷  Γ  ⇒  Δ").

(** That is, [Γ]'s entries are [Δ]'s where [r] sends them. *)
Lemma crel_renaming_iff {V} (r : renaming 0 0) (Γ Δ : ctx V) :
  r ∷ Γ ⇒ Δ <-> forall v A, has Γ v A -> has Δ (rn_var r v) A.
Proof. unfold vrel, All, vhas; split; intros H v A Hv; specialize (H v A Hv); rewrite apply_var_rn in *; exact H. Qed.

(** Over any family, a renaming between contexts is one of [is_var]. *)
Lemma crel_renaming_is_var {T tv} {Sb : Subst T tv} {V} (r : renaming 0 0) (Γ Δ : ctx V) :
  r ∷ Γ ⇒ Δ -> crel (Sb := Sb) is_var (to_adj r) Γ Δ.
Proof.
  intros H v A Hv; exists (rn_var r v); split; [apply rename_var|].
  exact (proj1 (crel_renaming_iff r Γ Δ) H v A Hv).
Qed.

(** ** Kits

    What a judgement [P] needs for [names] to work on its relation goals
    ([σ ∷ Γ ⇒[P] Δ]): the variable rule, and stability along renamings
    ([kit_ren]: a judgement renamed by [r], which sends the source's
    entries to the target's, holds in the target).  Weakening, the
    identity and going under a binder follow ([kit_wk], [crel_wk_kit],
    [crel_id_kit], [crel_lift_kit]).  For a typing judgement, its
    renaming lemma gives the kit ([kit_of_ren]).  A user registers their
    judgement's kit as an instance. *)
Class Kit {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (P : ctx V -> T 0 -> V -> Prop) : Prop := {
  kit_var : forall Δ v A, has Δ v A -> P Δ (tv 0 v) A;
  kit_ren : forall (r : renaming 0 0) Δ Δ' t A, r ∷ Δ ⇒ Δ' -> P Δ t A -> P Δ' (rename r t) A }.

Section Kits.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

(** The renaming lemma, with the variable rule, is a kit. *)
Definition kit_of_ren P (Hv : forall Δ v A, has Δ v A -> P Δ (tv 0 v) A) (Hr : stable_along P is_var P) : Kit (Sb := Sb) (V := V) P :=
  {| kit_var := Hv; kit_ren := fun r Δ Δ' t A Hc H => Hr Δ t A H (to_adj r) Δ' (crel_renaming_is_var r Δ Δ' Hc) |}.

#[export] Instance is_var_kit : Kit (Sb := Sb) (V := V) is_var.
Proof. apply kit_of_ren; [intros Δ v A H; exists v; split; [reflexivity|exact H]|apply is_var_along]. Defined.

Lemma kit_wk P {K : Kit (Sb := Sb) P} : wk_stable (V := V) P.
Proof.
  intros Δ t A y B H.
  assert (Hc : (⟦ \ y as _ ⟧ : renaming 0 0) ∷ Δ ⇒ ctx_cons Δ y B) by (apply vrel_wk_id, vrel_id).
  pose proof (kit_ren _ Δ (ctx_cons Δ y B) t A Hc H) as H'.
  rewrite to_adj_weaken in H'; exact H'.
Qed.

(** Along a renaming of the target. *)
Lemma crel_ren_kit P {K : Kit (Sb := Sb) P} (r : renaming 0 0) σ Γ Δ Δ' :
  r ∷ Δ ⇒ Δ' -> crel P σ Γ Δ -> crel P (compose (to_adj r) σ) Γ (Δ' : ctx V).
Proof.
  intros Hr H v A Hv; rewrite <- (sl_comp _ _ _ (@subst_law T tv Sb)).
  apply (kit_ren r Δ Δ'); [exact Hr|apply H, Hv].
Qed.

(** Past an empty binding the target adds: an equivalence (its inverse
    contracts the binding away). *)
Lemma crel_wk_skip_kit P {K : Kit (Sb := Sb) P} σ Γ Δ y :
  crel P σ Γ Δ -> crel P (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_skip (Δ : ctx V) y).
Proof.
  intros H; assert (Hr : (⟦ \ y as _ ⟧ : renaming 0 0) ∷ Δ ⇒ ctx_skip Δ y) by (apply vrel_wk_skip_id, vrel_id).
  pose proof (crel_ren_kit P _ σ Γ Δ _ Hr H) as R; rewrite to_adj_weaken in R; exact R.
Qed.

Lemma crel_wk_skip_inv_kit P {K : Kit (Sb := Sb) P} σ Γ Δ y :
  crel P (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_skip (Δ : ctx V) y) -> crel P σ Γ Δ.
Proof.
  intros H; assert (Hr : (⟦ y as (fvar y 0) ⟧ : renaming 0 0) ∷ ctx_skip Δ y ⇒ Δ)
    by (apply vrel_contract_skip).
  pose proof (crel_ren_kit P _ _ Γ _ _ Hr H) as R.
  rewrite to_adj_contract, compose_assoc, compose_contract_weaken, compose_identity_l in R; exact R.
Qed.

Theorem crel_wk_skip_iff P {K : Kit (Sb := Sb) P} σ Γ Δ y :
  crel P (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_skip (Δ : ctx V) y) <-> crel P σ Γ Δ.
Proof. split; [apply crel_wk_skip_inv_kit|apply crel_wk_skip_kit]; exact K. Qed.

Lemma crel_wk_skip_id_kit P {K : Kit (Sb := Sb) P} Γ Δ y :
  crel P identity Γ Δ -> crel P ⟦ \ y as _ ⟧ Γ (ctx_skip (Δ : ctx V) y).
Proof. intros H; pose proof (crel_wk_skip_kit P _ Γ Δ y H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

(** Forgetting an entry's value, the one step that is not an
    equivalence: an empty binding holds less. *)
Lemma crel_forget_kit P {K : Kit (Sb := Sb) P} σ Γ Δ y B :
  crel P σ Γ (ctx_skip (Δ : ctx V) y) -> crel P σ Γ (ctx_cons Δ y B).
Proof.
  intros H; assert (Hr : (identity : renaming 0 0) ∷ ctx_skip Δ y ⇒ ctx_cons Δ y B) by (apply vrel_forget).
  pose proof (crel_ren_kit P _ σ Γ _ _ Hr H) as R; rewrite to_adj_id, compose_identity_l in R; exact R.
Qed.

(** Past an entry the target adds: its value forgotten, then past the
    empty binding. *)
Lemma crel_wk_kit P {K : Kit (Sb := Sb) P} σ Γ Δ y B :
  crel P σ Γ Δ -> crel P (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_cons Δ y (B : V)).
Proof. intros H; exact (crel_forget_kit P _ _ _ _ _ (crel_wk_skip_kit P _ _ _ _ H)). Qed.

Lemma crel_wk_id_kit P {K : Kit (Sb := Sb) P} Γ Δ y B :
  crel P identity Γ Δ -> crel P ⟦ \ y as _ ⟧ Γ (ctx_cons Δ y (B : V)).
Proof. intros H; pose proof (crel_wk_kit P _ Γ Δ y B H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

Lemma crel_id_kit P {K : Kit (Sb := Sb) P} (Γ : ctx V) : crel P identity Γ Γ.
Proof. apply crel_id; intros v A H; apply kit_var, H. Qed.

(** Under a binder, by the kit: [σ] lifted past [x] in the source and
    [y] in the target, the entries' values equal. *)
Lemma crel_lift_kit P {K : Kit (Sb := Sb) P} σ Γ Δ x y (A B : V) :
  B = A -> crel P σ Γ Δ -> crel P ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y B).
Proof. intros ->; apply crel_under; [apply kit_var, has_here|apply (kit_wk P)]. Qed.

End Kits.

(** ** [names] on renamings

    [names] reads a renaming as the adjustment it is, and [to_adj r] as
    [r] mapped ([GPMap.pmap]), so [rename r t] is a substitution as any
    other.  What it leaves, it shows with [rename] where it can: a
    substitution [subst A t] (or [subst_on A t]) whose adjustment is made
    of forms with no terms over atoms [to_adj r] becomes [rename R t],
    [R] being [A] with [to_adj] taken off its atoms; the equation
    [to_adj R = A] is proved by [names] on it alone, without this last
    step. *)

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** A renaming mapped, [pmap h r] (as [names] reads [to_adj r <&> h],
    a map of [to_adj r]): shown as [to_adj r]. *)
#[global] Ltac2 Set Names.pmap_atom as prev := fun tT tU h n m x =>
  if Constr.equal tT constr:(noterm) then
    let ne := constr:(@noterm_elim) in
    let neU := Names.app ne [tU] in
    if Constr.equal h neU then None else
    Some (Names.app constr:(@pmap) [tT; tU; neU; n; m; x], Names.app constr:(@pmap_noterm) [tU; h; n; m; x])
  else prev tT tU h n m x.

(** [x] is [to_adj r] at the family [t]: [Some r]. *)
Ltac2 rn_atom (t : constr) (x : constr) : constr option :=
  let (f, a) := Names.split_app x in
  if (if Constr.equal f constr:(@pmap) then Int.equal (Array.length a) 6 else false) then
    let (hf, ha) := Names.split_app (Array.get a 2) in
    if (if Constr.equal hf constr:(@noterm_elim) then Int.equal (Array.length ha) 1 else false)
    then (if Constr.equal (Array.get ha 0) t then Some (Array.get a 5) else None)
    else None
  else None.

(** [a], an adjustment of the family [t], as a renaming: its atoms
    [to_adj r] made [r] and [t] made [noterm]; [None] when it has no such
    atom, is one, or is not a renaming (it does not type check). *)
Ltac2 rn_unmap (t : constr) (a : constr) : constr option :=
  match rn_atom t a with
  | Some _ => None
  | None =>
      let li := Names.lit_inds () in
      let ne := constr:(@noterm_elim) in
      (* a look for [noterm_elim] first, labels skipped: most nodes have
         no renaming atom *)
      let rec has x :=
        if Names.is_lit li x then false else
        if Constr.equal x ne then true else
        match Constr.Unsafe.kind x with
        | Constr.Unsafe.App f b => if has f then true else Array.exist has b
        | Constr.Unsafe.Lambda bd b => if has (Constr.Binder.type bd) then true else has b
        | Constr.Unsafe.Prod bd b => if has (Constr.Binder.type bd) then true else has b
        | _ => false
        end in
      if Bool.neg (has a) then None else
      let found := { contents := false } in
      let rec go x :=
        if Names.is_lit li x then x else
        if Constr.equal x t then constr:(noterm) else
        match rn_atom t x with
        | Some r => found.(contents) := true; r
        | None => Constr.Unsafe.map go x
        end in
      let r := go a in
      if found.(contents) then
        (* a renaming only if it type checks: a term entry, or an atom of
           the family, does not at [noterm] *)
        match Constr.Unsafe.check r with Val r => Some r | Err _ => None end
      else None
  end.

(** The adjustments of the substitutions in the goal, closed and not
    under a binder: for each, its family, scopes and itself, once. *)
Ltac2 rn_nodes () : (constr * constr * constr * constr) list :=
  let acc := { contents := [] } in
  let add t n m a c :=
    if List.exist (fun (_, _, _, a') => Constr.equal a a') (acc.(contents)) then ()
    else if Constr.Unsafe.is_closed c then acc.(contents) := (t, n, m, a) :: acc.(contents) else () in
  let li := Names.lit_inds () in
  let rec go c :=
    if Names.is_lit li c then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        let n := Array.length a in
        (if (if Constr.equal f constr:(@subst) then Int.equal n 7 else false) then
           add (Array.get a 0) (Array.get a 3) (Array.get a 4) (Array.get a 5) c
         else if (if Constr.equal f constr:(@subst_on) then Int.equal n 9 else false) then
           add (Array.get a 0) (Array.get a 5) (Array.get a 6) (Array.get a 7) c
         else ());
        go f; Array.iter go a
    | Constr.Unsafe.Prod bd b => go (Constr.Binder.type bd); go b
    | Constr.Unsafe.Cast x _ _ => go x
    | _ => ()
    end in
  go (Control.goal ());
  List.rev (acc.(contents)).

(** Each substitution that is a renaming's, shown as one: its
    adjustment [A] made [to_adj R], their equation proved by [names] on
    it alone (an equation between adjustments, [to_adj] of forms read as
    the forms mapped). *)
Ltac2 rn_show () : unit :=
  if Bool.neg (SingleNames.occurs pat:(@noterm_elim) constr:(@noterm_elim)) then () else
  let eqs := List.fold_left (fun eqs (t, n, m, a) =>
    match rn_unmap t a with
    | None => eqs
    | Some r =>
        let e := Fresh.in_goal @rn_e in
        let a' := '(@pmap noterm $t (@noterm_elim $t) $n $m $r) in
        match Control.case (fun () =>
          let goal := '(@eq (adj $t $n $m) $a' $a) in
          Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier e))) goal
            (Some (fun () => SingleNames.names_fwd (); Control.enter SingleNames.eq_same; Control.enter (fun () => Control.zero Not_found)))))
        with
        | Val _ => let pe := Control.hyp e in (a, a', '(eq_sym $pe), e) :: eqs
        | Err _ => eqs
        end
    end) [] (rn_nodes ()) in
  match eqs with
  | [] => ()
  | _ =>
      Names.rewrite_many (List.map (fun (l, r, p, _) => (l, r, p)) eqs);
      Control.enter (fun () => Std.clear (List.map (fun (_, _, _, e) => e) eqs))
  end.

#[global] Ltac2 Set SingleNames.names_hook as prev := fun () => prev (); Control.enter rn_show.

(** *** Relation goals on contexts

    [crel] as a kind of relation for [names] ([SingleNames.relk]): split
    over [&] ([crel_cons_entry]), and the judgement's kit ([Kit]) for the
    identity, binders and weakenings. *)
Ltac2 crel_kind () : SingleNames.relk := {
  SingleNames.r_rel := constr:(@crel); SingleNames.r_n := 8; SingleNames.r_p := 4;
  SingleNames.r_cons := constr:(@ctx_cons); SingleNames.r_skip := constr:(@ctx_skip); SingleNames.r_empty := constr:(@ctx_empty);
  SingleNames.r_split := (fun () => apply crel_cons_entry);
  SingleNames.r_skip_split := (fun () => apply crel_skip_intro);
  SingleNames.r_nil := (fun () => apply crel_empty);
  SingleNames.r_kit := (fun a => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                 '(@Kit $tT $tv $sb $v $p));
  SingleNames.r_key := (fun a => Array.get a (4));
  SingleNames.r_eq := (fun a t' => let (tT, tv, sb, v, p, sg, g, d) :=
                         (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a 5, Array.get a 6, Array.get a 7) in
                       '(@crel_eq $tT $tv $sb $v $p $sg $t' $g $d _ _));
  SingleNames.r_wk := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                   '(@crel_wk_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_wk_id := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                      '(@crel_wk_id_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_wk_skip := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                        '(@crel_wk_skip_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_wk_skip_id := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                           '(@crel_wk_skip_id_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_id := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                   '(@crel_id_kit $tT $tv $sb $v $p $kt _));
  SingleNames.r_lift := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                     '(@crel_lift_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_lift_eq := (fun _ aa bb => '($bb = $aa));
  SingleNames.r_noid := (fun () => apply crel_id);
  SingleNames.r_evar := (fun p kt => '(@kit_var _ _ _ _ $p $kt _ _ _ _))
}.

#[global] Ltac2 Set SingleNames.rel_kinds as prev := fun () => crel_kind () :: prev ().

(** *** Renamings between contexts

    [vrel] ([r ∷ Γ ⇒ Δ])
    as a kind of relation, with no kit: its lemmas need none.  An
    entry's goal, [vhas Δ (apply_var σ x⁰) A], is made by the pass and
    then looked up. *)
Ltac2 vrel_kind () : SingleNames.relk := {
  SingleNames.r_rel := constr:(@vrel); SingleNames.r_n := 5; SingleNames.r_p := 1;
  SingleNames.r_cons := constr:(@ctx_cons); SingleNames.r_skip := constr:(@ctx_skip); SingleNames.r_empty := constr:(@ctx_empty);
  SingleNames.r_split := (fun () => apply vrel_cons_entry);
  SingleNames.r_skip_split := (fun () => apply vrel_skip_intro);
  SingleNames.r_nil := (fun () => apply vrel_empty);
  SingleNames.r_kit := (fun _ => constr:(True));
  SingleNames.r_key := (fun a => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vhas $tT $v));
  SingleNames.r_eq := (fun a t' => let (tT, v, sg, g, d) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                       '(@vrel_eq $tT $v $sg $t' $g $d _ _));
  SingleNames.r_wk := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_wk $tT $v));
  SingleNames.r_wk_id := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_wk_id $tT $v));
  SingleNames.r_wk_skip := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_wk_skip $tT $v));
  SingleNames.r_wk_skip_id := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_wk_skip_id $tT $v));
  SingleNames.r_id := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_id $tT $v _));
  SingleNames.r_lift := (fun a _ => let (tT, v) := (Array.get a 0, Array.get a 1) in '(@vrel_lift $tT $v));
  SingleNames.r_lift_eq := (fun _ aa bb => '($bb = $aa));
  SingleNames.r_noid := (fun () => apply vrel_id);
  SingleNames.r_evar := (fun _ _ => '(@vhas_rename _ _ _ _ _ _))
}.

#[global] Ltac2 Set SingleNames.rel_kinds as prev := fun () => vrel_kind () :: prev ().
