(** Substitution by an adjustment on the one-sort core, on System F. *)
From Stdlib Require Import List StrictProp String Lia.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import GPMap Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute.
From ShiftedNames.Tests Require Import SingleTests.
Import ListNotations.
Open Scope string_scope.

(** Substitution of terms (sort 1) and of types (sort 0); [Bo] the other
    sort's scope. *)
Abbreviation tmsub Bo a F := (@asub _ sysF 1 stt Bo csF kl_tm _ _ a F).
Abbreviation tysub Bo a F := (@asub _ sysF 0 stt Bo csF kl_ty _ _ a F).

Definition Bo1 : vec 2 := pair 1 (pair 0 tt).
Definition u1 : tm 1 0 := lam (tyvar bvar0) (tmvar (fvar "y" 0)).
Definition a1 : adj (pterm sysF 1 Bo1) 0 0 := ⟦ "x" := u1 ⟧.

(** Under a type binder, the payload's free type variable shifted. *)
Goal kl_tm (tmsub Bo1 a1 (fnth sysF 1)) (tlam (tmvar (fvar "x" 0))) = tlam (lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0))).
Proof. reflexivity. Qed.

Definition A2 : ty 0 := tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0)).
Definition Bo2 : vec 2 := pair 0 (pair 3 tt).
Definition a2 : adj (pterm sysF 0 Bo2) 0 0 := ⟦ "X" := A2 ⟧.

Goal kl_tm (tysub Bo2 a2 (fnth sysF 1)) (tlam (lam (tyall (tyarr (tyvar (fvar "X" 0)) (tyvar bvar0))) (tmvar bvar0)))
     = tlam (lam (tyall (tyarr (tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0))) (tyvar bvar0))) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** The traversal goes through the structure by [cbn]. *)
Goal forall (u : tm 1 3),
  kl_tm (tysub Bo2 a2 (fnth sysF 1)) (app (tmvar bvar0) (tlam u)) = app (tmvar bvar0) (tlam (kl_tm (up 0 (tysub Bo2 a2 (fnth sysF 1))) u)).
Proof. intros; cbn; reflexivity. Qed.

(** A term substitution does not enter a type annotation. *)
Goal forall (A : ty 1), kl_tm (tmsub Bo1 a1 (fnth sysF 1)) (lam A (tmvar bvar0)) = lam A (tmvar bvar0).
Proof. intros; reflexivity. Qed.

(** ** Laws *)
Lemma sysF_all : kl_all sysF ksF csF.
Proof. intros [|[|o]] Ho; [exact ty_laws|exact tm_laws|cbn in Ho; lia]. Qed.

(** Substituting the identity, for types in terms and for terms. *)
Example tysub_id {N} Bo (t : tm @ restr (f_mask (fnth sysF 1)) 2 (upd 2 0 N Bo)) : kl_tm (tysub Bo identity (fnth sysF 1)) t = t.
Proof. exact (asub_id sysF 0 stt Bo csF ksF sysF_all (fnth sysF 1) kl_tm tm_laws t). Qed.

Example tmsub_id {N} Bo (t : tm @ restr (f_mask (fnth sysF 1)) 2 (upd 2 1 N Bo)) : kl_tm (tmsub Bo identity (fnth sysF 1)) t = t.
Proof. exact (asub_id sysF 1 stt Bo csF ksF sysF_all (fnth sysF 1) kl_tm tm_laws t). Qed.

(** Under a binder of the substituted sort, the lifted adjustment; the
    type annotation is not entered. *)
Example tmsub_lam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (A : ty (first Bo)) (u : tm (first Bo) (S N)) :
  kl_tm (tmsub Bo a (fnth sysF 1)) (lam A u) = lam A (kl_tm (tmsub Bo (lift a) (fnth sysF 1)) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 1 stt Bo csF ksF sysF_all a (fnth sysF 1) kl_tm tm_laws). Qed.

Example tysub_tlam {N M} Bo (a : adj (pterm sysF 0 Bo) N M) (u : tm (S N) (first (second Bo))) :
  kl_tm (tysub Bo a (fnth sysF 1)) (tlam u) = tlam (kl_tm (tysub Bo (lift a) (fnth sysF 1)) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 0 stt Bo csF ksF sysF_all a (fnth sysF 1) kl_tm tm_laws). Qed.

(** Substituting twice is substituting the composite, for terms and for
    types in terms. *)
Example tmsub_comp {N M P} Bo (a : adj (pterm sysF 1 Bo) N M) (b : adj (pterm sysF 1 Bo) M P)
    (t : tm @ restr (f_mask (fnth sysF 1)) 2 (upd 2 1 N Bo)) :
  kl_tm (tmsub Bo b (fnth sysF 1)) (kl_tm (tmsub Bo a (fnth sysF 1)) t) = kl_tm (tmsub Bo (compose b a) (fnth sysF 1)) t.
Proof. exact (asub_comp sysF 1 stt Bo csF ksF sysF_all sysF_vars b a (fnth sysF 1) kl_tm tm_laws _ _ _ t). Qed.

Example tysub_comp {N M P} Bo (a : adj (pterm sysF 0 Bo) N M) (b : adj (pterm sysF 0 Bo) M P)
    (t : tm @ restr (f_mask (fnth sysF 1)) 2 (upd 2 0 N Bo)) :
  kl_tm (tysub Bo b (fnth sysF 1)) (kl_tm (tysub Bo a (fnth sysF 1)) t) = kl_tm (tysub Bo (compose b a) (fnth sysF 1)) t.
Proof. exact (asub_comp sysF 0 stt Bo csF ksF sysF_all sysF_vars b a (fnth sysF 1) kl_tm tm_laws _ _ _ t). Qed.

(** Under a type binder, a term substitution is that of the adjustment
    whose payloads are weakened past it. *)
Example tmsub_tlam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (u : tm (S (first Bo)) N) :
  kl_tm (tmsub Bo a (fnth sysF 1)) (tlam u)
  = tlam (kl_tm (tmsub (upd 2 0 (S (get 2 0 Bo)) Bo) (pmap (wkp sysF 1 csF ksF Bo _ (lebo_S 1 0 Bo)) a) (fnth sysF 1)) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_other sysF 1 stt csF ksF sysF_all sysF_vars Bo _ (lebo_S 1 0 Bo) a (fnth sysF 1) kl_tm tm_laws). Qed.

(** The weakened payloads compute. *)
Goal kl_tm (tmsub (upd 2 0 (S (get 2 0 Bo1)) Bo1) (pmap (wkp sysF 1 csF ksF Bo1 _ (lebo_S 1 0 Bo1)) a1) (fnth sysF 1)) (tmvar (fvar "x" 0))
     = lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0)).
Proof. reflexivity. Qed.

(** ** Types and terms commute

    [t[u/x]{A/X} = t{A/X}[u{A/X}/x]]: a term substitution [a] (payloads
    at type scope [NT]) then a type substitution [b], or [b] then [a] with
    [b] on its payloads.  The type substitution's payloads, types, have
    no term scope: it starts from scope [0] there. *)
Section Commute.
Context {NT MT Na Ma : nat} (b : adj (pterm sysF 0 (zeros 2)) NT MT) (a : adj (pterm sysF 1 (pair NT (pair 0 tt))) Na Ma).

Abbreviation tysubz b K := (rsub (araw sysF 0 stt (zeros 2) csF kl_ty b) (rz (f_mask (fnth sysF 1)) 2 0 NT MT K)).

Let Ba : vec 2 := pair NT (pair 0 tt).
Let Ba' : vec 2 := pair MT (pair 0 tt).
Lemma Hn : NT <= get 2 0 Ba. Proof. cbn; lia. Qed.
Lemma Hj : get 2 0 Ba' = get 2 0 Ba - NT + MT. Proof. cbn; lia. Qed.
Lemma Hle : forall o, o <> 0 -> get 2 o Ba <= get 2 o Ba'. Proof. intros [|[|o]] H; cbn; lia. Qed.
Lemma Hbb : forall o, nthb o (f_mask (fnth sysF 0)) = true -> o <> 0 -> get 2 o (zeros 2) <= get 2 o Ba.
Proof. intros [|[|o]] H1 H2; cbn in *; lia. Qed.

Definition bonA := bmap sysF 1 0 stt ltac:(lia) eq_refl csF ksF (zeros 2) Ba Ba' b Hn Hj Hle Hbb.

Example sysF_commute (t : tm NT Na) :
  kl_tm (tysubz b (pair NT (pair Ma tt))) (kl_tm (tmsub Ba a (fnth sysF 1)) t)
  = kl_tm (tmsub Ba' (pmap bonA a) (fnth sysF 1)) (kl_tm (tysubz b (pair NT (pair Na tt))) t).
Proof. exact (asub_commute sysF 1 0 stt stt ltac:(lia) eq_refl csF ksF sysF_all sysF_vars _ _ _ b Hn Hj Hle Hbb (fnth sysF 1) kl_tm tm_laws a (K := pair NT (pair Na tt)) (Lm := pair NT (pair Ma tt)) (Lm' := pair MT (pair Na tt)) (L := pair MT (pair Ma tt)) _ _ _ _ t). Qed.
End Commute.
