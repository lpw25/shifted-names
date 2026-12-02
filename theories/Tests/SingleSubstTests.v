(** Substitution by an adjustment on the one-sort core, on System F. *)
From Stdlib Require Import List StrictProp String Lia.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import GPMap Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak.
From ShiftedNames.Tests Require Import SingleTests.
Import ListNotations.
Open Scope string_scope.

(** Substitution of terms (sort 1) and of types (sort 0); [Bo] the other
    sort's scope. *)
Notation tmsub Bo a F := (asub sysF 1 stt Bo csF kl_tm a F).
Notation tysub Bo a F := (asub sysF 0 stt Bo csF kl_ty a F).

Definition Bo1 : vec 2 := pair 1 (pair 0 tt).
Definition u1 : tm 1 0 := lam (tyvar bvar0) (tmvar (fvar "y" 0)).
Definition a1 : adj (pterm sysF 1 Bo1) 0 0 := ⟦ "x" := u1 ⟧.

(** Under a type binder, the payload's free type variable shifted. *)
Goal kl_tm (tmsub Bo1 a1 tm_s) (tlam (tmvar (fvar "x" 0))) = tlam (lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0))).
Proof. reflexivity. Qed.

Definition A2 : ty 0 := tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0)).
Definition Bo2 : vec 2 := pair 0 (pair 3 tt).
Definition a2 : adj (pterm sysF 0 Bo2) 0 0 := ⟦ "X" := A2 ⟧.

Goal kl_tm (tysub Bo2 a2 tm_s) (tlam (lam (tyall (tyarr (tyvar (fvar "X" 0)) (tyvar bvar0))) (tmvar bvar0)))
     = tlam (lam (tyall (tyarr (tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0))) (tyvar bvar0))) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** The traversal goes through the structure by [cbn]. *)
Goal forall (u : tm 1 3),
  kl_tm (tysub Bo2 a2 tm_s) (app (tmvar bvar0) (tlam u)) = app (tmvar bvar0) (tlam (kl_tm (up 0 (tysub Bo2 a2 tm_s)) u)).
Proof. intros; cbn; reflexivity. Qed.

(** A term substitution does not enter a type annotation. *)
Goal forall (A : ty 1), kl_tm (tmsub Bo1 a1 tm_s) (lam A (tmvar bvar0)) = lam A (tmvar bvar0).
Proof. intros; reflexivity. Qed.

(** ** Laws *)
Lemma sysF_all : kl_all sysF ksF csF.
Proof. intros [|[|o]] Ho; [exact ty_laws|exact tm_laws|cbn in Ho; lia]. Qed.

(** Substituting the identity, for types in terms and for terms. *)
Example tysub_id {N} Bo (t : tm @ restr (f_mask tm_s) 2 (upd 2 0 N Bo)) : kl_tm (tysub Bo identity tm_s) t = t.
Proof. exact (asub_id sysF 0 stt Bo csF ksF sysF_all tm_s kl_tm tm_laws t). Qed.

Example tmsub_id {N} Bo (t : tm @ restr (f_mask tm_s) 2 (upd 2 1 N Bo)) : kl_tm (tmsub Bo identity tm_s) t = t.
Proof. exact (asub_id sysF 1 stt Bo csF ksF sysF_all tm_s kl_tm tm_laws t). Qed.

(** Under a binder of the substituted sort, the lifted adjustment; the
    type annotation is not entered. *)
Example tmsub_lam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (A : ty (first Bo)) (u : tm (first Bo) (S N)) :
  kl_tm (tmsub Bo a tm_s) (lam A u) = lam A (kl_tm (tmsub Bo (lift a) tm_s) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 1 stt Bo csF ksF sysF_all a tm_s kl_tm tm_laws). Qed.

Example tysub_tlam {N M} Bo (a : adj (pterm sysF 0 Bo) N M) (u : tm (S N) (first (second Bo))) :
  kl_tm (tysub Bo a tm_s) (tlam u) = tlam (kl_tm (tysub Bo (lift a) tm_s) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 0 stt Bo csF ksF sysF_all a tm_s kl_tm tm_laws). Qed.

(** Substituting twice is substituting the composite, for terms and for
    types in terms. *)
Example tmsub_comp {N M P} Bo (a : adj (pterm sysF 1 Bo) N M) (b : adj (pterm sysF 1 Bo) M P)
    (t : tm @ restr (f_mask tm_s) 2 (upd 2 1 N Bo)) :
  kl_tm (tmsub Bo b tm_s) (kl_tm (tmsub Bo a tm_s) t) = kl_tm (tmsub Bo (compose b a) tm_s) t.
Proof. exact (asub_comp sysF 1 stt Bo csF ksF sysF_all sysF_vars b a tm_s kl_tm tm_laws _ _ _ t). Qed.

Example tysub_comp {N M P} Bo (a : adj (pterm sysF 0 Bo) N M) (b : adj (pterm sysF 0 Bo) M P)
    (t : tm @ restr (f_mask tm_s) 2 (upd 2 0 N Bo)) :
  kl_tm (tysub Bo b tm_s) (kl_tm (tysub Bo a tm_s) t) = kl_tm (tysub Bo (compose b a) tm_s) t.
Proof. exact (asub_comp sysF 0 stt Bo csF ksF sysF_all sysF_vars b a tm_s kl_tm tm_laws _ _ _ t). Qed.

(** Under a type binder, a term substitution is that of the adjustment
    whose payloads are weakened past it. *)
Example tmsub_tlam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (u : tm (S (first Bo)) N) :
  kl_tm (tmsub Bo a tm_s) (tlam u)
  = tlam (kl_tm (tmsub (upd 2 0 (S (get 2 0 Bo)) Bo) (pmap (wkp sysF 1 csF ksF Bo _ (lebo_S 1 0 Bo)) a) tm_s) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_other sysF 1 stt csF ksF sysF_all sysF_vars Bo _ (lebo_S 1 0 Bo) a tm_s kl_tm tm_laws). Qed.

(** The weakened payloads compute. *)
Goal kl_tm (tmsub (upd 2 0 (S (get 2 0 Bo1)) Bo1) (pmap (wkp sysF 1 csF ksF Bo1 _ (lebo_S 1 0 Bo1)) a1) tm_s) (tmvar (fvar "x" 0))
     = lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0)).
Proof. reflexivity. Qed.
