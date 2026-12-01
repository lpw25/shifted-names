(** Substitution by an adjustment on the [Multi] core, on System F: a
    term substituted under a type binder (the payload's free type
    variable shifted), and a type substituted into a term. *)
From Stdlib Require Import List StrictProp String.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Multi MultiLaws MultiSubst MultiPMap MultiComp.
Import ListNotations.
Open Scope string_scope.

Inductive ty (N : nat) : Type := tyvar (v : var N) | tyarr (A B : ty N) | tyall (B : ty (S N)).
Inductive tm (N K : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N) (b : tm N (S K)) | app (t u : tm N K) | tlam (b : tm (S N) K) | tapp (t : tm N K) (A : ty N).
Arguments tyvar {N} v. Arguments tyarr {N} A B. Arguments tyall {N} B.
Arguments tmvar {N K} v. Arguments lam {N K} A b. Arguments app {N K} t u. Arguments tlam {N K} b. Arguments tapp {N K} t A.

Definition ty_s : fam 2 := mkfam [0] ty.
Definition tm_s : fam 2 := mkfam [0; 1] tm.
Definition sysF := [ty_s; tm_s].

Fixpoint kl_ty [K L] (f : sub sysF ty_s K L) (A : ty @ K) : ty @ L :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | tyarr A B => tyarr (kl_ty f A) (kl_ty f B)
  | tyall A => tyall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [K L] (f : sub sysF tm_s K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

Definition ksF : klts sysF sysF := pair kl_ty (pair kl_tm tt).
Definition csF : ctors sysF 0 := @pair (ctor ty_s 0) _ (fun K v => tyvar v) (@pair (ctor tm_s 1) unit (fun K v => tmvar v) tt).

(** Substitution of terms (sort 1) and of types (sort 0); [Bo] the other
    sort's scope. *)
Notation tmsub Bo a F := (asub sysF 1 stt Bo stt csF (kget sysF sysF 1 ksF) a F).
Notation tysub Bo a F := (asub sysF 0 stt Bo stt csF (kget sysF sysF 0 ksF) a F).

Definition Bo1 : vec 2 := pair 1 (pair 0 tt).
Definition u1 : tm 1 0 := lam (tyvar bvar0) (tmvar (fvar "y" 0)).
Definition a1 : adj (pterm sysF 1 Bo1) 0 0 := ⟦ "x" := u1 ⟧.

Goal kl_tm (tmsub Bo1 a1 tm_s) (tlam (tmvar (fvar "x" 0))) = tlam (lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0))).
Proof. reflexivity. Qed.

Definition A2 : ty 0 := tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0)).
Definition Bo2 : vec 2 := pair 0 (pair 3 tt).
Definition a2 : adj (pterm sysF 0 Bo2) 0 0 := ⟦ "X" := A2 ⟧.

Goal kl_tm (tysub Bo2 a2 tm_s) (tlam (lam (tyall (tyarr (tyvar (fvar "X" 0)) (tyvar bvar0))) (tmvar bvar0)))
     = tlam (lam (tyall (tyarr (tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0))) (tyvar bvar0))) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** The traversal goes through the structure by [cbn]. *)
Goal forall (u : tm 1 3) (A : ty 0),
  kl_tm (tysub Bo2 a2 tm_s) (app (tmvar bvar0) (tlam u)) = app (tmvar bvar0) (tlam (kl_tm (up 0 (tysub Bo2 a2 tm_s)) u)).
Proof. intros; cbn; reflexivity. Qed.

(** ** Laws *)
Lemma ty_laws : kl_laws sysF ksF csF ty_s kl_ty.
Proof. kleisli_laws. Qed.

Lemma tm_laws : kl_laws sysF ksF csF tm_s kl_tm.
Proof. pose proof ty_laws. kleisli_laws. Qed.

(** Substituting the identity, for types in terms and for terms. *)
Example tysub_id {N} Bo (t : tm @ restr (f_mask tm_s) 2 (upd 2 0 N Bo)) : kl_tm (tysub Bo identity tm_s) t = t.
Proof. exact (asub_id sysF 0 stt Bo stt csF _ ksF ty_laws tm_s kl_tm tm_laws t). Qed.

Example tmsub_id {N} Bo (t : tm @ restr (f_mask tm_s) 2 (upd 2 1 N Bo)) : kl_tm (tmsub Bo identity tm_s) t = t.
Proof. exact (asub_id sysF 1 stt Bo stt csF _ ksF tm_laws tm_s kl_tm tm_laws t). Qed.

(** Under a term binder, a term substitution is its lift; the type is
    not entered. *)
Example tmsub_lam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (A : ty (first Bo)) (u : tm (first Bo) (S N)) :
  kl_tm (tmsub Bo a tm_s) (lam A u) = lam A (kl_tm (tmsub Bo (lift a) tm_s) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 1 stt Bo stt csF _ ksF tm_laws a tm_s kl_tm tm_laws). Qed.

(** Under a type binder, a type substitution is its lift. *)
Example tysub_tlam {N M} Bo (a : adj (pterm sysF 0 Bo) N M) (u : tm (S N) (first (second Bo))) :
  kl_tm (tysub Bo a tm_s) (tlam u) = tlam (kl_tm (tysub Bo (lift a) tm_s) u).
Proof. cbn [kl_tm]; f_equal; apply (asub_lift sysF 0 stt Bo stt csF _ ksF ty_laws a tm_s kl_tm tm_laws). Qed.

(** Each family's function on its variable constructor. *)
Lemma sysF_vars : kl_vars sysF ksF csF.
Proof. kleisli_vars. Qed.

(** Under a type binder, a term substitution is that of the adjustment
    whose payloads are weakened by one type binder. *)
Lemma ne10 : plus_r 0 0 <> plus_r 0 1. Proof. discriminate. Qed.

Example tmsub_tlam {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (u : tm (S (first Bo)) N) :
  kl_tm (tmsub Bo a tm_s) (tlam u)
  = tlam (kl_tm (tmsub (Bo' 0 1 Bo) (pmap (wkp sysF stt csF ksF 1 0 stt ne10 1 Bo) a) tm_s) u).
Proof.
  cbn [kl_tm]; f_equal.
  apply (asub_other sysF stt csF ksF 1 stt 0 stt ne10 1 Bo sysF_vars tm_laws a tm_s kl_tm tm_laws).
Qed.

(** Substituting twice is substituting the composite, for terms and for
    types in terms. *)
Example tmsub_comp {N M P} Bo (a : adj (pterm sysF 1 Bo) N M) (b : adj (pterm sysF 1 Bo) M P)
    (t : tm @ restr (f_mask tm_s) 2 (upd 2 1 N Bo)) :
  kl_tm (tmsub Bo b tm_s) (kl_tm (tmsub Bo a tm_s) t) = kl_tm (tmsub Bo (compose b a) tm_s) t.
Proof. exact (asub_comp sysF stt csF ksF 1 stt Bo sysF_vars tm_laws a b tm_s kl_tm tm_laws _ _ _ t). Qed.

Example tysub_comp {N M P} Bo (a : adj (pterm sysF 0 Bo) N M) (b : adj (pterm sysF 0 Bo) M P)
    (t : tm @ restr (f_mask tm_s) 2 (upd 2 0 N Bo)) :
  kl_tm (tysub Bo b tm_s) (kl_tm (tysub Bo a tm_s) t) = kl_tm (tysub Bo (compose b a) tm_s) t.
Proof. exact (asub_comp sysF stt csF ksF 0 stt Bo sysF_vars ty_laws a b tm_s kl_tm tm_laws _ _ _ t). Qed.

(** ** Several sorts at once: types and terms in one pass *)
Section Both.
Context (Nty Mty Ntm Mtm : nat) (aty : adj (pterm sysF 0 (pair Mty (pair Mtm tt))) Nty Mty)
  (atm : adj (pterm sysF 1 (pair Mty (pair Mtm tt))) Ntm Mtm).
Let Vb : vec 2 := pair Nty (pair Ntm tt).
Let Wb : vec 2 := pair Mty (pair Mtm tt).
Let db : mdata [true; true] sysF 0 :=
  pair {| sd_Bo := Wb; sd_N := Nty; sd_M := Mty; sd_a := aty |} (pair {| sd_Bo := Wb; sd_N := Ntm; sd_M := Mtm; sd_a := atm |} tt).
Lemma db_ok : Is_true_s (mok [true; true] sysF 0 Vb Wb db). Proof. msub_ok. Qed.

(** The type annotation is substituted by the same substitution, on types. *)
Goal forall (A : ty Nty) (u : tm Nty (S Ntm)),
  kl_tm (msub sysF stt csF ksF [true; true] Vb Wb db db_ok tm_s) (lam A u)
  = lam (kl_ty (msub sysF stt csF ksF [true; true] Vb Wb db db_ok ty_s) A)
        (kl_tm (up 1 (msub sysF stt csF ksF [true; true] Vb Wb db db_ok tm_s)) u).
Proof. intros; reflexivity. Qed.
End Both.

(** One sort: [asub] is the one-entry [msub]. *)
Example tmsub_msub {N M} Bo (a : adj (pterm sysF 1 Bo) N M) (t : tm @ restr (f_mask tm_s) 2 (upd 2 1 N Bo)) :
  kl_tm (tmsub Bo a tm_s) t
  = kl_tm (msub_at sysF stt csF ksF (single 1) (upd 2 1 N Bo) (upd 2 1 M Bo) (aone sysF 1 Bo a) (aone_ok sysF 1 stt Bo a) tm_s
             (rhere1 (f_mask tm_s) 2 1 N M Bo)) t.
Proof. exact (asub_msub sysF stt csF ksF 1 stt Bo a tm_s kl_tm tm_laws _ t). Qed.
